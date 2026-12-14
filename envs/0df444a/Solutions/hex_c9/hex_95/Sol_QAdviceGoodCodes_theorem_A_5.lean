-- Prove2me | solution 1 for QAdviceGoodCodes.theorem_A_5
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-12-14T07:26:35.56976+00:00
-- url     : https://prove2.me/submissions/1049f4ba-6893-4e55-8431-88163b2c96db

import Mathlib
import Definitions.hex_96.hex_1f.Def_QAdviceGoodCodes_Codes

set_option autoImplicit false

noncomputable section

open Polynomial Matrix
open scoped BigOperators

namespace QAdviceGoodCodes

variable {F : Type} [Field F] {s n : ℕ}

private def factor (a : F) (s : ℕ) : F[X] := (X - C a) ^ s

private def modulus (s : ℕ) (α : Fin n → F) : F[X] := ∏ i, factor (α i) s

private theorem factor_monic (a : F) : (factor a s).Monic := (monic_X_sub_C a).pow s

private theorem modulus_monic (α : Fin n → F) : (modulus s α).Monic :=
  monic_prod_of_monic _ _ fun i _ => factor_monic (α i)

private theorem modulus_degree (α : Fin n → F) : (modulus s α).degree = (s * n : ℕ) := by
  rw [degree_eq_natDegree (modulus_monic (s := s) α).ne_zero]
  unfold modulus
  rw [natDegree_prod_of_monic _ _ (fun i _ => factor_monic (α i))]
  simp [factor, natDegree_pow, Nat.mul_comm]

private theorem factor_dvd_iff (a : F) (p : F[X]) :
    factor a s ∣ p ↔ ∀ j : Fin s, (hasseDeriv (j : ℕ) p).eval a = 0 := by
  have hshift (b : F[X]) : taylor a (factor a s * b) = X ^ s * taylor a b := by
    simp [factor, taylor_mul, map_sub]
  constructor
  · rintro ⟨b, rfl⟩ j
    rw [← taylor_coeff, hshift]
    exact X_pow_dvd_iff.mp (dvd_mul_right _ _) j j.isLt
  · intro h
    obtain ⟨b, hb⟩ := X_pow_dvd_iff.mpr
      (fun j hj => (taylor_coeff a p j).trans (h ⟨j, hj⟩))
    refine ⟨taylor (-a) b, ?_⟩
    have ht : Function.Injective (taylor a : F[X] →ₗ[F] F[X]) := by
      intro f g hfg
      simpa [taylor_taylor] using congrArg (taylor (-a)) hfg
    apply ht
    rw [hshift, taylor_taylor, add_neg_cancel, taylor_zero, hb]

private theorem modulus_dvd (α : Fin n → F) (hα : Function.Injective α) {p : F[X]}
    (h : ∀ i, factor (α i) s ∣ p) : modulus s α ∣ p :=
  Finset.prod_dvd_of_coprime
    (fun _ _ _ _ hij => (pairwise_coprime_X_sub_C hα hij).pow) fun i _ => h i

private def encoding (s : ℕ) (α : Fin n → F) : F[X] →ₗ[F] Word (Fin n) s F where
  toFun := multEnc s α
  map_add' p q := by ext i j; simp [multEnc]
  map_smul' c p := by ext i j; simp [multEnc]

private def interpolation (α : Fin n → F) (hα : Function.Injective α) :
    degreeLT F (s * n) ≃ₗ[F] Word (Fin n) s F :=
  ((encoding s α).comp (degreeLT F (s * n)).subtype).linearEquivOfInjective (by
    apply (LinearMap.ker_eq_bot).mp
    rw [Submodule.eq_bot_iff]
    intro p hp
    change multEnc s α p.val = 0 at hp
    have hd : modulus s α ∣ p.val := modulus_dvd α hα fun i =>
      (factor_dvd_iff _ _).2 fun j => congrFun (congrFun hp i) j
    apply Subtype.ext
    by_contra hn
    exact (not_le_of_gt (mem_degreeLT.mp p.property))
      (modulus_degree α ▸ degree_le_of_dvd hd hn)) (by
    rw [(degreeLTEquiv F (s * n)).finrank_eq, Module.finrank_pi,
      Module.finrank_pi_fintype]
    simp [Nat.mul_comm])

private def topCoeff (d : ℕ) (P : F[X]) : F[X] →ₗ[F] F :=
  (lcoeff F (d - 1)).comp (modByMonicHom P)

private theorem topCoeff_small {d : ℕ} {P f : F[X]} (hP : P.Monic) (hdeg : P.degree = (d : ℕ))
    (hf : f.degree < (d : ℕ)) : topCoeff d P f = f.coeff (d - 1) := by
  change (f %ₘ P).coeff (d - 1) = _
  rw [(modByMonic_eq_self_iff hP).2 (hdeg.symm ▸ hf)]

private theorem topCoeff_test {d : ℕ} {P f : F[X]} (hd : 0 < d)
    (hP : P.Monic) (hdeg : P.degree = (d : ℕ)) (hf : f ≠ 0)
    (hfd : f.degree < (d : ℕ)) :
    topCoeff d P (f * X ^ (d - 1 - f.natDegree)) = f.leadingCoeff := by
  have ht : f.natDegree < d := (natDegree_lt_iff_degree_lt hf).2 hfd
  have he : f.natDegree + (d - 1 - f.natDegree) = d - 1 := by omega
  rw [topCoeff_small hP hdeg]
  · calc
      _ = (f * X ^ (d - 1 - f.natDegree)).coeff
          (f.natDegree + (d - 1 - f.natDegree)) := congrArg _ he.symm
      _ = _ := coeff_mul_X_pow f _ _
  · rw [degree_mul, degree_X_pow, degree_eq_natDegree hf, ← Nat.cast_add, he]
    exact WithBot.coe_lt_coe.mpr (show d - 1 < d by omega)

private theorem topCoeff_pair_zero {α : Fin n → F} (hα : Function.Injective α)
    (e : degreeLT F (s * n) ≃ₗ[F] Word (Fin n) s F)
    (he : ∀ p, e p = multEnc s α (p : F[X])) {i k : Fin n} (hik : i ≠ k)
    (x y : Fin s → F) :
    topCoeff (s * n) (modulus s α)
      ((e.symm (Pi.single i x)).val * (e.symm (Pi.single k y)).val) = 0 := by
  have hd : modulus s α ∣ (e.symm (Pi.single i x)).val * (e.symm (Pi.single k y)).val := by
    apply modulus_dvd α hα
    intro l
    by_cases hl : l = i
    · apply dvd_mul_of_dvd_right
      apply (factor_dvd_iff _ _).2
      intro j
      have hh := congrFun (congrFun ((he _).symm.trans (e.apply_symm_apply (Pi.single k y))) l) j
      simpa [multEnc, hl, hik] using hh
    · apply dvd_mul_of_dvd_left
      apply (factor_dvd_iff _ _).2
      intro j
      have hh := congrFun (congrFun ((he _).symm.trans (e.apply_symm_apply (Pi.single i x))) l) j
      simpa [multEnc, hl] using hh
  change ((_ %ₘ modulus s α : F[X])).coeff _ = 0
  rw [(modByMonic_eq_zero_iff_dvd (modulus_monic α)).2 hd, coeff_zero]

private theorem sum_coordinates {ι : Type} [Fintype ι] [DecidableEq ι]
    {V : Type} [AddCommMonoid V] (v : ι → V) : ∑ i, Pi.single i (v i) = v := by
  ext i
  simp [Finset.sum_apply, Pi.single_apply]

theorem _root_.solution (F : Type) [Field F] (s : ℕ) (hs : 1 ≤ s) (n : ℕ) (α : Fin n → F)
    (hα : Function.Injective α) :
    ∃ U : Fin n → Matrix (Fin s) (Fin s) F, (∀ i, IsUnit (U i).det) ∧
      ∀ k : ℕ, 0 < k → k < s * n → multCode s α k = dual (gmCode s U α (s * n - k)) := by
  classical
  let d := s * n
  let e : degreeLT F d ≃ₗ[F] Word (Fin n) s F := interpolation α hα
  have he (p : degreeLT F d) : e p = multEnc s α (p : F[X]) := rfl
  let T := topCoeff d (modulus s α)
  let L : Word (Fin n) s F →ₗ[F] F[X] := (degreeLT F d).subtype.comp e.symm.toLinearMap
  let B (x y : Word (Fin n) s F) := T (L x * L y)
  let u (i : Fin n) (j : Fin s) : Word (Fin n) s F := Pi.single i (Pi.single j 1)
  let U (i : Fin n) : Matrix (Fin s) (Fin s) F := Matrix.of (fun j l => B (u i j) (u i l))
  have hb (x y : Word (Fin n) s F) : B x y = wdot x (fun i => (U i).mulVec (y i)) := by
    have hx (z : Word (Fin n) s F) : ∑ i, ∑ j, z i j • u i j = z := by
      calc
        _ = ∑ i, Pi.single i (z i) := ?_
        _ = z := sum_coordinates z
      apply Finset.sum_congr rfl
      intro i _
      ext l j
      by_cases hl : l = i
      · subst l
        simp [u, Finset.sum_apply, Pi.single_apply]
      · simp [u, Finset.sum_apply, hl]
    conv_lhs => rw [← hx x, ← hx y]
    simp only [B, map_sum, map_smul, Finset.sum_mul, Finset.mul_sum, smul_mul_assoc,
      mul_smul_comm, smul_eq_mul]
    unfold wdot
    simp only [Matrix.mulVec, dotProduct, Finset.mul_sum, U, Matrix.of_apply, B]
    apply Finset.sum_congr rfl
    intro i _
    conv_rhs => rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro j _
    rw [Finset.sum_eq_single i]
    · apply Finset.sum_congr rfl
      intro l _
      rw [mul_comm (L (u i l)) (L (u i j))]
      ring
    · intro k _ hki
      apply Finset.sum_eq_zero
      intro l _
      have hh := topCoeff_pair_zero hα e he hki.symm (Pi.single j 1) (Pi.single l 1)
      change T (L (u i j) * L (u k l)) = 0 at hh
      rw [mul_comm] at hh
      simp [hh]
    · simp
  have htest (f : degreeLT F d) (hd : 0 < d) (hf : (f : F[X]) ≠ 0) :
      ∃ g : degreeLT F d, T ((f : F[X]) * g.val) ≠ 0 := by
    let b := d - 1 - f.val.natDegree
    have hb' : b < d := by dsimp [b]; omega
    refine ⟨⟨X ^ b, mem_degreeLT.mpr (by simpa using WithBot.coe_lt_coe.mpr hb')⟩, ?_⟩
    exact (topCoeff_test hd (modulus_monic α) (modulus_degree α) hf
      (mem_degreeLT.mp f.property)).trans_ne (leadingCoeff_ne_zero.mpr hf)
  refine ⟨U, ?_, ?_⟩
  · intro i
    apply (Matrix.isUnit_iff_isUnit_det _).mp
    apply Matrix.mulVec_injective_iff_isUnit.mp
    apply (LinearMap.ker_eq_bot (f := (U i).mulVecLin)).mp
    rw [Submodule.eq_bot_iff]
    intro y hy
    change (U i).mulVec y = 0 at hy
    by_contra hy0
    have hn : 0 < n := (Nat.zero_le _).trans_lt i.isLt
    have hd : 0 < d := Nat.mul_pos (by omega) hn
    let f := e.symm (Pi.single i y)
    have hf : (f : F[X]) ≠ 0 := by
      intro h
      have hh : f = 0 := Subtype.ext h
      have h' := congrFun (congrArg e hh) i
      exact hy0 (by simpa [f] using h')
    obtain ⟨g, hg⟩ := htest f hd hf
    have hh := hb (e g) (Pi.single i y)
    have hr : (fun k => (U k).mulVec ((Pi.single i y : Word (Fin n) s F) k)) = 0 := by
      ext k j
      by_cases hk : k = i
      · subst k; simp [hy]
      · simp [hk]
    rw [hr] at hh
    apply hg
    simpa [B, L, f, wdot, mul_comm] using hh
  · intro k hk hkd
    ext x
    constructor
    · rintro ⟨p, hp, rfl⟩
      have hpk : p.degree < (k : ℕ) := mem_degreeLT.mp hp
      have hpd : p ∈ degreeLT F d := mem_degreeLT.mpr (hpk.trans (by exact_mod_cast hkd))
      change ∀ y ∈ gmCode s U α (d - k), wdot (multEnc s α p) y = 0
      rintro _ ⟨_, ⟨q, hq, rfl⟩, rfl⟩
      have hqk : q.degree < (d - k : ℕ) := mem_degreeLT.mp hq
      have hqd : q ∈ degreeLT F d := mem_degreeLT.mpr (hqk.trans_le (by exact_mod_cast Nat.sub_le d k))
      rw [← he ⟨p, hpd⟩, ← he ⟨q, hqd⟩, ← hb]
      change T (L (e ⟨p, hpd⟩) * L (e ⟨q, hqd⟩)) = 0
      simp only [L, LinearMap.comp_apply, LinearEquiv.coe_coe, LinearEquiv.symm_apply_apply,
        Submodule.subtype_apply]
      by_cases hp0 : p = 0
      · simp [hp0, T]
      by_cases hq0 : q = 0
      · simp [hq0, T]
      have hsum : p.natDegree + q.natDegree < d - 1 := by
        have := (natDegree_lt_iff_degree_lt hp0).2 hpk
        have := (natDegree_lt_iff_degree_lt hq0).2 hqk
        omega
      have hnat : (p * q).natDegree < d - 1 := natDegree_mul_le.trans_lt hsum
      rw [topCoeff_small (modulus_monic α) (modulus_degree α)]
      · exact coeff_eq_zero_of_natDegree_lt hnat
      · exact lt_of_le_of_lt degree_le_natDegree
          (WithBot.coe_lt_coe.mpr (hnat.trans_le (Nat.sub_le _ _)))
    · intro hx
      let p := e.symm x
      have hpx : multEnc s α p.val = x := (he p).symm.trans (e.apply_symm_apply x)
      refine ⟨p.val, mem_degreeLT.mpr ?_, hpx⟩
      by_contra hpk
      have hp0 : p.val ≠ 0 := by
        intro h
        simp [h] at hpk
      have hpn : p.val.natDegree < d := (natDegree_lt_iff_degree_lt hp0).2
        (mem_degreeLT.mp p.property)
      have hkpn : k ≤ p.val.natDegree := by
        rw [degree_eq_natDegree hp0, not_lt, Nat.cast_le] at hpk
        exact hpk
      let b := d - 1 - p.val.natDegree
      have hbq : b < d - k := by dsimp [b]; omega
      let q : degreeLT F d := ⟨X ^ b, mem_degreeLT.mpr (by
        rw [degree_X_pow]; exact WithBot.coe_lt_coe.mpr (hbq.trans_le (Nat.sub_le _ _)))⟩
      have hq : multEnc s α q.val ∈ multCode s α (d - k) :=
        ⟨q.val, mem_degreeLT.mpr (by rw [degree_X_pow]; exact WithBot.coe_lt_coe.mpr hbq), rfl⟩
      have hh : B x (e q) = 0 := by
        rw [hb, he]
        exact hx _ ⟨_, hq, rfl⟩
      simp only [B, L, LinearMap.comp_apply, LinearEquiv.coe_coe, LinearEquiv.symm_apply_apply,
        Submodule.subtype_apply] at hh
      change T (p.val * X ^ b) = 0 at hh
      rw [topCoeff_test (hk.trans hkd) (modulus_monic α) (modulus_degree α) hp0
        (mem_degreeLT.mp p.property)] at hh
      exact (leadingCoeff_ne_zero.mpr hp0) hh

end QAdviceGoodCodes
