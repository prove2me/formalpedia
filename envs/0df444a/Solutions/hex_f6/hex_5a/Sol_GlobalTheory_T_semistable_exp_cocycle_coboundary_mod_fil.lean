-- Prove2me | solution 1 for GlobalTheory.T.semistable_exp_cocycle_coboundary_mod_fil
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-05T16:57:15.436478+00:00
-- url     : https://prove2.me/submissions/28588303-128d-4515-93b6-0ac4cbc92a2c

import Mathlib
import Definitions.hex_a1.hex_f2.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_SemistableExpCocycleCoboundaryModFil
import Definitions.hex_5f.hex_84.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_TrivIsCr
import Definitions.hex_5c.hex_d0.Def_Formalism_SharpRestriction_LevelLetterCocycles_LocCoh
import Definitions.hex_4b.hex_9f.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_TwistStep
import Definitions.hex_c5.hex_ea.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_AcrisTorsionFreeComplete
import Definitions.hex_92.hex_46.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_AutomorphicForms__DeRhamPotSemistable_a8a97212175ac1d0
import Definitions.hex_71.hex_ad.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_EcoefQNormLe
import Definitions.hex_29.hex_3f.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_SemistableExpCocycleCoboundaryModFilStatement
import Theorems.hex_79.hex_27.Thm_GlobalTheory_CrisMaps_sigA_extends
import Theorems.hex_12.hex_46.Thm_GlobalTheory_RingIface_tower
import Theorems.hex_0d.hex_f0.Thm_GlobalTheory_SstPer_Cob_aDp_zA_ecoef
import Theorems.hex_32.hex_b9.Thm_GlobalTheory_SstPer_Cob_map_smul_matrix
import Theorems.hex_61.hex_7f.Thm_GlobalTheory_SstPer_Cob_map_sum_smul_pow
import Theorems.hex_23.hex_75.Thm_GlobalTheory_SstPer_Cob_texp_cocycle
import Theorems.hex_56.hex_a9.Thm_GlobalTheory_SstPer_ecoefQ_norm_le
import Theorems.hex_cf.hex_f5.Thm_GlobalTheory_SstPer_ecoef_val
import Theorems.hex_13.hex_81.Thm_P2M_GlobalTheory_SstPer_Cob_coef___347228c5c984
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
set_option autoImplicit false
set_option maxHeartbeats 1000000

section
open Formalism Formalism.BasicNotions Formalism.BasicNotions.Loc Formalism.WeaklyAdmissibleFiltrations Formalism.MainNotions.N TensorProduct PowerSeries GlobalTheory.Prism GlobalTheory.BKReal GlobalTheory.Per GlobalTheory.BSP GlobalTheory.MemLoc GlobalTheory.Pst GlobalTheory.BKLim GlobalTheory.Cong Matrix
open scoped Formalism.Per NNReal
noncomputable section
namespace GlobalTheory.SstPer.Cob
theorem cocycle_cob : ∀ (l : ℕ) [Fact l.Prime] (K : FinExt l) (bk : BK K) (P : LocPrime l) (AI : LocAinf l P) (T : LocTied l P AI) (C : Core l), Fits T C → ∀ (d k k₀ : ℕ) (Mn : Matrix (Fin d) (Fin d) (Wq l bk.a)) (c : ↥(GK K) → ℤ_[l]), (∀ i < d, ‖GlobalTheory.SstPer.ecoefQ l k₀ k i‖ ≤ 1) → Mn ^ d = 0 → (∀ m : ℕ, ∃ (k : ℕ) (s : bk.S), bk.E ∣ s ∧ ∀ g : ↥(GK K), aDp l (Per.σA (g : GQ l) (bk.ev s) - bk.ev s) - (l : Per.BdRp l) ^ k * (aDp l (Per.zA l (c g)) * C.j C.t) ∈ Per.FilP l m) → ∀ m : ℕ, ∃ (kk : ℕ) (Λ : Matrix (Fin d) (Fin d) (bk.S)), (∀ i j, bk.E ∣ (Λ - (l : bk.S) ^ kk • (1 : Matrix (Fin d) (Fin d) (bk.S))) i j) ∧ ∀ (g : ↥(GK K)) i j, C.j ((GlobalTheory.SstPer.kap C bk k₀ k Mn (c g) * (Λ.map ((algebraMap (Ainf l) (Per.Acris l)).comp bk.ev)).map (sigA (g : GQ l)) - (l : Per.Acris l) ^ k₀ • Λ.map ((algebraMap (Ainf l) (Per.Acris l)).comp bk.ev)) i j) ∈ Per.FilP l m := by
  intro l _ K bk P AI T C _ d k k₀ Mn c hk hMn hlog m
  obtain ⟨k', s, hEs, hs⟩ := hlog m
  obtain ⟨e, m', hm', hd⟩ := Nat.exists_eq_pow_mul_and_not_dvd (Nat.factorial_ne_zero d) l
    (Fact.out : l.Prime).ne_one
  have hnorm : ∀ n < d, ‖ecoefQ l (e + (k' + k) * d) (k' + k) n‖ ≤ 1 :=
    fun n hn => ecoefQ_norm_le (k' + k) hm' hd hn
  let cf : ℕ → bk.S := fun n =>
    PowerSeries.C (algebraMap ℤ_[l] (Wq l bk.a) ((-1) ^ n * ecoef l (e + (k' + k) * d) (k' + k) n))
  let Λ : Matrix (Fin d) (Fin d) bk.S :=
    ∑ n ∈ Finset.range d, (cf n * s ^ n) • (Mn.map PowerSeries.C) ^ n
  refine ⟨e + (k' + k) * d, Λ, ?_, ?_⟩
  · intro i j
    rcases d with _ | d
    · exact i.elim0
    have h0 : ecoef l (e + (k' + k) * (d + 1)) (k' + k) 0 = (l : ℤ_[l]) ^ (e + (k' + k) * (d + 1)) := by
      apply Subtype.ext
      rw [ecoef_val (hnorm 0 d.succ_pos)]
      simp [ecoefQ]
    have hc0 : cf 0 = (l : bk.S) ^ (e + (k' + k) * (d + 1)) := by
      simp only [cf, pow_zero, one_mul, h0, map_pow, map_natCast]
    have hΛ : Λ - (l : bk.S) ^ (e + (k' + k) * (d + 1)) • (1 : Matrix (Fin (d + 1)) (Fin (d + 1)) bk.S) =
        ∑ n ∈ Finset.range d, (cf (n + 1) * s ^ (n + 1)) • (Mn.map PowerSeries.C) ^ (n + 1) := by
      simp only [Λ]
      rw [Finset.sum_range_succ', hc0, pow_zero, pow_zero, mul_one, add_sub_cancel_right]
    rw [hΛ, Matrix.sum_apply]
    refine Finset.dvd_sum fun n _ => ?_
    rw [Matrix.smul_apply, smul_eq_mul]
    exact Dvd.dvd.mul_right (Dvd.dvd.mul_left (hEs.trans (dvd_pow_self s n.succ_ne_zero)) _) _
  · intro g i j
    let I := Per.FilP l m
    let Θ : Per.Acris l →+* Per.BdRp l ⧸ I := (Ideal.Quotient.mk I).comp C.j
    let ψ : ℚ →+* Per.BdRp l ⧸ I := (Ideal.Quotient.mk I).comp (qD C)
    let lam : Per.BdRp l ⧸ I := ψ ((l : ℚ)⁻¹)
    let φ : bk.S →+* Per.Acris l := (algebraMap (Ainf l) (Per.Acris l)).comp bk.ev
    let H0 : bk.S →+* Per.BdRp l ⧸ I := (Ideal.Quotient.mk I).comp ((aDp l).comp bk.ev)
    let H1 : bk.S →+* Per.BdRp l ⧸ I :=
      (Ideal.Quotient.mk I).comp ((aDp l).comp ((Per.σA (g : GQ l)).comp bk.ev))
    let N : Matrix (Fin d) (Fin d) (Per.BdRp l ⧸ I) := (Mn.map PowerSeries.C).map H0
    let z : Per.BdRp l ⧸ I := Ideal.Quotient.mk I (aDp l (Per.zA l (c g)) * C.j C.t)
    let Y : Per.BdRp l ⧸ I := Ideal.Quotient.mk I (aDp l (bk.ev s))
    have hj : ∀ x : Ainf l, C.j (algebraMap (Ainf l) (Per.Acris l) x) = aDp l x :=
      fun x => by
        have h := C.j_cris.on0 (algebraMap (Per.Ainf l) (Per.Acris0 l) x)
        rw [← GlobalTheory.RingIface.tower, Subalgebra.coe_algebraMap] at h
        exact h
    have hσ : ∀ x : Ainf l, sigA (g : GQ l) (algebraMap (Ainf l) (Per.Acris l) x) =
        algebraMap (Ainf l) (Per.Acris l) (Per.σA (g : GQ l) x) :=
      fun x => (GlobalTheory.CrisMaps.sigA_extends (g : GQ l)).alg x
    have hC0 : ∀ w, H0 (PowerSeries.C w) = Ideal.Quotient.mk I (aDp l (wA l bk.a w)) := fun w => by
      simp only [H0, RingHom.comp_apply, bk.ev_C]
    have hC1 : ∀ w, H1 (PowerSeries.C w) = Ideal.Quotient.mk I (aDp l (wA l bk.a w)) := fun w => by
      simp only [H1, RingHom.comp_apply, bk.ev_C, bk.gal_w]
    have m0 : (Λ.map φ).map Θ = Λ.map H0 := by
      ext a b
      simp only [Matrix.map_apply, Θ, φ, H0, RingHom.comp_apply, hj]
    have m1 : ((Λ.map φ).map (sigA (g : GQ l))).map Θ = Λ.map H1 := by
      ext a b
      simp only [Matrix.map_apply, Θ, φ, H1, RingHom.comp_apply, hσ, hj]
    have hN : N ^ d = 0 := by
      simp only [N, ← RingHom.mapMatrix_apply, ← map_pow, hMn, map_zero]
    have hN1 : (Mn.map PowerSeries.C).map H1 = N := by
      ext a b
      simp only [N, Matrix.map_apply, hC0, hC1]
    have hNk : (Mn.map (((algebraMap (Ainf l) (Per.Acris l)).comp bk.ev).comp PowerSeries.C)).map Θ = N := by
      ext a b
      simp only [N, Matrix.map_apply, hC0, Θ, RingHom.comp_apply, hj, bk.ev_C]
    have hY : H1 s = Y + (l : Per.BdRp l ⧸ I) ^ k' * z := by
      have h := (Ideal.Quotient.eq_zero_iff_mem (I := I)).2 (hs g)
      simp only [map_sub, map_mul, map_pow, map_natCast] at h
      simp only [H1, Y, z, RingHom.comp_apply, map_mul]
      linear_combination h
    have e0 : (Λ.map φ).map Θ = ∑ n ∈ Finset.range d,
        ((l : Per.BdRp l ⧸ I) ^ (e + (k' + k) * d) * ψ ((n.factorial : ℚ)⁻¹) *
          (-(lam ^ (k' + k)) * Y) ^ n) • N ^ n := by
      rw [m0]
      show (∑ n ∈ Finset.range d, (cf n * s ^ n) • (Mn.map PowerSeries.C) ^ n).map H0 = _
      rw [map_sum_smul_pow H0 cf s]
      refine Finset.sum_congr rfl fun n hn => ?_
      rw [show H0 (cf n) = _ from coef_Λ C bk H0 hC0 (hnorm n (Finset.mem_range.1 hn))]
      simp only [ψ, lam, RingHom.comp_apply]
      congr 1
      simp only [H0, Y, RingHom.comp_apply]
      ring
    have e1 : ((Λ.map φ).map (sigA (g : GQ l))).map Θ = ∑ n ∈ Finset.range d,
        ((l : Per.BdRp l ⧸ I) ^ (e + (k' + k) * d) * ψ ((n.factorial : ℚ)⁻¹) *
          (-(lam ^ (k' + k)) * (Y + (l : Per.BdRp l ⧸ I) ^ k' * z)) ^ n) • N ^ n := by
      rw [m1]
      show (∑ n ∈ Finset.range d, (cf n * s ^ n) • (Mn.map PowerSeries.C) ^ n).map H1 = _
      rw [map_sum_smul_pow H1 cf s, hN1, hY]
      refine Finset.sum_congr rfl fun n hn => ?_
      rw [show H1 (cf n) = _ from coef_Λ C bk H1 hC1 (hnorm n (Finset.mem_range.1 hn))]
      simp only [ψ, lam, RingHom.comp_apply]
      congr 1
      rw [mul_pow (-_) (Y + _)]
      ring
    have eK : (kap C bk k₀ k Mn (c g)).map Θ = ∑ n ∈ Finset.range d,
        ((l : Per.BdRp l ⧸ I) ^ k₀ * ψ ((n.factorial : ℚ)⁻¹) * (lam ^ k * z) ^ n) • N ^ n := by
      unfold kap
      rw [map_sum_smul_pow Θ (fun n => algebraMap (Ainf l) (Per.Acris l) (Per.zA l (ecoef l k₀ k n))), hNk]
      refine Finset.sum_congr rfl fun n hn => ?_
      have h1 : Θ (algebraMap (Ainf l) (Per.Acris l) (Per.zA l (ecoef l k₀ k n))) =
          (l : Per.BdRp l ⧸ I) ^ k₀ * ψ ((n.factorial : ℚ)⁻¹) * (lam ^ k) ^ n := by
        simp only [Θ, RingHom.comp_apply, hj]
        rw [aDp_zA_ecoef C (hk n (Finset.mem_range.1 hn))]
        simp only [ψ, lam, map_mul, map_pow, map_natCast, RingHom.comp_apply]
      have h2 : Θ (algebraMap (Ainf l) (Per.Acris l) (Per.zA l (c g)) * C.t) = z := by
        simp only [Θ, z, RingHom.comp_apply, map_mul, hj]
      rw [h1, h2]
      congr 1
      ring
    have hpv : lam ^ (k' + k) * (l : Per.BdRp l ⧸ I) ^ k' = lam ^ k := by
      have hl : lam * (l : Per.BdRp l ⧸ I) = 1 := by
        have h := congrArg ψ (inv_mul_cancel₀ (by exact_mod_cast (Fact.out : l.Prime).ne_zero : (l : ℚ) ≠ 0))
        rw [map_mul, map_natCast, map_one] at h
        exact h
      rw [pow_add, mul_comm (lam ^ k'), mul_assoc, ← mul_pow, hl, one_pow, mul_one]
    have hz : (kap C bk k₀ k Mn (c g) * (Λ.map φ).map (sigA (g : GQ l)) -
        (l : Per.Acris l) ^ k₀ • Λ.map φ).map Θ = 0 := by
      rw [← RingHom.mapMatrix_apply, map_sub, map_mul, RingHom.mapMatrix_apply, RingHom.mapMatrix_apply,
        RingHom.mapMatrix_apply, map_smul_matrix, eK, e1, e0,
        texp_cocycle ψ N hN _ _ _ _ _ z Y hpv, map_pow, map_natCast, sub_self]
    have hij := congrFun (congrFun hz i) j
    rw [Matrix.map_apply] at hij
    exact (Ideal.Quotient.eq_zero_iff_mem).1 hij
end GlobalTheory.SstPer.Cob
end
end

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism Formalism.BasicNotions Formalism.BasicNotions.Loc Formalism.WeaklyAdmissibleFiltrations Formalism.MainNotions.N TensorProduct PowerSeries GlobalTheory.Prism GlobalTheory.BKReal GlobalTheory.Per GlobalTheory.BSP GlobalTheory.MemLoc GlobalTheory.Pst GlobalTheory.BKLim GlobalTheory.Cong Matrix
open scoped Formalism.Per NNReal
set_option maxHeartbeats 1000000
theorem solution : ∀ (l : ℕ) [Fact l.Prime] (K : FinExt l) (bk : BK K) (P : LocPrime l) (AI : LocAinf l P) (T : LocTied l P AI) (C : Core l), Fits T C → ∀ (d k k₀ : ℕ) (Mn : Matrix (Fin d) (Fin d) (Wq l bk.a)) (c : ↥(GK K) → ℤ_[l]), (∀ i < d, ‖GlobalTheory.SstPer.ecoefQ l k₀ k i‖ ≤ 1) → Mn ^ d = 0 → (∀ m : ℕ, ∃ (k : ℕ) (s : bk.S), bk.E ∣ s ∧ ∀ g : ↥(GK K), aDp l (Per.σA (g : GQ l) (bk.ev s) - bk.ev s) - (l : Per.BdRp l) ^ k * (aDp l (Per.zA l (c g)) * C.j C.t) ∈ Per.FilP l m) → ∀ m : ℕ, ∃ (kk : ℕ) (Λ : Matrix (Fin d) (Fin d) (bk.S)), (∀ i j, bk.E ∣ (Λ - (l : bk.S) ^ kk • (1 : Matrix (Fin d) (Fin d) (bk.S))) i j) ∧ ∀ (g : ↥(GK K)) i j, C.j ((GlobalTheory.SstPer.kap C bk k₀ k Mn (c g) * (Λ.map ((algebraMap (Ainf l) (Per.Acris l)).comp bk.ev)).map (sigA (g : GQ l)) - (l : Per.Acris l) ^ k₀ • Λ.map ((algebraMap (Ainf l) (Per.Acris l)).comp bk.ev)) i j) ∈ Per.FilP l m := by
  first | (exact @GlobalTheory.SstPer.Cob.cocycle_cob) | (exact GlobalTheory.SstPer.Cob.cocycle_cob) | (intros; apply GlobalTheory.SstPer.Cob.cocycle_cob  <;> assumption)
