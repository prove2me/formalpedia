-- Prove2me | solution 1 for TrDegJac.basis_vector_mem_jacobian_span
-- status  : ACCEPTED   (prove)
-- author  : @mrfancypants
-- created : 2026-12-15T02:00:48.499425+00:00
-- url     : https://prove2.me/submissions/caf5ba7d-c8a3-423e-a133-cade9f37776e

import Mathlib
import Definitions.hex_4f.hex_e7.Def_TrDegJac_RatFn
import Definitions.hex_85.hex_14.Def_TrDegJac_jacobian
import Definitions.hex_ce.hex_e9.Def_TrDegJac_adjoinFamily

set_option autoImplicit false

namespace TrDegJac
section A
open MvPolynomial

theorem chain1 {F : Type*} [Field F] {n N : ℕ} (h : Fin N → MvPolynomial (Fin n) F)
    (a : MvPolynomial (Fin N) F) (k : Fin n) :
    pderiv k (aeval h a) = ∑ l, aeval h (pderiv l a) * pderiv k (h l) := by
  induction a using MvPolynomial.induction_on with
  | C r => simp only [aeval_C, algebraMap_eq, pderiv_C, map_zero, zero_mul, Finset.sum_const_zero]
  | add p q hp hq =>
    simp only [map_add, hp, hq, add_mul, Finset.sum_add_distrib]
  | mul_X p j hp =>
    simp only [map_mul, MvPolynomial.aeval_X, Derivation.leibniz, smul_eq_mul, hp,
      Finset.sum_add_distrib, Finset.mul_sum, pderiv_X, Pi.single_apply, add_mul, mul_add,
      Finset.sum_mul]
    have : ∀ l, (if j = l then (1 : MvPolynomial (Fin N) F) else 0) = if l = j then 1 else 0 := by
      intro l; simp [eq_comm]
    simp [this, mul_comm, mul_left_comm, add_comm, add_left_comm]
    have e2 : ∑ x, (pderiv k) (h x) * (bind₁ h) (if x = j then p else 0)
        = (pderiv k) (h j) * (bind₁ h) p := by
      rw [Finset.sum_eq_single j]
      · simp
      · intro b _ hb; simp [hb]
      · simp
    simp only [mul_add, Finset.sum_add_distrib]
    rw [e2]
    exact congrArg₂ (· + ·) rfl (Finset.sum_congr rfl (fun _ _ => by ring))

theorem chain2 {F : Type*} [Field F] {n N : ℕ} (h : Fin N → MvPolynomial (Fin n) F)
    (x : MvPolynomial (Fin n) F) (Qm : Polynomial (MvPolynomial (Fin N) F)) :
    ∃ c : Fin N → MvPolynomial (Fin n) F, ∀ k : Fin n,
      pderiv k (Qm.eval₂ (MvPolynomial.aeval h).toRingHom x) = ∑ l, c l * pderiv k (h l) +
        (Polynomial.derivative Qm).eval₂ (MvPolynomial.aeval h).toRingHom x * pderiv k x := by
  induction Qm using Polynomial.induction_on' with
  | add p q hp hq =>
    obtain ⟨c1, h1⟩ := hp
    obtain ⟨c2, h2⟩ := hq
    refine ⟨c1 + c2, fun k => ?_⟩
    simp only [Polynomial.eval₂_add, map_add, Polynomial.derivative_add, h1, h2, Pi.add_apply, add_mul,
      Finset.sum_add_distrib]
    ring
  | monomial n a =>
    refine ⟨fun l => aeval h (pderiv l a) * x ^ n, fun k => ?_⟩
    simp only [Polynomial.eval₂_monomial, Polynomial.derivative_monomial, map_mul, Derivation.leibniz,
      Derivation.leibniz_pow, smul_eq_mul, chain1 h a k, Finset.sum_mul]
    simp only [AlgHom.toRingHom_eq_coe, RingHom.coe_coe, chain1 h a k, map_natCast, nsmul_eq_mul,
      Finset.mul_sum, Finset.sum_mul]
    ring


end A
section B
open Polynomial
theorem step1 {F : Type*} [Field F] (p : ℕ) [CharP F p] (hp : p.Prime)
    {n N : ℕ} (h : Fin N → MvPolynomial (Fin n) F) (i : Fin n)
    (hdeg : Module.rank (adjoinFamily h)
        (IntermediateField.adjoin (adjoinFamily h) {toRatFn (MvPolynomial.X i : MvPolynomial (Fin n) F)}) < (p : Cardinal)) :
    IsIntegral (adjoinFamily h) (toRatFn (MvPolynomial.X i : MvPolynomial (Fin n) F)) ∧
    (minpoly (adjoinFamily h) (toRatFn (MvPolynomial.X i : MvPolynomial (Fin n) F))).natDegree < p := by
  set K := adjoinFamily h
  set x : RatFn F n := toRatFn (MvPolynomial.X i : MvPolynomial (Fin n) F) with hx
  have hfin : Module.Finite K (IntermediateField.adjoin K {x}) := by
    haveI : Module.Free K (IntermediateField.adjoin K {x}) := Module.Free.of_divisionRing _ _
    rw [← Module.rank_lt_aleph0_iff]
    exact lt_trans hdeg (Cardinal.natCast_lt_aleph0)
  have hint : IsIntegral K x := by
    have : IsIntegral K (⟨x, IntermediateField.subset_adjoin K {x} rfl⟩ : IntermediateField.adjoin K {x}) :=
      (Algebra.IsIntegral.of_finite K (IntermediateField.adjoin K {x})).isIntegral _
    exact (IntermediateField.isIntegral_iff).mp this
  refine ⟨hint, ?_⟩
  have := IntermediateField.adjoin.finrank hint
  haveI : Module.Free K (IntermediateField.adjoin K {x}) := Module.Free.of_divisionRing _ _
  have h2 : Module.rank K (IntermediateField.adjoin K {x}) = (Module.finrank K (IntermediateField.adjoin K {x}) : Cardinal) :=
    (Module.finrank_eq_rank K _).symm
  rw [h2] at hdeg
  have := Nat.cast_lt.mp hdeg
  rwa [IntermediateField.adjoin.finrank hint] at this


open IntermediateField.algebraAdjoinAdjoin in
theorem step2 {F E : Type*} [Field F] [Field E] [Algebra F E] (S : Set E) (x : E)
    (hint : IsIntegral (IntermediateField.adjoin F S) x)
    (hd : derivative (minpoly (IntermediateField.adjoin F S) x) ≠ 0)
    (hd2 : (derivative (minpoly (IntermediateField.adjoin F S) x)).natDegree <
        (minpoly (IntermediateField.adjoin F S) x).natDegree) :
    ∃ Q' : Polynomial (Algebra.adjoin F S), aeval x Q' = 0 ∧ aeval x (derivative Q') ≠ 0 := by
  set K := IntermediateField.adjoin F S
  set P := minpoly K x
  obtain ⟨b, hb, hQ⟩ := IsLocalization.integerNormalization_spec (nonZeroDivisors (Algebra.adjoin F S)) P
  set Q' := IsLocalization.integerNormalization (nonZeroDivisors (Algebra.adjoin F S)) P
  refine ⟨Q', IsLocalization.integerNormalization_aeval_eq_zero _ P (minpoly.aeval K x), ?_⟩
  have h1 : aeval x (derivative Q') = aeval x ((derivative Q').map (algebraMap (Algebra.adjoin F S) K)) := by
    rw [aeval_map_algebraMap]
  rw [h1, ← Polynomial.derivative_map, hQ, derivative_smul]
  have hP' : aeval x (derivative P) ≠ 0 := by
    intro h0
    have := minpoly.degree_le_of_ne_zero K x hd h0
    exact absurd (Polynomial.natDegree_le_natDegree this) (not_le.mpr hd2)
  rw [← IsScalarTower.algebraMap_smul K b, map_smul, Algebra.smul_def]
  refine mul_ne_zero ?_ hP'
  have hb0 : b ≠ 0 := nonZeroDivisors.ne_zero hb
  have hb1 : algebraMap (Algebra.adjoin F S) K b ≠ 0 :=
    (map_ne_zero_iff _ (IsFractionRing.injective _ _)).mpr hb0
  exact (map_ne_zero_iff _ (algebraMap K E).injective).mpr hb1

theorem step3 {F : Type*} [Field F] {n N : ℕ} (h : Fin N → MvPolynomial (Fin n) F) (i : Fin n)
    (Q' : Polynomial (Algebra.adjoin F (Set.range fun l => toRatFn (h l))))
    (h0 : aeval (toRatFn (MvPolynomial.X i : MvPolynomial (Fin n) F)) Q' = 0)
    (h1 : aeval (toRatFn (MvPolynomial.X i : MvPolynomial (Fin n) F)) (derivative Q') ≠ 0) :
    ∃ Qm : Polynomial (MvPolynomial (Fin N) F),
      Qm.eval₂ (MvPolynomial.aeval h).toRingHom (MvPolynomial.X i) = 0 ∧
      (derivative Qm).eval₂ (MvPolynomial.aeval h).toRingHom (MvPolynomial.X i) ≠ 0 := by
  let A := Algebra.adjoin F (Set.range fun l => toRatFn (h l))
  let T : MvPolynomial (Fin n) F →ₐ[F] RatFn F n := IsScalarTower.toAlgHom F _ _
  have hT : ∀ q, toRatFn q = T q := fun q => rfl
  have hTinj : Function.Injective T := IsFractionRing.injective _ _
  let φ' : MvPolynomial (Fin N) F →ₐ[F] A :=
    MvPolynomial.aeval (fun l => (⟨toRatFn (h l), Algebra.subset_adjoin ⟨l, rfl⟩⟩ : A))
  have hcomp : A.val.comp φ' = T.comp (MvPolynomial.aeval h) := by
    apply MvPolynomial.algHom_ext
    intro l
    simp [φ', hT]
  have hsurj : Function.Surjective φ' := by
    intro a
    have ha : a.1 ∈ (MvPolynomial.aeval (R := F) (fun l => toRatFn (h l))).range := by
      rw [← Algebra.adjoin_range_eq_range_aeval]; exact a.2
    obtain ⟨u, hu⟩ := ha
    refine ⟨u, Subtype.ext ?_⟩
    have := DFunLike.congr_fun hcomp u
    simp only [AlgHom.comp_apply] at this
    rw [show (φ' u).1 = A.val (φ' u) from rfl, this]
    rw [← hu]
    have h2 : T.comp (MvPolynomial.aeval h) = MvPolynomial.aeval (R := F) (fun l => toRatFn (h l)) := by
      apply MvPolynomial.algHom_ext
      intro l
      simp [hT]
    exact (DFunLike.congr_fun h2 u)
  obtain ⟨Qm, hQm⟩ := Polynomial.map_surjective (φ' : MvPolynomial (Fin N) F →+* A) hsurj Q'
  have key : ∀ R : Polynomial A, ∀ Rm : Polynomial (MvPolynomial (Fin N) F),
      Rm.map (φ' : MvPolynomial (Fin N) F →+* A) = R →
      aeval (toRatFn (MvPolynomial.X i : MvPolynomial (Fin n) F)) R =
        T (Rm.eval₂ (MvPolynomial.aeval h).toRingHom (MvPolynomial.X i)) := by
    intro R Rm hR
    rw [← hR, Polynomial.aeval_def, Polynomial.eval₂_map]
    have hc : (algebraMap A (RatFn F n)).comp (φ' : MvPolynomial (Fin N) F →+* A) =
        (T : MvPolynomial (Fin n) F →+* RatFn F n).comp (MvPolynomial.aeval h).toRingHom :=
      RingHom.ext fun u => DFunLike.congr_fun hcomp u
    rw [hc]
    exact (Polynomial.hom_eval₂ Rm (MvPolynomial.aeval h).toRingHom
      (T : MvPolynomial (Fin n) F →+* RatFn F n) (MvPolynomial.X i)).symm
  refine ⟨Qm, ?_, ?_⟩
  · apply hTinj
    rw [← key Q' Qm hQm, h0, map_zero]
  · intro hz
    apply h1
    rw [key (derivative Q') (derivative Qm) (by rw [← Polynomial.derivative_map, hQm]), hz, map_zero]

end B

end TrDegJac

open TrDegJac

theorem solution {F : Type*} [Field F] (p : ℕ) [CharP F p] (hp : p.Prime)
    {n N : ℕ} (h : Fin N → MvPolynomial (Fin n) F) (i : Fin n)
    (hdeg : Module.rank (adjoinFamily h)
        (IntermediateField.adjoin (adjoinFamily h) {toRatFn (MvPolynomial.X i : MvPolynomial (Fin n) F)}) < (p : Cardinal)) :
    (Pi.single i 1 : Fin n → RatFn F n) ∈ LinearMap.range (jacobian h).mulVecLin := by
  classical
  obtain ⟨hint, hlt⟩ := step1 p hp h i hdeg
  have hK : adjoinFamily h = IntermediateField.adjoin F (Set.range fun l => toRatFn (h l)) := rfl
  have hint' : IsIntegral (IntermediateField.adjoin F (Set.range fun l => toRatFn (h l)))
      (toRatFn (MvPolynomial.X i : MvPolynomial (Fin n) F)) := hint
  have hlt' : (minpoly (IntermediateField.adjoin F (Set.range fun l => toRatFn (h l)))
      (toRatFn (MvPolynomial.X i : MvPolynomial (Fin n) F))).natDegree < p := hlt
  set K := IntermediateField.adjoin F (Set.range fun l => toRatFn (h l)) with hKdef
  set x : RatFn F n := toRatFn (MvPolynomial.X i : MvPolynomial (Fin n) F) with hx
  set P := minpoly K x with hP
  have hpos : 0 < P.natDegree := minpoly.natDegree_pos hint'
  haveI : CharP K p := charP_of_injective_algebraMap (algebraMap F K).injective p
  have hd : Polynomial.derivative P ≠ 0 := by
    intro h0
    have := Polynomial.coeff_derivative P (P.natDegree - 1)
    rw [h0, Polynomial.coeff_zero, Nat.sub_add_cancel hpos] at this
    have hm : P.coeff P.natDegree ≠ 0 := by
      rw [(minpoly.monic hint').coeff_natDegree]; exact one_ne_zero
    have hc : ((P.natDegree - 1 : ℕ) : K) + 1 ≠ 0 := by
      rw [← Nat.cast_succ, Nat.succ_eq_add_one, Nat.sub_add_cancel hpos]
      intro h1
      have := (CharP.cast_eq_zero_iff K p P.natDegree).mp h1
      exact absurd (Nat.le_of_dvd hpos this) (not_le.mpr hlt')
    exact mul_ne_zero hm hc |>.elim (by simpa using this.symm)
  have hd2 : (Polynomial.derivative P).natDegree < P.natDegree :=
    Polynomial.natDegree_derivative_lt hpos.ne'
  obtain ⟨Q', hQ0, hQ1⟩ := step2 (Set.range fun l => toRatFn (h l)) x hint' hd hd2
  obtain ⟨Qm, hq0, hq1⟩ := step3 h i Q' hQ0 hQ1
  obtain ⟨c, hc⟩ := chain2 h (MvPolynomial.X i) Qm
  set d := (Polynomial.derivative Qm).eval₂ (MvPolynomial.aeval h).toRingHom (MvPolynomial.X i) with hdd
  let T : MvPolynomial (Fin n) F →ₐ[F] RatFn F n := IsScalarTower.toAlgHom F _ _
  have hTinj : Function.Injective T := IsFractionRing.injective _ _
  have hTd : T d ≠ 0 := fun h0 => hq1 (hTinj (by rw [h0, map_zero]))
  refine ⟨fun l => -(T d)⁻¹ * T (c l), ?_⟩
  funext k
  have hk := hc k
  rw [hq0, map_zero] at hk
  have hk2 := congrArg T hk
  simp only [map_zero, map_add, map_mul, map_sum] at hk2
  simp only [Matrix.mulVecLin_apply, Matrix.mulVec, dotProduct, jacobian]
  have hpd : T ((MvPolynomial.pderiv k) (MvPolynomial.X i)) = (Pi.single i 1 : Fin n → RatFn F n) k := by
    rw [MvPolynomial.pderiv_X]
    by_cases hki : k = i
    · subst hki; simp
    · simp [Pi.single_apply, hki, Ne.symm hki]
  rw [hpd] at hk2
  have : ∑ l, toRatFn ((MvPolynomial.pderiv k) (h l)) * (-(T d)⁻¹ * T (c l)) =
      -(T d)⁻¹ * ∑ l, T (c l) * T ((MvPolynomial.pderiv k) (h l)) := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl (fun l _ => ?_)
    show T _ * _ = _
    ring
  rw [this]
  have h3 : ∑ l, T (c l) * T ((MvPolynomial.pderiv k) (h l)) = - (T d * (Pi.single i 1 : Fin n → RatFn F n) k) := by
    linear_combination (-1 : RatFn F n) * hk2
  rw [h3]
  field_simp

