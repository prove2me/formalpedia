-- Prove2me | solution 1 for PrettyGoodShadow.lemma_4_8
-- status  : ACCEPTED   (prove)
-- author  : @wurtle
-- created : 2026-12-17T22:56:03.542481+00:00
-- url     : https://prove2.me/submissions/ded29aa0-7ef4-4972-92c2-0b6ebf27ed40

import Mathlib
import Definitions.hex_a1.hex_50.Def_WildeQIT_IsDensityOperator
import Definitions.hex_c0.hex_0e.Def_PrettyGoodShadow_pgmEffect
import Definitions.hex_f2.hex_89.Def_QAlgorithms_Defs_Ensemble
import Definitions.hex_7c.hex_d4.Def_PrettyGoodShadow_failureProb
import Theorems.hex_70.hex_c4.Thm_PrettyGoodShadow_lemma_3_2
import Theorems.hex_dc.hex_e2.Thm_RobustOpt2009_RobustMDP_RobustDP_finite_pinsker
import Definitions.hex_53.hex_cf.Def_PrettyGoodShadow_Delta

set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option linter.style.haveILetI false

open MeasureTheory Filter Topology Matrix
open scoped ComplexOrder MatrixOrder Matrix.Norms.L2Operator Kronecker

open PrettyGoodShadow
open DimFreeShadow (ensembleState)
open ShadowTomography.UpperBound (tensorPow)
open QAlgorithms.Papers.Independent.Dependency50.P21 (relativeEntropy IsSupported)

namespace P31

/-- The scalar kernel `u ↦ (u + t)⁻¹` on `u ≠ 0`, `0 ↦ 0`. -/
noncomputable def fk (t u : ℝ) : ℝ := if u = 0 then 0 else (u + t)⁻¹

theorem integrableOn_inv_sq (m : ℝ) (hm : 0 < m) :
    IntegrableOn (fun t : ℝ => ((m + t) ^ 2)⁻¹) (Set.Ioi 0) := by
  have hcont : ContinuousWithinAt (fun t : ℝ => -(m + t)⁻¹) (Set.Ici 0) 0 := by
    apply ContinuousAt.continuousWithinAt
    apply ContinuousAt.neg
    apply ContinuousAt.inv₀ (by fun_prop)
    simp; linarith
  refine integrableOn_Ioi_deriv_of_nonneg (l := 0) hcont (fun t ht => ?_) (fun t ht => by positivity) ?_
  · have hpos : m + t ≠ 0 := by have : (0:ℝ) < t := ht; linarith
    exact (((hasDerivAt_id t).const_add m).inv hpos).neg.congr_deriv
      (by simp only [id, neg_div, neg_neg, one_div])
  · have : Tendsto (fun t : ℝ => (m + t)⁻¹) atTop (𝓝 0) :=
      tendsto_inv_atTop_zero.comp (tendsto_atTop_add_const_left _ _ tendsto_id)
    simpa using this.neg

theorem fk_nonneg (t u : ℝ) (ht : 0 < t) (hu : 0 ≤ u) : 0 ≤ fk t u := by
  unfold fk; split_ifs
  · exact le_rfl
  · exact inv_nonneg.mpr (by linarith)

theorem integrableOn_fk_mul (u v : ℝ) (hu : 0 ≤ u) (hv : 0 ≤ v) :
    IntegrableOn (fun t : ℝ => fk t u * fk t v) (Set.Ioi 0) := by
  by_cases hu0 : u = 0
  · simp [fk, hu0]
  by_cases hv0 : v = 0
  · simp [fk, hv0]
  have hu' : 0 < u := lt_of_le_of_ne hu (Ne.symm hu0)
  have hv' : 0 < v := lt_of_le_of_ne hv (Ne.symm hv0)
  set m := min u v with hmdef
  have hm : 0 < m := lt_min hu' hv'
  refine (integrableOn_inv_sq m hm).mono' ?_ ?_
  · apply Measurable.aestronglyMeasurable
    simp only [fk, hu0, hv0, if_false]
    fun_prop
  · refine (ae_restrict_iff' measurableSet_Ioi).mpr (ae_of_all _ (fun t ht => ?_))
    have ht' : (0 : ℝ) < t := ht
    simp only [fk, hu0, hv0, if_false, Real.norm_eq_abs]
    have h1 : 0 < u + t := by linarith
    have h2 : 0 < v + t := by linarith
    have h3 : 0 < m + t := by linarith
    rw [abs_of_nonneg (by positivity)]
    rw [← mul_inv]
    apply inv_anti₀ (by positivity)
    have hmu : m + t ≤ u + t := by linarith [min_le_left u v]
    have hmv : m + t ≤ v + t := by linarith [min_le_right u v]
    nlinarith

theorem integral_fk_sq (u : ℝ) (hu : 0 ≤ u) :
    ∫ t in Set.Ioi (0 : ℝ), u * (fk t u * fk t u) = if u = 0 then 0 else 1 := by
  by_cases hu0 : u = 0
  · simp [fk, hu0]
  have hu' : 0 < u := lt_of_le_of_ne hu (Ne.symm hu0)
  rw [if_neg hu0]
  have hcont : ContinuousWithinAt (fun t : ℝ => -(u * (u + t)⁻¹)) (Set.Ici 0) 0 := by
    apply ContinuousAt.continuousWithinAt
    apply ContinuousAt.neg
    apply ContinuousAt.mul continuousAt_const
    apply ContinuousAt.inv₀ (by fun_prop)
    simp; linarith
  have hderiv : ∀ t ∈ Set.Ioi (0 : ℝ),
      HasDerivAt (fun t : ℝ => -(u * (u + t)⁻¹)) (u * (fk t u * fk t u)) t := by
    intro t ht
    have ht' : (0 : ℝ) < t := ht
    have hpos : u + t ≠ 0 := by linarith
    refine ((((hasDerivAt_id t).const_add u).inv hpos).const_mul u).neg.congr_deriv ?_
    simp only [fk, hu0, if_false, id]
    field_simp
  have hint : IntegrableOn (fun t : ℝ => u * (fk t u * fk t u)) (Set.Ioi 0) :=
    (integrableOn_fk_mul u u hu hu).const_mul u
  have hlim : Tendsto (fun t : ℝ => -(u * (u + t)⁻¹)) atTop (𝓝 0) := by
    have : Tendsto (fun t : ℝ => (u + t)⁻¹) atTop (𝓝 0) :=
      tendsto_inv_atTop_zero.comp (tendsto_atTop_add_const_left _ _ tendsto_id)
    simpa using (this.const_mul u).neg
  rw [integral_Ioi_of_hasDerivAt_of_tendsto hcont hderiv hint hlim]
  field_simp
  ring


section Spectral

variable {ι : Type} [Fintype ι] [DecidableEq ι]

theorem cfc_spec (S : Matrix ι ι ℂ) (hS : S.IsHermitian) (f : ℝ → ℝ) :
    cfc f S = (hS.eigenvectorUnitary : Matrix ι ι ℂ) *
      diagonal (fun k => ((f (hS.eigenvalues k) : ℝ) : ℂ)) *
      star (hS.eigenvectorUnitary : Matrix ι ι ℂ) := by
  rw [hS.cfc_eq f]
  rfl

theorem shiftInv_spec (S : Matrix ι ι ℂ) (hS : S.IsHermitian) (t : ℝ) :
    shiftInv S t = (hS.eigenvectorUnitary : Matrix ι ι ℂ) *
      diagonal (fun k => ((fk t (hS.eigenvalues k) : ℝ) : ℂ)) *
      star (hS.eigenvectorUnitary : Matrix ι ι ℂ) := by
  unfold shiftInv
  rw [cfc_spec S hS]
  rfl

theorem suppProj_spec (S : Matrix ι ι ℂ) (hS : S.IsHermitian) :
    suppProj S = (hS.eigenvectorUnitary : Matrix ι ι ℂ) *
      diagonal (fun k => (((if hS.eigenvalues k = 0 then 0 else 1 : ℝ)) : ℂ)) *
      star (hS.eigenvectorUnitary : Matrix ι ι ℂ) := by
  unfold suppProj
  rw [cfc_spec S hS]

theorem self_spec (S : Matrix ι ι ℂ) (hS : S.IsHermitian) :
    S = (hS.eigenvectorUnitary : Matrix ι ι ℂ) *
      diagonal (fun k => ((hS.eigenvalues k : ℝ) : ℂ)) *
      star (hS.eigenvectorUnitary : Matrix ι ι ℂ) := by
  conv_lhs => rw [hS.spectral_theorem]
  rfl

theorem U_star_mul (S : Matrix ι ι ℂ) (hS : S.IsHermitian) :
    star (hS.eigenvectorUnitary : Matrix ι ι ℂ) * (hS.eigenvectorUnitary : Matrix ι ι ℂ) = 1 :=
  Unitary.coe_star_mul_self _

theorem U_mul_star (S : Matrix ι ι ℂ) (hS : S.IsHermitian) :
    (hS.eigenvectorUnitary : Matrix ι ι ℂ) * star (hS.eigenvectorUnitary : Matrix ι ι ℂ) = 1 :=
  Unitary.coe_mul_star_self _

theorem conj_apply (U : Matrix ι ι ℂ) (g : ι → ℂ) (a b : ι) :
    (U * diagonal g * star U) a b = ∑ k, U a k * g k * star (U b k) := by
  simp only [mul_apply, diagonal_apply, Matrix.star_apply]
  refine Finset.sum_congr rfl (fun k _ => ?_)
  rw [Finset.sum_eq_single k]
  · simp
  · intro l _ hl; simp [hl]
  · simp

theorem conj_apply' (U M : Matrix ι ι ℂ) (a b : ι) :
    (U * M * star U) a b = ∑ k, ∑ l, U a k * M k l * star (U b l) := by
  simp only [mul_apply, Matrix.star_apply, Finset.sum_mul]
  rw [Finset.sum_comm]

/-- Entry formula for the integrand of `D_S`. -/
theorem integrand_apply (S X : Matrix ι ι ℂ) (hS : S.IsHermitian) (t : ℝ) (a b : ι) :
    (shiftInv S t * X * shiftInv S t) a b =
      ∑ k, ∑ l, ((hS.eigenvectorUnitary : Matrix ι ι ℂ) a k *
        (star (hS.eigenvectorUnitary : Matrix ι ι ℂ) * X * (hS.eigenvectorUnitary : Matrix ι ι ℂ)) k l *
        star ((hS.eigenvectorUnitary : Matrix ι ι ℂ) b l)) *
        (((fk t (hS.eigenvalues k) * fk t (hS.eigenvalues l) : ℝ)) : ℂ) := by
  set U : Matrix ι ι ℂ := (hS.eigenvectorUnitary : Matrix ι ι ℂ)
  set d : ι → ℂ := fun k => ((fk t (hS.eigenvalues k) : ℝ) : ℂ)
  set Y := star U * X * U
  rw [shiftInv_spec S hS t]
  have e : U * diagonal d * star U * X * (U * diagonal d * star U) =
      U * (diagonal d * Y * diagonal d) * star U := by
    simp only [Y, Matrix.mul_assoc]
  rw [e, conj_apply']
  have hD : ∀ k l, (diagonal d * Y * diagonal d) k l = d k * Y k l * d l := by
    intro k l; rw [mul_diagonal, diagonal_mul]
  refine Finset.sum_congr rfl (fun k _ => Finset.sum_congr rfl (fun l _ => ?_))
  rw [hD]
  simp only [d, Complex.ofReal_mul]
  ring

theorem integrable_integrand (S X : Matrix ι ι ℂ) (hS : S.PosSemidef) (a b : ι) :
    IntegrableOn (fun t : ℝ => (shiftInv S t * X * shiftInv S t) a b) (Set.Ioi 0) := by
  simp_rw [integrand_apply S X hS.isHermitian]
  refine integrable_finset_sum _ (fun k _ => integrable_finset_sum _ (fun l _ => ?_))
  refine Integrable.const_mul ?_ _
  exact (integrableOn_fk_mul _ _ (hS.eigenvalues_nonneg k) (hS.eigenvalues_nonneg l)).ofReal

theorem integral_integrand (S X : Matrix ι ι ℂ) (hS : S.PosSemidef) (a b : ι) :
    ∫ t in Set.Ioi (0 : ℝ), (shiftInv S t * X * shiftInv S t) a b =
      ∑ k, ∑ l, ((hS.isHermitian.eigenvectorUnitary : Matrix ι ι ℂ) a k *
        (star (hS.isHermitian.eigenvectorUnitary : Matrix ι ι ℂ) * X *
          (hS.isHermitian.eigenvectorUnitary : Matrix ι ι ℂ)) k l *
        star ((hS.isHermitian.eigenvectorUnitary : Matrix ι ι ℂ) b l)) *
        (((∫ t in Set.Ioi (0 : ℝ), fk t (hS.isHermitian.eigenvalues k) *
          fk t (hS.isHermitian.eigenvalues l) : ℝ)) : ℂ) := by
  simp_rw [integrand_apply S X hS.isHermitian]
  rw [integral_finset_sum _ (fun k _ => integrable_finset_sum _ (fun l _ =>
    ((integrableOn_fk_mul _ _ (hS.eigenvalues_nonneg k) (hS.eigenvalues_nonneg l)).ofReal.const_mul _)))]
  refine Finset.sum_congr rfl (fun k _ => ?_)
  rw [integral_finset_sum _ (fun l _ =>
    ((integrableOn_fk_mul _ _ (hS.eigenvalues_nonneg k) (hS.eigenvalues_nonneg l)).ofReal.const_mul _))]
  refine Finset.sum_congr rfl (fun l _ => ?_)
  rw [integral_const_mul, integral_complex_ofReal]

theorem divS_self (S : Matrix ι ι ℂ) (hS : S.PosSemidef) : divS S S = suppProj S := by
  set hH := hS.isHermitian
  set U : Matrix ι ι ℂ := (hH.eigenvectorUnitary : Matrix ι ι ℂ) with hU
  set lam := hH.eigenvalues with hlam
  have hY : star U * S * U = diagonal (fun k => ((lam k : ℝ) : ℂ)) := by
    conv_lhs => rw [self_spec S hH]
    rw [show star U * (U * diagonal (fun k => ((lam k : ℝ) : ℂ)) * star U) * U =
      (star U * U) * diagonal (fun k => ((lam k : ℝ) : ℂ)) * (star U * U) by
        simp only [Matrix.mul_assoc]]
    rw [U_star_mul S hH, Matrix.one_mul, Matrix.mul_one]
  ext a b
  unfold divS
  rw [integral_integrand S S hS a b, suppProj_spec S hH, conj_apply]
  refine Finset.sum_congr rfl (fun k _ => ?_)
  rw [Finset.sum_eq_single k]
  · rw [show (star (hS.isHermitian.eigenvectorUnitary : Matrix ι ι ℂ) * S *
        (hS.isHermitian.eigenvectorUnitary : Matrix ι ι ℂ)) = star U * S * U from rfl, hY,
      diagonal_apply_eq]
    have hi := integral_fk_sq (lam k) (hS.eigenvalues_nonneg k)
    rw [integral_const_mul] at hi
    have hc : ((lam k : ℝ) : ℂ) * (((∫ t in Set.Ioi (0 : ℝ), fk t (lam k) * fk t (lam k)) : ℝ) : ℂ) =
        (((if lam k = 0 then 0 else 1 : ℝ)) : ℂ) := by
      rw [← Complex.ofReal_mul, hi]
    calc U a k * ((lam k : ℝ) : ℂ) * star (U b k) *
          (((∫ t in Set.Ioi (0 : ℝ), fk t (lam k) * fk t (lam k)) : ℝ) : ℂ)
        = U a k * (((lam k : ℝ) : ℂ) *
            (((∫ t in Set.Ioi (0 : ℝ), fk t (lam k) * fk t (lam k)) : ℝ) : ℂ)) * star (U b k) := by
          ring
      _ = U a k * (((if lam k = 0 then 0 else 1 : ℝ)) : ℂ) * star (U b k) := by rw [hc]
  · intro l _ hl
    rw [show (star (hS.isHermitian.eigenvectorUnitary : Matrix ι ι ℂ) * S *
        (hS.isHermitian.eigenvectorUnitary : Matrix ι ι ℂ)) = star U * S * U from rfl, hY,
      diagonal_apply_ne _ (Ne.symm hl)]
    simp
  · simp

theorem shiftInv_isHermitian (S : Matrix ι ι ℂ) (hS : S.IsHermitian) (t : ℝ) :
    (shiftInv S t).IsHermitian := by
  rw [shiftInv_spec S hS t]
  apply isHermitian_mul_mul_conjTranspose
  simp [IsHermitian, diagonal_conjTranspose]

theorem integrand_posSemidef (S X : Matrix ι ι ℂ) (hS : S.IsHermitian) (hX : X.PosSemidef)
    (t : ℝ) : (shiftInv S t * X * shiftInv S t).PosSemidef := by
  have h := hX.conjTranspose_mul_mul_same (shiftInv S t)
  rwa [(shiftInv_isHermitian S hS t).eq] at h

theorem divS_isHermitian (S X : Matrix ι ι ℂ) (hS : S.IsHermitian) (hX : X.IsHermitian) :
    (divS S X).IsHermitian := by
  ext a b
  simp only [conjTranspose_apply, divS]
  rw [Complex.star_def, ← integral_conj]
  congr 1
  funext t
  have hQ : (shiftInv S t * X * shiftInv S t).IsHermitian := by
    have := isHermitian_conjTranspose_mul_mul (shiftInv S t) hX
    rwa [(shiftInv_isHermitian S hS t).eq] at this
  have := congrFun (congrFun hQ a) b
  rw [conjTranspose_apply] at this
  simpa using this

theorem divS_posSemidef (S X : Matrix ι ι ℂ) (hS : S.PosSemidef) (hX : X.PosSemidef) :
    (divS S X).PosSemidef := by
  rw [posSemidef_iff_dotProduct_mulVec]
  refine ⟨divS_isHermitian S X hS.isHermitian hX.isHermitian, fun v => ?_⟩
  have hq : star v ⬝ᵥ (divS S X *ᵥ v) = ∫ t in Set.Ioi (0 : ℝ),
      star v ⬝ᵥ ((shiftInv S t * X * shiftInv S t) *ᵥ v) := by
    have hI : ∀ a b, IntegrableOn (fun t : ℝ => star (v a) *
        ((shiftInv S t * X * shiftInv S t) a b * v b)) (Set.Ioi 0) :=
      fun a b => ((integrable_integrand S X hS a b).mul_const _).const_mul _
    simp only [dotProduct, mulVec, divS, Pi.star_apply]
    calc ∑ a, star (v a) * ∑ b, (∫ t in Set.Ioi (0 : ℝ), (shiftInv S t * X * shiftInv S t) a b) * v b
        = ∑ a, ∑ b, star (v a) * ((∫ t in Set.Ioi (0 : ℝ),
            (shiftInv S t * X * shiftInv S t) a b) * v b) := by
          simp_rw [Finset.mul_sum]
      _ = ∑ a, ∑ b, ∫ t in Set.Ioi (0 : ℝ), star (v a) *
            ((shiftInv S t * X * shiftInv S t) a b * v b) := by
          refine Finset.sum_congr rfl (fun a _ => Finset.sum_congr rfl (fun b _ => ?_))
          rw [integral_const_mul, integral_mul_const]
      _ = ∑ a, ∫ t in Set.Ioi (0 : ℝ), ∑ b, star (v a) *
            ((shiftInv S t * X * shiftInv S t) a b * v b) := by
          refine Finset.sum_congr rfl (fun a _ => ?_)
          rw [integral_finset_sum _ (fun b _ => hI a b)]
      _ = ∫ t in Set.Ioi (0 : ℝ), ∑ a, ∑ b, star (v a) *
            ((shiftInv S t * X * shiftInv S t) a b * v b) := by
          rw [integral_finset_sum _ (fun a _ => integrable_finset_sum _ (fun b _ => hI a b))]
      _ = ∫ t in Set.Ioi (0 : ℝ), ∑ a, star (v a) *
            ∑ b, (shiftInv S t * X * shiftInv S t) a b * v b := by
          simp_rw [Finset.mul_sum]
  rw [hq]
  have hnn : ∀ t, 0 ≤ star v ⬝ᵥ ((shiftInv S t * X * shiftInv S t) *ᵥ v) := fun t =>
    ((posSemidef_iff_dotProduct_mulVec.mp (integrand_posSemidef S X hS.isHermitian hX t)).2 v)
  have hre : ∀ t, star v ⬝ᵥ ((shiftInv S t * X * shiftInv S t) *ᵥ v) =
      (((star v ⬝ᵥ ((shiftInv S t * X * shiftInv S t) *ᵥ v)).re : ℝ) : ℂ) := by
    intro t
    have h := Complex.nonneg_iff.mp (hnn t)
    apply Complex.ext
    · simp
    · simp [← h.2]
  have hfun : (fun t : ℝ => star v ⬝ᵥ ((shiftInv S t * X * shiftInv S t) *ᵥ v)) =
      fun t : ℝ => (((star v ⬝ᵥ ((shiftInv S t * X * shiftInv S t) *ᵥ v)).re : ℝ) : ℂ) :=
    funext hre
  rw [hfun, integral_complex_ofReal]
  apply Complex.zero_le_real.mpr
  apply integral_nonneg
  intro t
  exact (Complex.nonneg_iff.mp (hnn t)).1

theorem divS_sum {Y : Type} [Fintype Y] (S : Matrix ι ι ℂ) (hS : S.PosSemidef)
    (X : Y → Matrix ι ι ℂ) : divS S (∑ y, X y) = ∑ y, divS S (X y) := by
  ext a b
  rw [Matrix.sum_apply]
  unfold divS
  rw [← integral_finset_sum _ (fun y _ => integrable_integrand S (X y) hS a b)]
  congr 1
  funext t
  rw [Matrix.mul_sum, Matrix.sum_mul, Matrix.sum_apply]

theorem trace_mul_posSemidef_nonneg (M P : Matrix ι ι ℂ) (hM : M.PosSemidef) (hP : P.PosSemidef) :
    0 ≤ (M * P).trace := by
  obtain ⟨B, hB⟩ := CStarAlgebra.nonneg_iff_eq_star_mul_self.mp hP.nonneg
  have hB' : P = Bᴴ * B := hB
  rw [hB', ← Matrix.mul_assoc, Matrix.trace_mul_comm, ← Matrix.mul_assoc]
  exact (hM.mul_mul_conjTranspose_same B).trace_nonneg

theorem posSemidef_finset_sum' {Y : Type} (s : Finset Y) (A : Y → Matrix ι ι ℂ)
    (h : ∀ i ∈ s, (A i).PosSemidef) : (∑ i ∈ s, A i).PosSemidef := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using PosSemidef.zero
  | insert j s hj ih =>
    rw [Finset.sum_insert hj]
    exact (h j (Finset.mem_insert_self j s)).add (ih (fun i hi => h i (Finset.mem_insert_of_mem hi)))

/-- If `c R ≤ B` with `c > 0`, then `R` lives on the support of `B`: `Tr(Π_B R) = Tr R`. -/
theorem trace_suppProj_mul (B R : Matrix ι ι ℂ) (hB : B.PosSemidef) (hR : R.PosSemidef) (c : ℝ)
    (hc : 0 < c) (hle : (B - (c : ℂ) • R).PosSemidef) : (suppProj B * R).trace = R.trace := by
  set hH := hB.isHermitian
  set U : Matrix ι ι ℂ := (hH.eigenvectorUnitary : Matrix ι ι ℂ) with hU
  set lam := hH.eigenvalues with hlam
  set G := star U * R * U with hG
  have hY : star U * B * U = diagonal (fun k => ((lam k : ℝ) : ℂ)) := by
    conv_lhs => rw [self_spec B hH]
    rw [show star U * (U * diagonal (fun k => ((lam k : ℝ) : ℂ)) * star U) * U =
      (star U * U) * diagonal (fun k => ((lam k : ℝ) : ℂ)) * (star U * U) by
        simp only [Matrix.mul_assoc]]
    rw [U_star_mul B hH, Matrix.one_mul, Matrix.mul_one]
  have hGpsd : G.PosSemidef := by
    have := hR.conjTranspose_mul_mul_same U
    simpa [hG, Matrix.star_eq_conjTranspose] using this
  have hDpsd : (star U * (B - (c : ℂ) • R) * U).PosSemidef := by
    have := hle.conjTranspose_mul_mul_same U
    simpa [Matrix.star_eq_conjTranspose] using this
  have hzero : ∀ k, lam k = 0 → G k k = 0 := by
    intro k hk
    have h1 : 0 ≤ (star U * (B - (c : ℂ) • R) * U) k k := hDpsd.diag_nonneg
    have e : star U * (B - (c : ℂ) • R) * U = star U * B * U - (c : ℂ) • G := by
      rw [hG, Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_smul, Matrix.smul_mul]
    rw [e, hY, Matrix.sub_apply, diagonal_apply_eq, hk, Matrix.smul_apply, smul_eq_mul] at h1
    have h2 : 0 ≤ G k k := hGpsd.diag_nonneg
    have h1' := Complex.nonneg_iff.mp h1
    have h2' := Complex.nonneg_iff.mp h2
    simp only [Complex.ofReal_zero, zero_sub, Complex.neg_re, Complex.mul_re, Complex.ofReal_re,
      Complex.ofReal_im, zero_mul, sub_zero, Complex.neg_im, Complex.mul_im, add_zero] at h1'
    apply Complex.ext
    · have : c * (G k k).re ≤ 0 := by linarith [h1'.1]
      have : (G k k).re ≤ 0 := by
        by_contra hcon; push_neg at hcon; nlinarith
      simp only [Complex.zero_re]; linarith [h2'.1]
    · simp only [Complex.zero_im]; exact h2'.2.symm
  have htrR : R.trace = ∑ k, G k k := by
    have : G.trace = R.trace := by
      rw [hG, Matrix.trace_mul_comm, ← Matrix.mul_assoc, U_mul_star B hH, Matrix.one_mul]
    rw [← this]; rfl
  have htrP : (suppProj B * R).trace = ∑ k, (((if lam k = 0 then 0 else 1 : ℝ)) : ℂ) * G k k := by
    rw [suppProj_spec B hH]
    rw [show U * diagonal (fun k => (((if lam k = 0 then 0 else 1 : ℝ)) : ℂ)) * star U * R =
        U * (diagonal (fun k => (((if lam k = 0 then 0 else 1 : ℝ)) : ℂ)) * (star U * R)) by
      simp only [Matrix.mul_assoc]]
    rw [Matrix.trace_mul_comm, ← Matrix.mul_assoc]
    rw [show diagonal (fun k => (((if lam k = 0 then 0 else 1 : ℝ)) : ℂ)) * star U * R * U =
        diagonal (fun k => (((if lam k = 0 then 0 else 1 : ℝ)) : ℂ)) * G by
      rw [hG]; simp only [Matrix.mul_assoc]]
    simp [Matrix.trace, diagonal_mul]
  rw [htrP, htrR]
  refine Finset.sum_congr rfl (fun k _ => ?_)
  by_cases hk : lam k = 0
  · rw [hzero k hk]; simp
  · simp [hk]

end Spectral

section Tensor

variable {d : Type} [Fintype d] [DecidableEq d] {T : ℕ}

def tprod (A : Fin T → Matrix d d ℂ) : Matrix (Fin T → d) (Fin T → d) ℂ :=
  fun x y => ∏ i, A i (x i) (y i)

theorem tprod_mul (A B : Fin T → Matrix d d ℂ) :
    tprod A * tprod B = tprod (fun i => A i * B i) := by
  ext x z
  simp only [tprod, mul_apply]
  simp_rw [← Finset.prod_mul_distrib]
  rw [← Fintype.prod_sum (fun i (b : d) => A i (x i) b * B i b (z i))]

theorem tprod_conjTranspose (A : Fin T → Matrix d d ℂ) :
    (tprod A)ᴴ = tprod (fun i => (A i)ᴴ) := by
  ext x y
  simp [tprod, conjTranspose_apply, star_prod]

theorem tprod_posSemidef (A : Fin T → Matrix d d ℂ) (hA : ∀ i, (A i).PosSemidef) :
    (tprod A).PosSemidef := by
  have hB : ∀ i, ∃ B : Matrix d d ℂ, A i = Bᴴ * B := fun i => by
    obtain ⟨B, hB⟩ := CStarAlgebra.nonneg_iff_eq_star_mul_self.mp (hA i).nonneg
    exact ⟨B, hB⟩
  choose B hB using hB
  have : tprod A = (tprod B)ᴴ * tprod B := by
    rw [tprod_conjTranspose, tprod_mul]
    congr 1
    funext i
    exact hB i
  rw [this]
  exact posSemidef_conjTranspose_mul_self _

theorem trace_tprod (A : Fin T → Matrix d d ℂ) : (tprod A).trace = ∏ i, (A i).trace := by
  simp only [Matrix.trace, diag_apply, tprod]
  exact (Fintype.prod_sum (fun i (a : d) => A i a a)).symm

theorem tensorPow_eq_tprod (ρ : Matrix d d ℂ) : tensorPow ρ T = tprod (fun _ => ρ) := rfl

end Tensor

theorem part_two {L d : Type} [Fintype L] [Fintype d] [DecidableEq d] (ρ : L → Matrix d d ℂ)
    (p : L → ℝ) (n : ℕ) (hρ : ∀ x, WildeQIT.IsDensityOperator (ρ x)) (hp : ∀ x, 0 ≤ p x)
    (_hsum : ∑ x, p x = 1) :
    (∀ y, (pgmEffect p ρ n y).PosSemidef) ∧
    ∑ y, pgmEffect p ρ n y = suppProj (ensembleState p ρ n) ∧
    (∀ x, 0 < p x → (∀ y, 0 ≤ pgmLaw p ρ n x y) ∧ ∑ y, pgmLaw p ρ n x y = 1) := by
  classical
  have hR : ∀ x, (tensorPow (ρ x) n).PosSemidef := fun x =>
    tprod_posSemidef _ (fun _ => (hρ x).1)
  have hRtr : ∀ x, (tensorPow (ρ x) n).trace = 1 := fun x => by
    rw [tensorPow_eq_tprod, trace_tprod]; simp [(hρ x).2]
  have hpR : ∀ x, ((p x : ℂ) • tensorPow (ρ x) n).PosSemidef := fun x =>
    (hR x).smul (Complex.zero_le_real.mpr (hp x))
  set B := ensembleState p ρ n with hBdef
  have hB : B.PosSemidef := by
    rw [hBdef]; unfold ensembleState
    exact posSemidef_finset_sum' _ _ (fun x _ => hpR x)
  have hM : ∀ y, (pgmEffect p ρ n y).PosSemidef := fun y => divS_posSemidef B _ hB (hpR y)
  have hsumM : ∑ y, pgmEffect p ρ n y = suppProj B := by
    unfold pgmEffect
    rw [← divS_sum B hB, ← divS_self B hB]
    rfl
  refine ⟨hM, hsumM, fun x hx => ⟨fun y => ?_, ?_⟩⟩
  · unfold pgmLaw obs
    exact (Complex.nonneg_iff.mp (trace_mul_posSemidef_nonneg _ _ (hM y) (hR x))).1
  · unfold pgmLaw obs
    rw [← Complex.re_sum, ← Matrix.trace_sum, ← Finset.sum_mul, hsumM]
    have hle : (B - ((p x : ℝ) : ℂ) • tensorPow (ρ x) n).PosSemidef := by
      have e : B - ((p x : ℝ) : ℂ) • tensorPow (ρ x) n =
          ∑ y ∈ Finset.univ.erase x, (p y : ℂ) • tensorPow (ρ y) n := by
        rw [hBdef]; unfold ensembleState
        rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ x), add_sub_cancel_left]
      rw [e]
      exact posSemidef_finset_sum' _ _ (fun y _ => hpR y)
    rw [trace_suppProj_mul B _ hB (hR x) (p x) hx hle, hRtr x]
    simp

end P31

namespace CA

section Gen
variable {ι D : Type} [Fintype ι] [DecidableEq ι] [Fintype D] [DecidableEq D]

def tprodG (A : ι → Matrix D D ℂ) : Matrix (ι → D) (ι → D) ℂ :=
  fun x y => ∏ i, A i (x i) (y i)

theorem tprodG_mul (A B : ι → Matrix D D ℂ) :
    tprodG A * tprodG B = tprodG (fun i => A i * B i) := by
  ext x z
  simp only [tprodG, mul_apply]
  simp_rw [← Finset.prod_mul_distrib]
  rw [← Fintype.prod_sum (fun i (b : D) => A i (x i) b * B i b (z i))]

theorem tprodG_conjTranspose (A : ι → Matrix D D ℂ) :
    (tprodG A)ᴴ = tprodG (fun i => (A i)ᴴ) := by
  ext x y
  simp [tprodG, conjTranspose_apply, star_prod]

theorem tprodG_posSemidef (A : ι → Matrix D D ℂ) (hA : ∀ i, (A i).PosSemidef) :
    (tprodG A).PosSemidef := by
  have hB : ∀ i, ∃ B : Matrix D D ℂ, A i = Bᴴ * B := fun i => by
    obtain ⟨B, hB⟩ := CStarAlgebra.nonneg_iff_eq_star_mul_self.mp (hA i).nonneg
    exact ⟨B, hB⟩
  choose B hB using hB
  have : tprodG A = (tprodG B)ᴴ * tprodG B := by
    rw [tprodG_conjTranspose, tprodG_mul]
    congr 1
    funext i
    exact hB i
  rw [this]
  exact posSemidef_conjTranspose_mul_self _

theorem trace_tprodG (A : ι → Matrix D D ℂ) : (tprodG A).trace = ∏ i, (A i).trace := by
  simp only [Matrix.trace, diag_apply, tprodG]
  exact (Fintype.prod_sum (fun i (a : D) => A i a a)).symm

theorem sum_tprodG {O : Type} [Fintype O] (E : ι → O → Matrix D D ℂ) :
    ∑ z : ι → O, tprodG (fun i => E i (z i)) = tprodG (fun i => ∑ o, E i o) := by
  ext x y
  simp only [Matrix.sum_apply, tprodG]
  exact (Fintype.prod_sum (fun i (o : O) => E i o (x i) (y i))).symm

theorem tprodG_one : tprodG (fun _ : ι => (1 : Matrix D D ℂ)) = 1 := by
  ext x y
  simp only [tprodG, one_apply]
  by_cases h : x = y
  · subst h; simp
  · rw [if_neg h]
    obtain ⟨i, hi⟩ : ∃ i, x i ≠ y i := by
      by_contra hcon; push_neg at hcon; exact h (funext hcon)
    exact Finset.prod_eq_zero (Finset.mem_univ i) (by simp [hi])

end Gen

section Block
variable {d : Type} [Fintype d] [DecidableEq d]

/-- `(ℂ^d)^{⊗RK}` as `R` blocks of `K` copies. -/
def blockEquiv (R K : ℕ) : (Fin (R * K) → d) ≃ (Fin R → (Fin K → d)) :=
  (Equiv.arrowCongr finProdFinEquiv.symm (Equiv.refl d)).trans (Equiv.curry (Fin R) (Fin K) d)

theorem blockEquiv_apply (R K : ℕ) (x : Fin (R * K) → d) (r : Fin R) (j : Fin K) :
    blockEquiv R K x r j = x (finProdFinEquiv (r, j)) := by
  simp [blockEquiv, Equiv.arrowCongr, Equiv.curry]

theorem tensorPow_block (ρ : Matrix d d ℂ) (R K : ℕ) :
    tensorPow ρ (R * K) =
      (tprodG (fun _ : Fin R => tensorPow ρ K)).submatrix (blockEquiv R K) (blockEquiv R K) := by
  ext x y
  simp only [submatrix_apply, tprodG, blockEquiv_apply]
  show ∏ i, ρ (x i) (y i) = ∏ r, ∏ j, ρ (x (finProdFinEquiv (r, j))) (y (finProdFinEquiv (r, j)))
  rw [← Fintype.prod_prod_type' (fun r j => ρ (x (finProdFinEquiv (r, j))) (y (finProdFinEquiv (r, j))))]
  exact (Fintype.prod_equiv finProdFinEquiv _ _ (fun _ => rfl)).symm

end Block

section Split
variable {d : Type} [Fintype d] [DecidableEq d]

def splitSigma (n r K : ℕ) (h : K = n + r) : Fin K ≃ Fin n ⊕ Fin r :=
  (finCongr h).trans finSumFinEquiv.symm

def splitEquiv (n r K : ℕ) (h : K = n + r) : (Fin K → d) ≃ (Fin n → d) × (Fin r → d) :=
  (Equiv.arrowCongr (splitSigma n r K h) (Equiv.refl d)).trans
    (Equiv.sumArrowEquivProdArrow (Fin n) (Fin r) d)

theorem splitEquiv_fst (n r K : ℕ) (h : K = n + r) (x : Fin K → d) (j : Fin n) :
    (splitEquiv n r K h x).1 j = x ((splitSigma n r K h).symm (Sum.inl j)) := by
  simp [splitEquiv, Equiv.arrowCongr]

theorem splitEquiv_snd (n r K : ℕ) (h : K = n + r) (x : Fin K → d) (j : Fin r) :
    (splitEquiv n r K h x).2 j = x ((splitSigma n r K h).symm (Sum.inr j)) := by
  simp [splitEquiv, Equiv.arrowCongr]

/-- `A ⊗ I` with `A` on the first `n` of `K = n + r` copies. -/
def emb (n r K : ℕ) (h : K = n + r) (A : Matrix (Fin n → d) (Fin n → d) ℂ) :
    Matrix (Fin K → d) (Fin K → d) ℂ :=
  (kroneckerMap (· * ·) A (1 : Matrix (Fin r → d) (Fin r → d) ℂ)).submatrix
    (splitEquiv n r K h) (splitEquiv n r K h)

theorem tensorPow_split (ρ : Matrix d d ℂ) (n r K : ℕ) (h : K = n + r) :
    tensorPow ρ K = (kroneckerMap (· * ·) (tensorPow ρ n) (tensorPow ρ r)).submatrix
      (splitEquiv n r K h) (splitEquiv n r K h) := by
  ext x y
  simp only [submatrix_apply, kroneckerMap_apply]
  show ∏ j, ρ (x j) (y j) = (∏ j, ρ ((splitEquiv n r K h x).1 j) ((splitEquiv n r K h y).1 j)) *
    ∏ j, ρ ((splitEquiv n r K h x).2 j) ((splitEquiv n r K h y).2 j)
  simp only [splitEquiv_fst, splitEquiv_snd]
  rw [Fintype.prod_equiv (splitSigma n r K h) (fun j => ρ (x j) (y j))
    (fun s => ρ (x ((splitSigma n r K h).symm s)) (y ((splitSigma n r K h).symm s)))
    (fun j => by simp)]
  exact Fintype.prod_sum_type _

theorem emb_posSemidef (n r K : ℕ) (h : K = n + r) (A : Matrix (Fin n → d) (Fin n → d) ℂ)
    (hA : A.PosSemidef) : (emb n r K h A).PosSemidef := by
  obtain ⟨B, hB⟩ := CStarAlgebra.nonneg_iff_eq_star_mul_self.mp hA.nonneg
  have hB' : A = Bᴴ * B := hB
  have hk : kroneckerMap (· * ·) A (1 : Matrix (Fin r → d) (Fin r → d) ℂ) =
      (kroneckerMap (· * ·) B (1 : Matrix (Fin r → d) (Fin r → d) ℂ))ᴴ *
        kroneckerMap (· * ·) B (1 : Matrix (Fin r → d) (Fin r → d) ℂ) := by
    rw [conjTranspose_kronecker, ← mul_kronecker_mul, conjTranspose_one, Matrix.one_mul, ← hB']
  unfold emb
  rw [hk]
  exact (posSemidef_conjTranspose_mul_self _).submatrix _

theorem emb_one (n r K : ℕ) (h : K = n + r) :
    emb n r K h (1 : Matrix (Fin n → d) (Fin n → d) ℂ) = 1 := by
  unfold emb
  rw [one_kronecker_one, submatrix_one_equiv]

theorem emb_add (n r K : ℕ) (h : K = n + r) (A B : Matrix (Fin n → d) (Fin n → d) ℂ) :
    emb n r K h (A + B) = emb n r K h A + emb n r K h B := by
  ext x y
  simp [emb, kroneckerMap_apply, submatrix_apply, add_mul]

theorem emb_smul (n r K : ℕ) (h : K = n + r) (c : ℂ) (A : Matrix (Fin n → d) (Fin n → d) ℂ) :
    emb n r K h (c • A) = c • emb n r K h A := by
  ext x y
  simp [emb, kroneckerMap_apply, submatrix_apply, mul_assoc]

theorem emb_sum {O : Type} [Fintype O] (n r K : ℕ) (h : K = n + r)
    (A : O → Matrix (Fin n → d) (Fin n → d) ℂ) :
    emb n r K h (∑ o, A o) = ∑ o, emb n r K h (A o) := by
  ext x y
  simp [emb, kroneckerMap_apply, submatrix_apply, Matrix.sum_apply, Finset.sum_mul]

theorem trace_emb_mul (ρ : Matrix d d ℂ) (n r K : ℕ) (h : K = n + r)
    (A : Matrix (Fin n → d) (Fin n → d) ℂ) :
    (emb n r K h A * tensorPow ρ K).trace = (A * tensorPow ρ n).trace * ρ.trace ^ r := by
  rw [tensorPow_split ρ n r K h]
  unfold emb
  rw [submatrix_mul_equiv, ← mul_kronecker_mul, Matrix.one_mul]
  rw [show ((kroneckerMap (· * ·) (A * tensorPow ρ n) (tensorPow ρ r)).submatrix
      (splitEquiv n r K h) (splitEquiv n r K h)).trace =
      (kroneckerMap (· * ·) (A * tensorPow ρ n) (tensorPow ρ r)).trace from by
    simp only [Matrix.trace, diag_apply, submatrix_apply]
    exact Equiv.sum_comp (splitEquiv n r K h) (fun i => (kroneckerMap (· * ·) (A * tensorPow ρ n) (tensorPow ρ r)) i i)]
  rw [trace_kronecker]
  congr 1
  simp only [Matrix.trace, diag_apply]
  exact (Fintype.prod_sum (fun (i : Fin r) (a : d) => ρ a a)).symm.trans (by simp [Matrix.trace])

end Split

end CA

namespace CA2

open P31 CA

variable {L d : Type} [Fintype L] [Fintype d] [DecidableEq d]

theorem pgmLaw_nonneg (q : L → ℝ) (hq : ∀ x, 0 ≤ q x) (ρ : L → Matrix d d ℂ)
    (hρ : ∀ x, WildeQIT.IsDensityOperator (ρ x)) (n : ℕ) (x y : L) : 0 ≤ pgmLaw q ρ n x y := by
  classical
  have hR : ∀ x, (tensorPow (ρ x) n).PosSemidef := fun x =>
    P31.tprod_posSemidef _ (fun _ => (hρ x).1)
  have hpR : ∀ x, ((q x : ℂ) • tensorPow (ρ x) n).PosSemidef := fun x =>
    (hR x).smul (Complex.zero_le_real.mpr (hq x))
  have hB : (ensembleState q ρ n).PosSemidef := by
    unfold ensembleState
    exact posSemidef_finset_sum' _ _ (fun x _ => hpR x)
  have hM : (pgmEffect q ρ n y).PosSemidef := divS_posSemidef _ _ hB (hpR y)
  unfold pgmLaw obs
  exact (Complex.nonneg_iff.mp (trace_mul_posSemidef_nonneg _ _ hM (hR x))).1

theorem prior_facts (ρ : L → Matrix d d ℂ) (hρ : ∀ x, WildeQIT.IsDensityOperator (ρ x)) (p : L → ℝ)
    (hp0 : ∀ x, 0 ≤ p x) (hp1 : ∑ x, p x = 1) {m : ℕ} (O : Fin m → Matrix d d ℂ) (ε : ℝ) (k T : ℕ)
    (r : ℕ) :
    (∀ x, p x ≤ wt p ρ O ε k T r x) ∧ (∀ x, 0 ≤ prior p ρ O ε k T r x) ∧
      ∑ x, prior p ρ O ε k T r x = 1 ∧ (∀ x, 0 < p x → 0 < prior p ρ O ε k T r x) := by
  have hwt : ∀ r, ∀ x, p x ≤ wt p ρ O ε k T r x := by
    intro r
    induction r with
    | zero => intro x; exact le_rfl
    | succ r ih =>
      intro x
      have hsum : 1 ≤ ∑ z, wt p ρ O ε k T r z := by
        rw [← hp1]; exact Finset.sum_le_sum (fun z _ => ih z)
      have hq0 : ∀ y, 0 ≤ wt p ρ O ε k T r y / ∑ z, wt p ρ O ε k T r z := fun y =>
        div_nonneg ((hp0 y).trans (ih y)) (by linarith)
      have he : 0 ≤ maxErr (fun y => wt p ρ O ε k T r y / ∑ z, wt p ρ O ε k T r z) ρ O k T ε x := by
        unfold maxErr
        apply Real.iSup_nonneg
        intro i
        unfold errProb
        apply Finset.sum_nonneg
        intro y _
        unfold alg1Law
        apply mul_nonneg (inv_nonneg.mpr (Nat.cast_nonneg T))
        exact Finset.sum_nonneg (fun t _ => pgmLaw_nonneg _ hq0 ρ hρ _ x y)
      show p x ≤ wt p ρ O ε k T r x *
        (1 + 2 * maxErr (fun y => wt p ρ O ε k T r y / ∑ z, wt p ρ O ε k T r z) ρ O k T ε x)
      have hw0 : 0 ≤ wt p ρ O ε k T r x := (hp0 x).trans (ih x)
      nlinarith [ih x]
  have hw := hwt r
  have hsum : 1 ≤ ∑ z, wt p ρ O ε k T r z := by
    rw [← hp1]; exact Finset.sum_le_sum (fun z _ => hw z)
  refine ⟨hw, fun x => ?_, ?_, fun x hx => ?_⟩
  · exact div_nonneg ((hp0 x).trans (hw x)) (by linarith)
  · unfold prior
    rw [← Finset.sum_div]
    exact div_self (by linarith)
  · exact div_pos (lt_of_lt_of_le hx (hw x)) (by linarith)

/-- The completed PGM on `n` copies. -/
noncomputable def Mt (q : L → ℝ) (ρ : L → Matrix d d ℂ) (n : ℕ) (y : L) :
    Matrix (Fin n → d) (Fin n → d) ℂ :=
  pgmEffect q ρ n y + ((Fintype.card L : ℂ)⁻¹) • (1 - suppProj (ensembleState q ρ n))

theorem one_sub_suppProj_psd {ι : Type} [Fintype ι] [DecidableEq ι] (B : Matrix ι ι ℂ)
    (hB : B.PosSemidef) : (1 - suppProj B).PosSemidef := by
  set hH := hB.isHermitian
  have hd : (diagonal (fun k => (1 : ℂ) - (((if hH.eigenvalues k = 0 then 0 else 1 : ℝ)) : ℂ))).PosSemidef :=
    PosSemidef.diagonal (fun k => by
      simp only [Pi.zero_apply]; split_ifs <;> simp)
  have e : 1 - suppProj B = (hH.eigenvectorUnitary : Matrix ι ι ℂ) *
      diagonal (fun k => (1 : ℂ) - (((if hH.eigenvalues k = 0 then 0 else 1 : ℝ)) : ℂ)) *
      star (hH.eigenvectorUnitary : Matrix ι ι ℂ) := by
    rw [suppProj_spec B hH]
    have : diagonal (fun k => (1 : ℂ) - (((if hH.eigenvalues k = 0 then 0 else 1 : ℝ)) : ℂ)) =
        1 - diagonal (fun k => (((if hH.eigenvalues k = 0 then 0 else 1 : ℝ)) : ℂ)) := by
      ext i j; by_cases h : i = j
      · subst h; simp
      · simp [h, Matrix.one_apply_ne h]
    rw [this, Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_one, U_mul_star B hH]
  rw [e]
  have := hd.mul_mul_conjTranspose_same (hH.eigenvectorUnitary : Matrix ι ι ℂ)
  simpa [Matrix.star_eq_conjTranspose] using this

theorem Mt_facts [Nonempty L] (q : L → ℝ) (hq : ∀ x, 0 ≤ q x) (hq1 : ∑ x, q x = 1)
    (ρ : L → Matrix d d ℂ) (hρ : ∀ x, WildeQIT.IsDensityOperator (ρ x)) (n : ℕ) :
    (∀ y, (Mt q ρ n y).PosSemidef) ∧ ∑ y, Mt q ρ n y = 1 ∧
      ∀ x, 0 < q x → ∀ y, (Mt q ρ n y * tensorPow (ρ x) n).trace = ((pgmLaw q ρ n x y : ℝ) : ℂ) := by
  classical
  have hR : ∀ x, (tensorPow (ρ x) n).PosSemidef := fun x =>
    P31.tprod_posSemidef _ (fun _ => (hρ x).1)
  have hRtr : ∀ x, (tensorPow (ρ x) n).trace = 1 := fun x => by
    rw [P31.tensorPow_eq_tprod, P31.trace_tprod]; simp [(hρ x).2]
  have hpR : ∀ x, ((q x : ℂ) • tensorPow (ρ x) n).PosSemidef := fun x =>
    (hR x).smul (Complex.zero_le_real.mpr (hq x))
  set B := ensembleState q ρ n with hBdef
  have hB : B.PosSemidef := by
    rw [hBdef]; unfold ensembleState
    exact posSemidef_finset_sum' _ _ (fun x _ => hpR x)
  obtain ⟨hM, hsumM, _⟩ := part_two ρ q n hρ hq hq1
  have hcard : (Fintype.card L : ℂ) ≠ 0 := by
    have : 0 < Fintype.card L := Fintype.card_pos
    exact_mod_cast this.ne'
  have hc0 : (0 : ℂ) ≤ (Fintype.card L : ℂ)⁻¹ := by
    rw [show ((Fintype.card L : ℂ))⁻¹ = (((Fintype.card L : ℝ)⁻¹ : ℝ) : ℂ) by push_cast; rfl]
    exact Complex.zero_le_real.mpr (inv_nonneg.mpr (Nat.cast_nonneg _))
  refine ⟨fun y => (hM y).add ((one_sub_suppProj_psd B hB).smul hc0), ?_, fun x hx y => ?_⟩
  · unfold Mt
    rw [Finset.sum_add_distrib, hsumM, Finset.sum_const, Finset.card_univ, ← smul_assoc,
      nsmul_eq_mul, mul_inv_cancel₀ hcard, one_smul, add_sub_cancel]
  · unfold Mt
    rw [Matrix.add_mul, Matrix.trace_add, Matrix.smul_mul, Matrix.trace_smul, Matrix.sub_mul,
      Matrix.one_mul, Matrix.trace_sub]
    have hle : (B - ((q x : ℝ) : ℂ) • tensorPow (ρ x) n).PosSemidef := by
      have e : B - ((q x : ℝ) : ℂ) • tensorPow (ρ x) n =
          ∑ y ∈ Finset.univ.erase x, (q y : ℂ) • tensorPow (ρ y) n := by
        rw [hBdef]; unfold ensembleState
        rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ x), add_sub_cancel_left]
      rw [e]
      exact posSemidef_finset_sum' _ _ (fun y _ => hpR y)
    rw [trace_suppProj_mul B _ hB (hR x) (q x) hx hle, sub_self, smul_zero, add_zero]
    have h0 := trace_mul_posSemidef_nonneg _ _ (hM y) (hR x)
    have h0' := Complex.nonneg_iff.mp h0
    apply Complex.ext
    · simp [pgmLaw, obs]
    · simp [← h0'.2]

theorem kt_le (k T : ℕ) (t : ↥(Finset.Ico T (2 * T))) :
    k * (2 * T - 1) = k * (t : ℕ) + (k * (2 * T - 1) - k * (t : ℕ)) := by
  have ht := Finset.mem_Ico.mp t.2
  have : (t : ℕ) ≤ 2 * T - 1 := by omega
  have : k * (t : ℕ) ≤ k * (2 * T - 1) := Nat.mul_le_mul_left k this
  omega

/-- One round of Algorithm 1 on `k(2T − 1)` copies. -/
noncomputable def Er (q : L → ℝ) (ρ : L → Matrix d d ℂ) (k T : ℕ)
    (o : ↥(Finset.Ico T (2 * T)) × L) : Matrix (Fin (k * (2 * T - 1)) → d) (Fin (k * (2 * T - 1)) → d) ℂ :=
  ((T : ℂ)⁻¹) • emb (k * (o.1 : ℕ)) (k * (2 * T - 1) - k * (o.1 : ℕ)) (k * (2 * T - 1)) (kt_le k T o.1)
    (Mt q ρ (k * (o.1 : ℕ)) o.2)

theorem Er_facts [Nonempty L] (q : L → ℝ) (hq : ∀ x, 0 ≤ q x) (hq1 : ∑ x, q x = 1)
    (ρ : L → Matrix d d ℂ) (hρ : ∀ x, WildeQIT.IsDensityOperator (ρ x)) (k T : ℕ) (hT : 1 ≤ T) :
    (∀ o, (Er q ρ k T o).PosSemidef) ∧ ∑ o, Er q ρ k T o = 1 ∧
      ∀ x, 0 < q x → ∀ o, (Er q ρ k T o * tensorPow (ρ x) (k * (2 * T - 1))).trace =
        ((((T : ℝ)⁻¹ * pgmLaw q ρ (k * (o.1 : ℕ)) x o.2 : ℝ)) : ℂ) := by
  have hT0 : (0 : ℂ) ≤ (T : ℂ)⁻¹ := by
    rw [show ((T : ℂ))⁻¹ = (((T : ℝ)⁻¹ : ℝ) : ℂ) by push_cast; rfl]
    exact Complex.zero_le_real.mpr (inv_nonneg.mpr (Nat.cast_nonneg _))
  refine ⟨fun o => ?_, ?_, fun x hx o => ?_⟩
  · exact (emb_posSemidef _ _ _ _ _ ((Mt_facts q hq hq1 ρ hρ _).1 o.2)).smul hT0
  · rw [Fintype.sum_prod_type]
    have hin : ∀ t : ↥(Finset.Ico T (2 * T)), ∑ y, Er q ρ k T (t, y) = ((T : ℂ)⁻¹) • 1 := by
      intro t
      unfold Er
      simp only
      rw [← Finset.smul_sum]
      rw [← emb_sum (k * (t : ℕ)) (k * (2 * T - 1) - k * (t : ℕ)) (k * (2 * T - 1)) (kt_le k T t)
        (fun y => Mt q ρ (k * (t : ℕ)) y)]
      rw [(Mt_facts q hq hq1 ρ hρ _).2.1, emb_one]
    rw [Finset.sum_congr rfl (fun t _ => hin t), Finset.sum_const, Finset.card_univ]
    have hcard : Fintype.card ↥(Finset.Ico T (2 * T)) = T := by
      rw [Fintype.card_coe, Nat.card_Ico]; omega
    rw [hcard, ← smul_assoc, nsmul_eq_mul]
    have hTne : (T : ℂ) ≠ 0 := by exact_mod_cast (show T ≠ 0 by omega)
    rw [mul_inv_cancel₀ hTne, one_smul]
  · unfold Er
    rw [Matrix.smul_mul, Matrix.trace_smul, trace_emb_mul, (Mt_facts q hq hq1 ρ hρ _).2.2 x hx o.2,
      (hρ x).2, one_pow, mul_one, smul_eq_mul]
    push_cast
    ring


theorem pgmLaw_sum_le_one (q : L → ℝ) (hq : ∀ x, 0 ≤ q x) (hq1 : ∑ x, q x = 1)
    (ρ : L → Matrix d d ℂ) (hρ : ∀ x, WildeQIT.IsDensityOperator (ρ x)) (n : ℕ) (x : L) :
    ∑ y, pgmLaw q ρ n x y ≤ 1 := by
  classical
  obtain ⟨_, hsumM, _⟩ := part_two ρ q n hρ hq hq1
  have hR : (tensorPow (ρ x) n).PosSemidef := P31.tprod_posSemidef _ (fun _ => (hρ x).1)
  have hRtr : (tensorPow (ρ x) n).trace = 1 := by
    rw [P31.tensorPow_eq_tprod, P31.trace_tprod]; simp [(hρ x).2]
  have hpR : ∀ x, ((q x : ℂ) • tensorPow (ρ x) n).PosSemidef := fun x =>
    (P31.tprod_posSemidef _ (fun _ => (hρ x).1)).smul (Complex.zero_le_real.mpr (hq x))
  have hB : (ensembleState q ρ n).PosSemidef := by
    unfold ensembleState
    exact posSemidef_finset_sum' _ _ (fun x _ => hpR x)
  unfold pgmLaw obs
  rw [← Complex.re_sum, ← Matrix.trace_sum, ← Finset.sum_mul, hsumM]
  have h := Complex.nonneg_iff.mp (trace_mul_posSemidef_nonneg _ _ (one_sub_suppProj_psd _ hB) hR)
  rw [Matrix.sub_mul, Matrix.one_mul, Matrix.trace_sub, hRtr] at h
  simp only [Complex.sub_re, Complex.one_re] at h
  linarith [h.1]

theorem alg1Law_nonneg (q : L → ℝ) (hq : ∀ x, 0 ≤ q x) (ρ : L → Matrix d d ℂ)
    (hρ : ∀ x, WildeQIT.IsDensityOperator (ρ x)) (k T : ℕ) (x y : L) : 0 ≤ alg1Law q ρ k T x y := by
  unfold alg1Law
  exact mul_nonneg (inv_nonneg.mpr (Nat.cast_nonneg T))
    (Finset.sum_nonneg (fun t _ => pgmLaw_nonneg q hq ρ hρ _ x y))

theorem alg1Law_sum_le_one (q : L → ℝ) (hq : ∀ x, 0 ≤ q x) (hq1 : ∑ x, q x = 1)
    (ρ : L → Matrix d d ℂ) (hρ : ∀ x, WildeQIT.IsDensityOperator (ρ x)) (k T : ℕ) (hT : 1 ≤ T)
    (x : L) : ∑ y, alg1Law q ρ k T x y ≤ 1 := by
  unfold alg1Law
  rw [← Finset.mul_sum, Finset.sum_comm]
  have hT0 : (0 : ℝ) < T := by exact_mod_cast hT
  have : ∑ t ∈ Finset.Ico T (2 * T), ∑ y, pgmLaw q ρ (k * t) x y ≤ ∑ t ∈ Finset.Ico T (2 * T), (1 : ℝ) :=
    Finset.sum_le_sum (fun t _ => pgmLaw_sum_le_one q hq hq1 ρ hρ _ x)
  rw [Finset.sum_const, Nat.card_Ico, nsmul_eq_mul, mul_one,
    show 2 * T - T = T by omega] at this
  calc (T : ℝ)⁻¹ * ∑ t ∈ Finset.Ico T (2 * T), ∑ y, pgmLaw q ρ (k * t) x y ≤ (T : ℝ)⁻¹ * T :=
        mul_le_mul_of_nonneg_left this (inv_nonneg.mpr hT0.le)
    _ = 1 := inv_mul_cancel₀ hT0.ne'

theorem errProb_le_one (q : L → ℝ) (hq : ∀ x, 0 ≤ q x) (hq1 : ∑ x, q x = 1)
    (ρ : L → Matrix d d ℂ) (hρ : ∀ x, WildeQIT.IsDensityOperator (ρ x)) (k T : ℕ) (hT : 1 ≤ T)
    (A : Matrix d d ℂ) (ε : ℝ) (x : L) : errProb q ρ k T A ε x ≤ 1 := by
  classical
  unfold errProb
  refine le_trans ?_ (alg1Law_sum_le_one q hq hq1 ρ hρ k T hT x)
  exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
    (fun y _ _ => alg1Law_nonneg q hq ρ hρ k T x y)

end CA2

namespace P47

theorem aeval_diag {ι : Type} [Fintype ι] [DecidableEq ι] (d : ι → ℂ) (q : Polynomial ℝ) :
    Polynomial.aeval (diagonal d) q = diagonal (fun i => Polynomial.aeval (d i) q) := by
  have h1 : Polynomial.aeval (diagonal d) q = diagonalAlgHom ℝ (Polynomial.aeval d q) := by
    rw [← Polynomial.aeval_algHom_apply]; rfl
  rw [h1]
  show diagonal (Polynomial.aeval d q) = _
  congr 1
  funext i
  have := Polynomial.aeval_algHom_apply (Pi.evalAlgHom ℝ (fun _ : ι => ℂ) i) d q
  simpa using this.symm

theorem spectrum_diag_subset {ι : Type} [Fintype ι] [DecidableEq ι] (d : ι → ℝ) :
    spectrum ℝ (diagonal (fun i => (d i : ℂ))) ⊆ Set.range d := by
  intro r hr
  rw [spectrum.mem_iff] at hr
  by_contra hcon
  apply hr
  have e : algebraMap ℝ (Matrix ι ι ℂ) r - diagonal (fun i => (d i : ℂ)) =
      diagonal (fun i => ((r - d i : ℝ) : ℂ)) := by
    ext i j
    by_cases h : i = j
    · subst h; simp [Algebra.algebraMap_eq_smul_one]
    · simp [Algebra.algebraMap_eq_smul_one, h, Matrix.one_apply_ne h]
  rw [e, isUnit_diagonal, Pi.isUnit_iff]
  intro i
  apply Ne.isUnit
  intro h
  apply hcon
  refine ⟨i, ?_⟩
  have := congrArg Complex.re h
  simp at this
  linarith

theorem cfc_diag {ι : Type} [Fintype ι] [DecidableEq ι] (d : ι → ℝ) (f : ℝ → ℝ) :
    cfc f (diagonal (fun i => (d i : ℂ))) = diagonal (fun i => (f (d i) : ℂ)) := by
  classical
  set s : Finset ℝ := Finset.univ.image d
  set q : Polynomial ℝ := Lagrange.interpolate s id f
  have hq : ∀ i, q.eval (d i) = f (d i) := by
    intro i
    exact Lagrange.eval_interpolate_at_node (s := s) (v := id) f (Set.injOn_id _)
      (Finset.mem_image_of_mem d (Finset.mem_univ i))
  have hcongr : Set.EqOn f (fun x => q.eval x) (spectrum ℝ (diagonal (fun i => (d i : ℂ)))) := by
    intro r hr
    obtain ⟨i, rfl⟩ := spectrum_diag_subset d hr
    exact (hq i).symm
  have hsa : IsSelfAdjoint (diagonal (fun i => (d i : ℂ))) := by
    rw [IsSelfAdjoint, star_eq_conjTranspose, diagonal_conjTranspose]
    congr 1; funext i; simp
  rw [cfc_congr hcongr, cfc_polynomial q _ hsa, aeval_diag]
  congr 1
  funext i
  rw [← hq i]
  rw [show (d i : ℂ) = algebraMap ℝ ℂ (d i) from rfl, Polynomial.aeval_algebraMap_apply]
  simp

section Diag
variable {V : Type} [Fintype V] [DecidableEq V]

theorem relEnt_diag (pv mv : V → ℝ) (hsupp : QAlgorithms.Papers.Independent.Dependency50.P21.IsSupported
      (diagonal (fun v => (pv v : ℂ))) (diagonal (fun v => (mv v : ℂ)))) :
    relativeEntropy (diagonal (fun v => (pv v : ℂ))) (diagonal (fun v => (mv v : ℂ))) =
      ((∑ v, (pv v * Real.log (pv v) - pv v * Real.log (mv v)) : ℝ) : EReal) := by
  unfold relativeEntropy
  rw [if_pos hsupp, cfc_diag, cfc_diag, diagonal_mul_diagonal, diagonal_sub, trace_diagonal]
  congr 1
  rw [Complex.re_sum]
  refine Finset.sum_congr rfl (fun v _ => ?_)
  simp

theorem supp_diag (pv mv : V → ℝ) (hsupp : QAlgorithms.Papers.Independent.Dependency50.P21.IsSupported
      (diagonal (fun v => (pv v : ℂ))) (diagonal (fun v => (mv v : ℂ)))) :
    ∀ v, mv v = 0 → pv v = 0 := by
  intro v hv
  have hk : (Pi.single v (1 : ℂ)) ∈ LinearMap.ker (diagonal (fun v => (mv v : ℂ))).mulVecLin := by
    rw [LinearMap.mem_ker, Matrix.mulVecLin_apply]
    funext w
    rw [mulVec_diagonal]
    by_cases h : w = v
    · subst h; simp [hv]
    · simp [h]
  have := hsupp hk
  rw [LinearMap.mem_ker, Matrix.mulVecLin_apply] at this
  have h2 := congrFun this v
  rw [mulVec_diagonal] at h2
  simp at h2
  exact h2

/-- Pinsker's inequality for an event, from the finite Pinsker inequality on the support. -/
theorem pinsker_event (pv mv : V → ℝ) (hp0 : ∀ v, 0 ≤ pv v) (hm0 : ∀ v, 0 ≤ mv v)
    (hp1 : ∑ v, pv v = 1) (hm1 : ∑ v, mv v = 1) (hsupp : ∀ v, mv v = 0 → pv v = 0)
    (T : Finset V) :
    ∑ v ∈ T, pv v - ∑ v ∈ T, mv v ≤
      Real.sqrt ((1 / 2) * ∑ v, (pv v * Real.log (pv v) - pv v * Real.log (mv v))) := by
  classical
  set S := Finset.univ.filter (fun v => mv v ≠ 0) with hS
  set n := S.card
  let e : Fin n ≃ S := S.equivFin.symm
  set p' : Fin n → ℝ := fun j => pv (e j)
  set q' : Fin n → ℝ := fun j => mv (e j)
  have hsumS : ∀ g : V → ℝ, (∀ v, mv v = 0 → g v = 0) → ∑ j, g (e j) = ∑ v, g v := by
    intro g hg
    rw [show ∑ j, g (e j) = ∑ v : S, g v from Fintype.sum_equiv e _ _ (fun _ => rfl)]
    rw [Finset.sum_coe_sort S g]
    rw [Finset.sum_filter]
    refine Finset.sum_congr rfl (fun v _ => ?_)
    split_ifs with h
    · rfl
    · push_neg at h; exact (hg v h).symm
  have hq'pos : ∀ j, 0 < q' j := by
    intro j
    have hj : mv (e j) ≠ 0 := (Finset.mem_filter.mp (e j).2).2
    exact lt_of_le_of_ne (hm0 _) (Ne.symm hj)
  have hp'simp : p' ∈ stdSimplex ℝ (Fin n) := by
    refine ⟨fun j => hp0 _, ?_⟩
    rw [hsumS pv hsupp, hp1]
  have hq'simp : q' ∈ stdSimplex ℝ (Fin n) := by
    refine ⟨fun j => hm0 _, ?_⟩
    rw [hsumS mv (fun v h => h), hm1]
  have hpin := RobustOpt2009.RobustMDP.RobustDP.finite_pinsker p' q' hp'simp hq'simp hq'pos
  have hL1 : ∑ j, |p' j - q' j| = ∑ v, |pv v - mv v| :=
    hsumS (fun v => |pv v - mv v|) (fun v h => by simp [h, hsupp v h])
  have hKL : ∑ j, p' j * Real.log (p' j / q' j) =
      ∑ v, (pv v * Real.log (pv v) - pv v * Real.log (mv v)) := by
    have : ∀ j, p' j * Real.log (p' j / q' j) =
        pv (e j) * Real.log (pv (e j)) - pv (e j) * Real.log (mv (e j)) := by
      intro j
      by_cases hp : pv (e j) = 0
      · simp [p', hp]
      · simp only [p', q']
        rw [Real.log_div hp (hq'pos j).ne', mul_sub]
    simp_rw [this]
    exact hsumS (fun v => pv v * Real.log (pv v) - pv v * Real.log (mv v))
      (fun v h => by simp [h, hsupp v h])
  rw [hL1, hKL] at hpin
  -- event bound by half the L1 distance
  have hev : ∑ v ∈ T, pv v - ∑ v ∈ T, mv v ≤ (1 / 2) * ∑ v, |pv v - mv v| := by
    have h1 : ∑ v ∈ T, pv v - ∑ v ∈ T, mv v ≤ ∑ v, max (pv v - mv v) 0 := by
      rw [← Finset.sum_sub_distrib]
      calc ∑ v ∈ T, (pv v - mv v) ≤ ∑ v ∈ T, max (pv v - mv v) 0 :=
            Finset.sum_le_sum (fun v _ => le_max_left _ _)
        _ ≤ ∑ v, max (pv v - mv v) 0 :=
            Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _)
              (fun v _ _ => le_max_right _ _)
    have h2 : ∑ v, max (pv v - mv v) 0 = (1 / 2) * ∑ v, |pv v - mv v| := by
      have hzero : ∑ v, (pv v - mv v) = 0 := by rw [Finset.sum_sub_distrib, hp1, hm1, sub_self]
      have : ∀ v, max (pv v - mv v) 0 = (1 / 2) * (|pv v - mv v| + (pv v - mv v)) := by
        intro v
        rcases le_or_gt 0 (pv v - mv v) with h | h
        · rw [max_eq_left h, abs_of_nonneg h]; ring
        · rw [max_eq_right h.le, abs_of_neg h]; ring
      simp_rw [this]
      rw [← Finset.mul_sum, Finset.sum_add_distrib, hzero, add_zero]
    linarith
  have hnn : 0 ≤ (1 / 2) * ∑ v, |pv v - mv v| :=
    mul_nonneg (by norm_num) (Finset.sum_nonneg (fun v _ => abs_nonneg _))
  refine hev.trans ?_
  apply Real.le_sqrt_of_sq_le
  nlinarith [hpin]

end Diag



section Bern
variable {k : ℕ}

/-- The Bernoulli weights on `Fin 2` (`1` = success). -/
def bw (θ : ℝ) (j : Fin 2) : ℝ := if j = 1 then θ else 1 - θ

def pw (θ : ℝ) (v : Fin k → Fin 2) : ℝ := ∏ i, bw θ (v i)

noncomputable def mean (v : Fin k → Fin 2) : ℝ := (k : ℝ)⁻¹ * ∑ i, (if v i = 1 then (1 : ℝ) else 0)

theorem bern_eq (θ : ℝ) : bern θ = diagonal (fun j => ((bw θ j : ℝ) : ℂ)) := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [bern, bw]

theorem tensorPow_diagonal {D : Type} [Fintype D] [DecidableEq D] (g : D → ℝ) (n : ℕ) :
    tensorPow (diagonal (fun j => ((g j : ℝ) : ℂ))) n =
      diagonal (fun v : Fin n → D => ((∏ i, g (v i) : ℝ) : ℂ)) := by
  ext x y
  simp only [tensorPow, diagonal_apply]
  by_cases h : x = y
  · subst h; simp
  · rw [if_neg h]
    obtain ⟨i, hi⟩ : ∃ i, x i ≠ y i := by
      by_contra hcon; push_neg at hcon; exact h (funext hcon)
    exact Finset.prod_eq_zero (Finset.mem_univ i) (by simp [hi])

theorem pw_nonneg (θ : ℝ) (h0 : 0 ≤ θ) (h1 : θ ≤ 1) (v : Fin k → Fin 2) : 0 ≤ pw θ v :=
  Finset.prod_nonneg (fun i _ => by unfold bw; split_ifs <;> linarith)

theorem sum_pw (θ : ℝ) : ∑ v : Fin k → Fin 2, pw θ v = 1 := by
  unfold pw
  rw [← Fintype.prod_sum (fun (i : Fin k) (j : Fin 2) => bw θ j)]
  simp [bw, Fin.sum_univ_two]

/-- Transfer to the `Bool`-indexed tail bounds. -/
def σB : (Fin k → Fin 2) ≃ (Fin k → Bool) := Equiv.arrowCongr (Equiv.refl _) finTwoEquiv

theorem fte0 : finTwoEquiv (0 : Fin 2) = false := rfl
theorem fte1 : finTwoEquiv (1 : Fin 2) = true := rfl

theorem bw_eq (θ : ℝ) (j : Fin 2) : bw θ j = if finTwoEquiv j then θ else 1 - θ := by
  fin_cases j <;> simp [bw, fte0, fte1]

theorem ind_eq (j : Fin 2) : (if j = 1 then (1 : ℝ) else 0) = if finTwoEquiv j then (1 : ℝ) else 0 := by
  fin_cases j <;> simp [fte0, fte1]

end Bern

theorem trace_mul_psd_nonneg {ι : Type} [Fintype ι] [DecidableEq ι] (M P : Matrix ι ι ℂ)
    (hM : M.PosSemidef) (hP : P.PosSemidef) : 0 ≤ (M * P).trace := by
  obtain ⟨B, hB⟩ := CStarAlgebra.nonneg_iff_eq_star_mul_self.mp hP.nonneg
  have hB' : P = Bᴴ * B := hB
  rw [hB', ← Matrix.mul_assoc, Matrix.trace_mul_comm, ← Matrix.mul_assoc]
  exact (hM.mul_mul_conjTranspose_same B).trace_nonneg

theorem obs_mem {d : Type} [Fintype d] [DecidableEq d] (A ρ : Matrix d d ℂ) (hA : QAlgorithms.IsEffect A)
    (hρ : WildeQIT.IsDensityOperator ρ) : 0 ≤ obs A ρ ∧ obs A ρ ≤ 1 := by
  unfold obs
  have h1 := Complex.nonneg_iff.mp (trace_mul_psd_nonneg A ρ hA.1 hρ.1)
  have h2 := Complex.nonneg_iff.mp (trace_mul_psd_nonneg (1 - A) ρ hA.2 hρ.1)
  rw [Matrix.sub_mul, Matrix.one_mul, Matrix.trace_sub, hρ.2] at h2
  simp only [Complex.sub_re, Complex.one_re] at h2
  exact ⟨h1.1, by linarith [h2.1]⟩


theorem cfc_conj_unitary {ι : Type} [Fintype ι] [DecidableEq ι] (u : unitary (Matrix ι ι ℂ))
    (D : Matrix ι ι ℂ) (hD : D.IsHermitian) (f : ℝ → ℝ) :
    cfc f ((u : Matrix ι ι ℂ) * D * star (u : Matrix ι ι ℂ)) =
      (u : Matrix ι ι ℂ) * cfc f D * star (u : Matrix ι ι ℂ) := by
  have hφ : ⇑(Unitary.conjStarAlgAut ℂ (Matrix ι ι ℂ) u) =
      fun x => (u : Matrix ι ι ℂ) * x * star (u : Matrix ι ι ℂ) :=
    funext (fun x => Unitary.conjStarAlgAut_apply u x)
  have hsa : IsSelfAdjoint D := hD
  have hsa' : IsSelfAdjoint ((u : Matrix ι ι ℂ) * D * star (u : Matrix ι ι ℂ)) := by
    rw [IsSelfAdjoint, star_mul, star_mul, star_star, hsa.star_eq, mul_assoc]
  have := StarAlgHomClass.map_cfc (Unitary.conjStarAlgAut ℂ (Matrix ι ι ℂ) u) f D
    (Matrix.finite_real_spectrum.continuousOn f) (by rw [hφ]; fun_prop) hsa (by rw [hφ]; exact hsa')
  rw [hφ] at this
  exact this.symm

theorem cfc_blockDiagonal {m o : Type} [Fintype m] [DecidableEq m] [Fintype o] [DecidableEq o]
    (M : o → Matrix m m ℂ) (hM : ∀ z, (M z).IsHermitian) (f : ℝ → ℝ) :
    cfc f (blockDiagonal M) = blockDiagonal (fun z => cfc f (M z)) := by
  classical
  set V : o → Matrix m m ℂ := fun z => ((hM z).eigenvectorUnitary : Matrix m m ℂ) with hV
  set ev : o → m → ℝ := fun z => (hM z).eigenvalues with hev
  have hVV : ∀ z, star (V z) * V z = 1 := fun z => Unitary.coe_star_mul_self _
  have hVV' : ∀ z, V z * star (V z) = 1 := fun z => Unitary.coe_mul_star_self _
  have hMz : ∀ z, M z = V z * diagonal (fun i => ((ev z i : ℝ) : ℂ)) * star (V z) := by
    intro z
    conv_lhs => rw [(hM z).spectral_theorem]
    rw [Unitary.conjStarAlgAut_apply]; rfl
  have hfz : ∀ z, cfc f (M z) = V z * diagonal (fun i => ((f (ev z i) : ℝ) : ℂ)) * star (V z) := by
    intro z
    rw [(hM z).cfc_eq]; unfold IsHermitian.cfc; rw [Unitary.conjStarAlgAut_apply]; rfl
  set W : Matrix (m × o) (m × o) ℂ := blockDiagonal V with hW
  have hWstar : star W = blockDiagonal (fun z => star (V z)) := by
    rw [hW, Matrix.star_eq_conjTranspose, blockDiagonal_conjTranspose]; rfl
  have hWu : W ∈ unitary (Matrix (m × o) (m × o) ℂ) := by
    rw [Unitary.mem_iff]
    constructor
    · rw [hWstar, hW, ← blockDiagonal_mul]
      simp_rw [hVV]; exact blockDiagonal_one
    · rw [hWstar, hW, ← blockDiagonal_mul]
      simp_rw [hVV']; exact blockDiagonal_one
  set Dg : Matrix (m × o) (m × o) ℂ := diagonal (fun ik : m × o => ((ev ik.2 ik.1 : ℝ) : ℂ)) with hDg
  have hblk : blockDiagonal M = W * Dg * star W := by
    have h1 : blockDiagonal M = blockDiagonal (fun z => V z * diagonal (fun i => ((ev z i : ℝ) : ℂ)) * star (V z)) := by
      congr 1; funext z; exact hMz z
    rw [h1, blockDiagonal_mul, blockDiagonal_mul, hWstar, hW, blockDiagonal_diagonal]
  have hDgh : Dg.IsHermitian := by
    rw [hDg]; exact isHermitian_diagonal_of_self_adjoint _ (by
      ext i; simp)
  rw [hblk]
  have := cfc_conj_unitary ⟨W, hWu⟩ Dg hDgh f
  have hc : ((⟨W, hWu⟩ : unitary (Matrix (m × o) (m × o) ℂ)) : Matrix (m × o) (m × o) ℂ) = W := rfl
  rw [hc] at this
  rw [this, hDg]
  have hcd := cfc_diag (fun ik : m × o => ev ik.2 ik.1) f
  rw [hcd]
  have h2 : blockDiagonal (fun z => cfc f (M z)) =
      blockDiagonal (fun z => V z * diagonal (fun i => ((f (ev z i) : ℝ) : ℂ)) * star (V z)) := by
    congr 1; funext z; exact hfz z
  rw [h2, blockDiagonal_mul, blockDiagonal_mul, hWstar, hW, blockDiagonal_diagonal]


end P47

namespace L48
open P31 CA CA2 P47

section Gen
variable {m : Type} [Fintype m] [DecidableEq m]

theorem supported_of_le (A B : Matrix m m ℂ) (hA : A.PosSemidef) (c : ℝ) (hc : 0 < c)
    (hle : (B - (c : ℂ) • A).PosSemidef) : IsSupported A B := by
  intro v hv
  rw [LinearMap.mem_ker, Matrix.mulVecLin_apply] at hv ⊢
  have h1 := (Matrix.posSemidef_iff_dotProduct_mulVec.mp hle).2 v
  rw [Matrix.sub_mulVec, dotProduct_sub, hv, dotProduct_zero, zero_sub, Matrix.smul_mulVec,
    dotProduct_smul, smul_eq_mul] at h1
  have h2 := (Matrix.posSemidef_iff_dotProduct_mulVec.mp hA).2 v
  have h3 : star v ⬝ᵥ (A *ᵥ v) = 0 := by
    set qv := star v ⬝ᵥ (A *ᵥ v) with hqv
    have hq := Complex.nonneg_iff.mp h2
    have h1' : (c : ℂ) * qv ≤ 0 := by
      exact neg_nonneg.mp h1
    have h4 := (Complex.le_def.mp h1').1
    rw [Complex.re_ofReal_mul, Complex.zero_re] at h4
    have h5 : qv.re ≤ 0 := by
      by_contra hcon; push_neg at hcon; nlinarith
    apply Complex.ext
    · simp only [Complex.zero_re]; linarith [hq.1]
    · simp only [Complex.zero_im]; exact hq.2.symm
  exact (hA.dotProduct_mulVec_zero_iff v).mp h3

theorem trace_cfc (H : Matrix m m ℂ) (hH : H.IsHermitian) (g : ℝ → ℝ) :
    (cfc g H).trace = ∑ i, ((g (hH.eigenvalues i) : ℝ) : ℂ) := by
  rw [hH.cfc_eq]; unfold IsHermitian.cfc; rw [Unitary.conjStarAlgAut_apply]
  rw [Matrix.trace_mul_cycle, Unitary.coe_star_mul_self, Matrix.one_mul, trace_diagonal]
  rfl

end Gen

theorem mulVec_blockDiagonal {m o : Type} [Fintype m] [DecidableEq m] [Fintype o] [DecidableEq o]
    (M : o → Matrix m m ℂ) (v : m × o → ℂ) (i : m) (z : o) :
    (blockDiagonal M *ᵥ v) (i, z) = (M z *ᵥ (fun j => v (j, z))) i := by
  simp only [Matrix.mulVec, dotProduct, Fintype.sum_prod_type, blockDiagonal_apply]
  rw [Finset.sum_comm]
  rw [Finset.sum_eq_single z]
  · simp
  · intro w _ hw
    apply Finset.sum_eq_zero
    intro j _
    simp [Ne.symm hw]
  · simp

theorem supported_blockDiagonal {m o : Type} [Fintype m] [DecidableEq m] [Fintype o] [DecidableEq o]
    (A B : o → Matrix m m ℂ) (hs : ∀ z, IsSupported (A z) (B z)) :
    IsSupported (blockDiagonal A) (blockDiagonal B) := by
  intro v hv
  rw [LinearMap.mem_ker, Matrix.mulVecLin_apply] at hv ⊢
  funext ⟨i, z⟩
  rw [mulVec_blockDiagonal]
  have hz : B z *ᵥ (fun j => v (j, z)) = 0 := by
    funext j
    have := congrFun hv (j, z)
    rw [mulVec_blockDiagonal] at this
    exact this
  have hk : (fun j => v (j, z)) ∈ LinearMap.ker (B z).mulVecLin := by
    rw [LinearMap.mem_ker, Matrix.mulVecLin_apply]; exact hz
  have := hs z hk
  rw [LinearMap.mem_ker, Matrix.mulVecLin_apply] at this
  rw [this]; rfl

theorem relEnt_blockDiagonal {m o : Type} [Fintype m] [DecidableEq m] [Fintype o] [DecidableEq o]
    (A B : o → Matrix m m ℂ) (hA : ∀ z, (A z).IsHermitian) (hB : ∀ z, (B z).IsHermitian)
    (hs : ∀ z, IsSupported (A z) (B z)) :
    relativeEntropy (blockDiagonal A) (blockDiagonal B) =
      ((∑ z, (cfc (fun x : ℝ => x * Real.log x) (A z) - A z * cfc Real.log (B z)).trace.re : ℝ) : EReal) := by
  unfold relativeEntropy
  rw [if_pos (supported_blockDiagonal A B hs)]
  congr 1
  rw [cfc_blockDiagonal A hA, cfc_blockDiagonal B hB, ← blockDiagonal_mul, ← blockDiagonal_sub,
    trace_blockDiagonal, Complex.re_sum]
  rfl

end L48

namespace L48
open P31 CA CA2 P47

section Scale
variable {m : Type} [Fintype m] [DecidableEq m]

theorem sum_eig_eq_one (σ : Matrix m m ℂ) (hσ : WildeQIT.IsDensityOperator σ) :
    ∑ i, hσ.1.isHermitian.eigenvalues i = 1 := by
  have h1 := hσ.1.isHermitian.trace_eq_sum_eigenvalues
  have h2 : σ.trace = 1 := hσ.2
  have h3 := h1.symm.trans h2
  have := congrArg Complex.re h3
  simpa [Complex.re_sum] using this

theorem block_value (σ X : Matrix m m ℂ) (hσ : WildeQIT.IsDensityOperator σ) (b : ℝ) (hb : 0 ≤ b) :
    (cfc (fun x : ℝ => x * Real.log x) ((b : ℂ) • σ) - ((b : ℂ) • σ) * cfc Real.log X).trace.re =
      b * Real.log b + b * (cfc (fun x : ℝ => x * Real.log x) σ).trace.re -
        b * (σ * cfc Real.log X).trace.re := by
  classical
  rcases eq_or_lt_of_le hb with h0 | hpos
  · subst h0
    simp only [Complex.ofReal_zero, zero_smul, zero_mul, sub_zero, Real.log_zero, mul_zero, zero_add]
    rw [cfc_apply_zero]
    simp
  · have hσh := hσ.1.isHermitian
    have hsa : IsSelfAdjoint σ := hσh
    have hfin : (spectrum ℝ σ).Finite := Matrix.finite_real_spectrum
    have hsc : ((b : ℂ) • σ) = b • σ := (RCLike.real_smul_eq_coe_smul (K := ℂ) b σ).symm
    have e1 : cfc (fun x : ℝ => x * Real.log x) ((b : ℂ) • σ) =
        cfc (fun x : ℝ => b * Real.log b * x + b * (x * Real.log x)) σ := by
      rw [hsc, ← cfc_comp_smul b (fun x : ℝ => x * Real.log x) σ ((hfin.image _).continuousOn _) hsa]
      congr 1
      funext t
      simp only [smul_eq_mul]
      rcases eq_or_ne t 0 with ht | ht
      · subst ht; simp
      · rw [Real.log_mul hpos.ne' ht]; ring
    rw [Matrix.trace_sub, Complex.sub_re, e1, trace_cfc σ hσh, trace_cfc σ hσh, Complex.re_sum,
      Complex.re_sum, Matrix.smul_mul, Matrix.trace_smul, smul_eq_mul, Complex.re_ofReal_mul]
    simp only [Complex.ofReal_re]
    rw [show ∑ i, (b * Real.log b * hσh.eigenvalues i + b * (hσh.eigenvalues i * Real.log (hσh.eigenvalues i))) =
        b * Real.log b * ∑ i, hσh.eigenvalues i + b * ∑ i, hσh.eigenvalues i * Real.log (hσh.eigenvalues i) by
      rw [Finset.sum_add_distrib, Finset.mul_sum, Finset.mul_sum],
      sum_eig_eq_one σ hσ]
    ring

theorem log_scale_trace (σ X : Matrix m m ℂ) (hσ : WildeQIT.IsDensityOperator σ) (hX : X.PosSemidef)
    (hs : IsSupported σ X) (c : ℝ) (hc : 0 < c) :
    (σ * cfc Real.log ((c : ℂ) • X)).trace.re = Real.log c + (σ * cfc Real.log X).trace.re := by
  classical
  have hXh := hX.isHermitian
  have hsa : IsSelfAdjoint X := hXh
  have hfin : (spectrum ℝ X).Finite := Matrix.finite_real_spectrum
  have hsc : ((c : ℂ) • X) = c • X := (RCLike.real_smul_eq_coe_smul (K := ℂ) c X).symm
  have e1 : cfc Real.log ((c : ℂ) • X) = cfc (fun x : ℝ => Real.log (c * x)) X := by
    rw [hsc]
    exact (cfc_comp_smul c Real.log X ((hfin.image _).continuousOn _) hsa).symm
  rw [e1]
  set V : Matrix m m ℂ := (hXh.eigenvectorUnitary : Matrix m m ℂ) with hV
  set μ := hXh.eigenvalues with hμ
  have hcf : ∀ g : ℝ → ℝ, cfc g X = V * diagonal (fun i => ((g (μ i) : ℝ) : ℂ)) * star V := by
    intro g
    rw [hXh.cfc_eq]; unfold IsHermitian.cfc; rw [Unitary.conjStarAlgAut_apply]; rfl
  have hVV : star V * V = 1 := Unitary.coe_star_mul_self _
  -- trace formula in the eigenbasis of X
  have htr : ∀ g : ℝ → ℝ, (σ * cfc g X).trace = ∑ i, (star V * σ * V) i i * ((g (μ i) : ℝ) : ℂ) := by
    intro g
    rw [hcf g, show σ * (V * diagonal (fun i => ((g (μ i) : ℝ) : ℂ)) * star V) =
        (σ * V * diagonal (fun i => ((g (μ i) : ℝ) : ℂ))) * star V by simp only [Matrix.mul_assoc],
      Matrix.trace_mul_comm, ← Matrix.mul_assoc, ← Matrix.mul_assoc]
    simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_diagonal]
  -- the diagonal of σ in this basis vanishes on ker X
  have hzero : ∀ i, μ i = 0 → (star V * σ * V) i i = 0 := by
    intro i hi
    set v : m → ℂ := fun a => V a i with hv
    have hXv : X *ᵥ v = 0 := by
      have hXV : X * V = V * diagonal (fun j => ((μ j : ℝ) : ℂ)) := by
        have := hcf id
        rw [cfc_id ℝ X] at this
        rw [this, Matrix.mul_assoc, Matrix.mul_assoc, hVV, Matrix.mul_one]
        rfl
      funext a
      have := congrFun (congrFun hXV a) i
      simp only [Matrix.mul_diagonal] at this
      show ∑ b, X a b * V b i = 0
      rw [← Matrix.mul_apply, this, hi]; simp
    have hσv : σ *ᵥ v = 0 := by
      have hk : v ∈ LinearMap.ker X.mulVecLin := by
        rw [LinearMap.mem_ker, Matrix.mulVecLin_apply]; exact hXv
      have := hs hk
      rwa [LinearMap.mem_ker, Matrix.mulVecLin_apply] at this
    rw [Matrix.mul_assoc, Matrix.mul_apply]
    apply Finset.sum_eq_zero
    intro a _
    have : (σ * V) a i = 0 := by
      have := congrFun hσv a
      rw [Matrix.mul_apply]; exact this
    rw [this, mul_zero]
  have hsum : ∑ i, (star V * σ * V) i i = 1 := by
    have : (star V * σ * V).trace = 1 := by
      have hVV' : V * star V = 1 := Unitary.coe_mul_star_self _
      rw [Matrix.trace_mul_cycle, hVV', Matrix.one_mul]
      exact hσ.2
    exact this
  rw [htr, htr]
  have hterm : ∀ i, (star V * σ * V) i i * ((Real.log (c * μ i) : ℝ) : ℂ) =
      (Real.log c : ℂ) * (star V * σ * V) i i + (star V * σ * V) i i * ((Real.log (μ i) : ℝ) : ℂ) := by
    intro i
    rcases eq_or_ne (μ i) 0 with h | h
    · rw [hzero i h]; simp
    · rw [Real.log_mul hc.ne' h]; push_cast; ring
  simp_rw [hterm]
  rw [Finset.sum_add_distrib, ← Finset.mul_sum, hsum, Complex.add_re, mul_one, Complex.ofReal_re]

end Scale

theorem divS_smul {ι : Type} [Fintype ι] [DecidableEq ι] (S M : Matrix ι ι ℂ) (c : ℂ) :
    divS S (c • M) = c • divS S M := by
  ext a b
  rw [Matrix.smul_apply, smul_eq_mul]
  show (∫ t in Set.Ioi (0 : ℝ), (shiftInv S t * (c • M) * shiftInv S t) a b) =
    c * ∫ t in Set.Ioi (0 : ℝ), (shiftInv S t * M * shiftInv S t) a b
  rw [← integral_const_mul]
  congr 1
  funext t
  rw [Matrix.mul_smul, Matrix.smul_mul, Matrix.smul_apply, smul_eq_mul]

end L48

namespace L48
open P31 CA CA2 P47

theorem psd_sum {ι Y : Type} [Fintype ι] [DecidableEq ι] (s : Finset Y) (A : Y → Matrix ι ι ℂ)
    (h : ∀ i ∈ s, (A i).PosSemidef) : (∑ i ∈ s, A i).PosSemidef := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using PosSemidef.zero
  | insert j s hj ih =>
    rw [Finset.sum_insert hj]
    exact (h j (Finset.mem_insert_self j s)).add (ih (fun i hi => h i (Finset.mem_insert_of_mem hi)))

theorem kron_diag {m o : Type} [Fintype m] [DecidableEq m] [Fintype o] [DecidableEq o]
    (σ : Matrix m m ℂ) (b : o → ℝ) :
    σ ⊗ₖ diagonal (fun z => ((b z : ℝ) : ℂ)) = blockDiagonal (fun z => ((b z : ℝ) : ℂ) • σ) := by
  ext ⟨i, z⟩ ⟨j, w⟩
  simp only [Matrix.kroneckerMap_apply, diagonal_apply, blockDiagonal_apply, Matrix.smul_apply, smul_eq_mul]
  split_ifs <;> simp_all [mul_comm]

theorem supported_diag {o : Type} [Fintype o] [DecidableEq o] (b β : o → ℝ) (h : ∀ z, β z = 0 → b z = 0) :
    IsSupported (diagonal (fun z => ((b z : ℝ) : ℂ))) (diagonal (fun z => ((β z : ℝ) : ℂ))) := by
  intro v hv
  rw [LinearMap.mem_ker, Matrix.mulVecLin_apply] at hv ⊢
  funext z
  have := congrFun hv z
  simp only [Matrix.mulVec_diagonal, Pi.zero_apply] at this ⊢
  rcases mul_eq_zero.mp this with h1 | h1
  · have : β z = 0 := by exact_mod_cast h1
    rw [h z this]; simp
  · rw [h1, mul_zero]

end L48

open P31 CA CA2 P47 L48 in
theorem solution {L d : Type} [Fintype L] [Fintype d] [DecidableEq d] (ρ : L → Matrix d d ℂ)
    (hρ : ∀ x, WildeQIT.IsDensityOperator (ρ x)) (A : Matrix d d ℂ) (hA : QAlgorithms.IsEffect A)
    (p : L → ℝ) (hp0 : ∀ x, 0 ≤ p x) (hp1 : ∑ x, p x = 1) (x : L) (hx : 0 < p x)
    (n k : ℕ) (hn : 1 ≤ n) (hk : 1 ≤ k) :
    relativeEntropy (tensorPow (bern (obs A (ρ x))) k) (bernMix A ρ (pgmLaw p ρ n x) k) ≤
      ((Delta p ρ A n k x : ℝ) : EReal) := by
  classical
  set θ : L → ℝ := fun y => obs A (ρ y) with hθdef
  have hθ : ∀ y, 0 ≤ θ y ∧ θ y ≤ 1 := fun y => obs_mem A (ρ y) hA (hρ y)
  set R : L → Matrix (Fin n → d) (Fin n → d) ℂ := fun y => tensorPow (ρ y) n with hRdef
  have hR : ∀ y, (R y).PosSemidef := fun y => tprod_posSemidef _ (fun _ => (hρ y).1)
  have hRtr : ∀ y, (R y).trace = 1 := fun y => by
    simp only [hRdef]; rw [tensorPow_eq_tprod, trace_tprod]; simp [(hρ y).2]
  have hRd : ∀ y, WildeQIT.IsDensityOperator (R y) := fun y => ⟨hR y, hRtr y⟩
  set σ := R x with hσdef
  set S := ensembleState p ρ n with hSdef
  have hSeq : S = ∑ y, (p y : ℂ) • R y := rfl
  have hpR : ∀ y, ((p y : ℂ) • R y).PosSemidef := fun y => (hR y).smul (Complex.zero_le_real.mpr (hp0 y))
  have hS : S.PosSemidef := by rw [hSeq]; exact psd_sum _ _ (fun y _ => hpR y)
  set b : (Fin k → Fin 2) → ℝ := pw (θ x) with hbdef
  have hb0 : ∀ z, 0 ≤ b z := fun z => pw_nonneg _ (hθ x).1 (hθ x).2 z
  have hb1 : ∑ z, b z = 1 := sum_pw _
  have hpw1 : ∀ y (z : Fin k → Fin 2), pw (θ y) z ≤ 1 := by
    intro y z
    unfold pw
    apply Finset.prod_le_one (fun i _ => ?_) (fun i _ => ?_)
    · unfold bw; split_ifs <;> linarith [(hθ y).1, (hθ y).2]
    · unfold bw; split_ifs <;> linarith [(hθ y).1, (hθ y).2]
  set X : (Fin k → Fin 2) → Matrix (Fin n → d) (Fin n → d) ℂ :=
    fun z => ∑ y, ((p y * pw (θ y) z : ℝ) : ℂ) • R y with hXdef
  have hcoef : ∀ y (z : Fin k → Fin 2), 0 ≤ p y * pw (θ y) z := fun y z => mul_nonneg (hp0 y) (pw_nonneg _ (hθ y).1 (hθ y).2 z)
  have hX : ∀ z, (X z).PosSemidef := fun z =>
    psd_sum _ _ (fun y _ => (hR y).smul (Complex.zero_le_real.mpr (hcoef y z)))
  have hXS : ∀ z, IsSupported (X z) S := by
    intro z
    apply supported_of_le (X z) S (hX z) 1 one_pos
    have e : S - ((1 : ℝ) : ℂ) • X z = ∑ y, ((p y * (1 - pw (θ y) z) : ℝ) : ℂ) • R y := by
      rw [hSeq, hXdef]
      simp only [Complex.ofReal_one, one_smul, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl (fun y _ => ?_)
      rw [← sub_smul]; congr 1; push_cast; ring
    rw [e]
    exact psd_sum _ _ (fun y _ => (hR y).smul (Complex.zero_le_real.mpr
      (mul_nonneg (hp0 y) (by linarith [hpw1 y z]))))
  have hσX : ∀ z, 0 < b z → IsSupported σ (X z) := by
    intro z hbz
    apply supported_of_le σ (X z) (hR x) (p x * b z) (mul_pos hx hbz)
    have e : X z - ((p x * b z : ℝ) : ℂ) • σ = ∑ y ∈ Finset.univ.erase x, ((p y * pw (θ y) z : ℝ) : ℂ) • R y := by
      rw [hXdef]
      simp only
      rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ x)]
      simp only [hbdef, hσdef]
      abel
    rw [e]
    exact psd_sum _ _ (fun y _ => (hR y).smul (Complex.zero_le_real.mpr (hcoef y z)))
  have hσS : IsSupported σ S := by
    apply supported_of_le σ S (hR x) (p x) hx
    have e : S - ((p x : ℝ) : ℂ) • σ = ∑ y ∈ Finset.univ.erase x, (p y : ℂ) • R y := by
      rw [hSeq, ← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ x)]
      simp only [hσdef]
      abel
    rw [e]
    exact psd_sum _ _ (fun y _ => hpR y)
  -- the PGM law and eq. (17)
  set lam : L → ℝ := pgmLaw p ρ n x with hlamdef
  have hlam0 : ∀ y, 0 ≤ lam y := fun y => pgmLaw_nonneg p hp0 ρ hρ n x y
  set β : (Fin k → Fin 2) → ℝ := fun z => ∑ y, lam y * pw (θ y) z with hβdef
  have hβ0 : ∀ z, 0 ≤ β z := fun z =>
    Finset.sum_nonneg (fun y _ => mul_nonneg (hlam0 y) (pw_nonneg _ (hθ y).1 (hθ y).2 z))
  have h17 : ∀ (c : ℝ) (z : Fin k → Fin 2), (σ * divS S ((c : ℂ) • X z)).trace.re = c * β z := by
    intro c z
    have e1 : divS S (X z) = ∑ y, ((pw (θ y) z : ℝ) : ℂ) • pgmEffect p ρ n y := by
      rw [hXdef, divS_sum S hS]
      refine Finset.sum_congr rfl (fun y _ => ?_)
      unfold pgmEffect
      rw [show ((p y * pw (θ y) z : ℝ) : ℂ) • R y = ((pw (θ y) z : ℝ) : ℂ) • ((p y : ℂ) • R y) by
        rw [smul_smul]; push_cast; ring_nf]
      rw [divS_smul]
    rw [divS_smul, e1, Matrix.mul_smul, Matrix.trace_smul, smul_eq_mul, Complex.re_ofReal_mul,
      Matrix.mul_sum, Matrix.trace_sum, Complex.re_sum]
    congr 1
    simp only [hβdef, hlamdef]
    refine Finset.sum_congr rfl (fun y _ => ?_)
    rw [Matrix.mul_smul, Matrix.trace_smul, smul_eq_mul, Complex.re_ofReal_mul, Matrix.trace_mul_comm]
    unfold pgmLaw obs
    ring
  -- the two Bernoulli states are diagonal
  have hPb : ∀ y, tensorPow (bern (obs A (ρ y))) k = diagonal (fun z => ((pw (θ y) z : ℝ) : ℂ)) := by
    intro y; rw [bern_eq, tensorPow_diagonal]; rfl
  have hM : bernMix A ρ lam k = diagonal (fun z => ((β z : ℝ) : ℂ)) := by
    unfold bernMix
    simp_rw [hPb]
    ext v w
    rw [Matrix.sum_apply]
    simp only [Matrix.smul_apply, diagonal_apply, smul_eq_mul]
    by_cases h : v = w
    · subst h
      simp only [if_true, hβdef]
      push_cast
      rfl
    · simp [h]
  -- the main inequality of Lemma 3.2, and positivity of the estimated Bernoulli law
  set F := (cfc (fun t : ℝ => t * Real.log t) σ).trace.re with hFdef
  set G : (Fin k → Fin 2) → ℝ := fun z => (σ * cfc Real.log (X z)).trace.re with hGdef
  set GS := (σ * cfc Real.log S).trace.re with hGSdef
  have h32 : ∀ z, 0 < b z → G z - GS ≤ Real.log (β z) := by
    intro z hbz
    have h := PrettyGoodShadow.lemma_3_2 σ (X z) S (hRd x) (hX z) hS (hσX z hbz) (hXS z)
    rw [Matrix.mul_sub, Matrix.trace_sub, Complex.sub_re] at h
    have h1 := h17 1 z
    rw [Complex.ofReal_one, one_smul, one_mul] at h1
    rw [h1] at h
    exact h
  have hβpos : ∀ z, 0 < b z → 0 < β z := by
    intro z hbz
    rcases eq_or_lt_of_le (hβ0 z) with h | h
    · exfalso
      set c := Real.exp (|G z - GS| + 1) with hc_def
      have hc : 0 < c := Real.exp_pos _
      have hc0 : (c : ℂ) ≠ 0 := by exact_mod_cast hc.ne'
      have hcX : ((c : ℂ) • X z).PosSemidef := (hX z).smul (Complex.zero_le_real.mpr hc.le)
      have hsupp1 : IsSupported σ ((c : ℂ) • X z) := by
        intro v hv
        apply hσX z hbz
        rw [LinearMap.mem_ker, Matrix.mulVecLin_apply] at hv ⊢
        rw [Matrix.smul_mulVec] at hv
        exact (smul_eq_zero.mp hv).resolve_left hc0
      have hsupp2 : IsSupported ((c : ℂ) • X z) S := by
        intro v hv
        have := hXS z hv
        rw [LinearMap.mem_ker, Matrix.mulVecLin_apply] at this ⊢
        rw [Matrix.smul_mulVec, this, smul_zero]
      have h3 := PrettyGoodShadow.lemma_3_2 σ ((c : ℂ) • X z) S (hRd x) hcX hS hsupp1 hsupp2
      rw [Matrix.mul_sub, Matrix.trace_sub, Complex.sub_re,
        log_scale_trace σ (X z) (hRd x) (hX z) (hσX z hbz) c hc, h17 c z, ← h, mul_zero,
        Real.log_zero] at h3
      have hlc : Real.log c = |G z - GS| + 1 := Real.log_exp _
      rw [hlc] at h3
      have := neg_abs_le (G z - GS)
      simp only [hGdef, hGSdef] at this h3
      linarith
    · exact h
  -- the left-hand side
  have hsuppL : IsSupported (diagonal (fun z => ((b z : ℝ) : ℂ))) (diagonal (fun z => ((β z : ℝ) : ℂ))) :=
    supported_diag b β (fun z hz => by
      by_contra hbz
      exact absurd hz (hβpos z (lt_of_le_of_ne (hb0 z) (Ne.symm hbz))).ne')
  have hLHS : relativeEntropy (tensorPow (bern (obs A (ρ x))) k) (bernMix A ρ lam k) =
      ((∑ z, (b z * Real.log (b z) - b z * Real.log (β z)) : ℝ) : EReal) := by
    rw [hPb x, hM]
    exact relEnt_diag b β hsuppL
  -- the two relative entropies in `Δ`
  have hkron : tensorPow (ρ x) n ⊗ₖ tensorPow (bern (obs A (ρ x))) k =
      blockDiagonal (fun z => ((b z : ℝ) : ℂ) • σ) := by
    rw [hPb x]; exact kron_diag σ b
  have hSplus : Splus p ρ A n k = blockDiagonal X := by
    unfold Splus
    simp_rw [hPb]
    ext ⟨i, z⟩ ⟨j, w⟩
    rw [Matrix.sum_apply, blockDiagonal_apply]
    simp only [Matrix.smul_apply, Matrix.kroneckerMap_apply, diagonal_apply, smul_eq_mul]
    split_ifs with hzw
    · subst hzw
      simp only [if_true, hXdef, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul]
      refine Finset.sum_congr rfl (fun y _ => ?_)
      push_cast; ring
    · simp
  have hherm1 : ∀ z, (((b z : ℝ) : ℂ) • σ).IsHermitian := fun z =>
    ((hR x).smul (Complex.zero_le_real.mpr (hb0 z))).isHermitian
  have hherm2 : ∀ z, (X z).IsHermitian := fun z => (hX z).isHermitian
  have hblocks : ∀ z, IsSupported (((b z : ℝ) : ℂ) • σ) (X z) := by
    intro z
    by_cases hbz : b z = 0
    · intro v _
      rw [hbz, LinearMap.mem_ker, Matrix.mulVecLin_apply]
      simp
    · have hs := hσX z (lt_of_le_of_ne (hb0 z) (Ne.symm hbz))
      intro v hv
      have := hs hv
      rw [LinearMap.mem_ker, Matrix.mulVecLin_apply] at this ⊢
      rw [Matrix.smul_mulVec, this, smul_zero]
  have hD1 : relativeEntropy (tensorPow (ρ x) n ⊗ₖ tensorPow (bern (obs A (ρ x))) k) (Splus p ρ A n k) =
      ((∑ z, (cfc (fun t : ℝ => t * Real.log t) (((b z : ℝ) : ℂ) • σ) -
        (((b z : ℝ) : ℂ) • σ) * cfc Real.log (X z)).trace.re : ℝ) : EReal) := by
    rw [hkron, hSplus]
    exact relEnt_blockDiagonal _ _ hherm1 hherm2 hblocks
  have hD2 : relativeEntropy (tensorPow (ρ x) n) (ensembleState p ρ n) = ((F - GS : ℝ) : EReal) := by
    show relativeEntropy σ S = _
    unfold relativeEntropy
    rw [if_pos hσS, Matrix.trace_sub, Complex.sub_re]
  have hDelta : Delta p ρ A n k x =
      ∑ z, (b z * Real.log (b z) + b z * F - b z * G z) - (F - GS) := by
    unfold Delta
    rw [hD1, hD2, EReal.toReal_coe, EReal.toReal_coe]
    congr 1
    refine Finset.sum_congr rfl (fun z _ => ?_)
    exact block_value σ (X z) (hRd x) (b z) (hb0 z)
  rw [hLHS, hDelta, EReal.coe_le_coe_iff]
  have hre : ∑ z, (b z * Real.log (b z) + b z * F - b z * G z) - (F - GS) =
      ∑ z, (b z * Real.log (b z) - b z * (G z - GS)) := by
    have : F - GS = ∑ z, b z * (F - GS) := by rw [← Finset.sum_mul, hb1, one_mul]
    rw [this, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl (fun z _ => ?_)
    ring
  rw [hre]
  apply Finset.sum_le_sum
  intro z _
  by_cases hbz : b z = 0
  · simp [hbz]
  · have hbpos : 0 < b z := lt_of_le_of_ne (hb0 z) (Ne.symm hbz)
    have := mul_le_mul_of_nonneg_left (h32 z hbpos) (hb0 z)
    linarith
