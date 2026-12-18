-- Prove2me | solution 1 for PrettyGoodShadow.median_bound
-- status  : ACCEPTED   (prove)
-- author  : @wurtle
-- created : 2026-12-17T21:39:45.044969+00:00
-- url     : https://prove2.me/submissions/619917bc-b41e-4a7f-96a5-33a04321a88c

import Mathlib
import Definitions.hex_a1.hex_50.Def_WildeQIT_IsDensityOperator
import Definitions.hex_c0.hex_0e.Def_PrettyGoodShadow_pgmEffect
import Definitions.hex_f2.hex_89.Def_QAlgorithms_Defs_Ensemble
import Definitions.hex_7c.hex_d4.Def_PrettyGoodShadow_failureProb
import Theorems.hex_ed.hex_bc.Thm_PrettyGoodShadow_eq_29_30_boosting

set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option linter.style.haveILetI false

open MeasureTheory Filter Topology Matrix
open scoped ComplexOrder MatrixOrder Matrix.Norms.L2Operator

open PrettyGoodShadow
open DimFreeShadow (ensembleState)
open ShadowTomography.UpperBound (tensorPow)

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

theorem card_filter_eq_countP {R : ℕ} (v : Fin R → ℝ) (P : ℝ → Prop) [DecidablePred P] :
    (Finset.univ.filter (fun r => P (v r))).card = (List.ofFn v).countP (fun b => decide (P b)) := by
  have h1 : (List.ofFn v).countP (fun b => decide (P b)) =
      Multiset.countP P (Multiset.map v Finset.univ.val) := by
    rw [Fin.univ_val_map, Multiset.coe_countP]
  rw [h1, Multiset.countP_map]
  rfl

theorem median_far {R : ℕ} (hR : Odd R) (v : Fin R → ℝ) (a ε : ℝ) (h : ε < |medianOdd v - a|) :
    R < 2 * (Finset.univ.filter (fun r => ε < |v r - a|)).card := by
  classical
  obtain ⟨m, rfl⟩ := hR
  set l := (List.ofFn v).insertionSort (· ≤ ·) with hldef
  have hl : l.Pairwise (· ≤ ·) := List.pairwise_insertionSort _ _
  have hperm : l.Perm (List.ofFn v) := List.perm_insertionSort _ _
  have hlen : l.length = 2 * m + 1 := by rw [hldef, List.length_insertionSort, List.length_ofFn]
  have hmid : (2 * m + 1) / 2 = m := by omega
  have hml : m < l.length := by omega
  have hμ : medianOdd v = l[m] := by
    unfold medianOdd
    rw [hmid]
    exact List.getD_eq_getElem _ _ hml
  rw [card_filter_eq_countP v (fun b => ε < |b - a|), ← hperm.countP_eq]
  rw [hμ] at h
  rw [← List.take_append_drop m l, List.countP_append]
  rcases lt_abs.mp h with h1 | h1
  · -- the upper half is far
    have hdrop : (l.drop m).countP (fun b => decide (ε < |b - a|)) = (l.drop m).length := by
      rw [List.countP_eq_length]
      intro b hb
      obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hb
      rw [List.getElem_drop]
      have hj' : m + j < l.length := by simp at hj; omega
      have hle : l[m] ≤ l[m + j] := by
        have := hl.rel_get_of_le (a := ⟨m, hml⟩) (b := ⟨m + j, hj'⟩) (by simp)
        simpa using this
      simp only [decide_eq_true_eq]
      rw [lt_abs]; left; linarith
    have hdl : (l.drop m).length = m + 1 := by rw [List.length_drop]; omega
    omega
  · -- the lower half is far
    have htake : (l.take (m + 1)).countP (fun b => decide (ε < |b - a|)) = (l.take (m + 1)).length := by
      rw [List.countP_eq_length]
      intro b hb
      obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hb
      rw [List.getElem_take]
      have hj' : j ≤ m := by simp at hj; omega
      have hle : l[j] ≤ l[m] := by
        have := hl.rel_get_of_le (a := ⟨j, by omega⟩) (b := ⟨m, hml⟩) (by simp; omega)
        simpa using this
      simp only [decide_eq_true_eq]
      rw [lt_abs]; right; linarith
    have htl : (l.take (m + 1)).length = m + 1 := by rw [List.length_take]; omega
    have hsplit : (l.take m).countP (fun b => decide (ε < |b - a|)) +
        (l.drop m).countP (fun b => decide (ε < |b - a|)) =
        (l.take (m + 1)).countP (fun b => decide (ε < |b - a|)) +
        (l.drop (m + 1)).countP (fun b => decide (ε < |b - a|)) := by
      rw [← List.countP_append, ← List.countP_append, List.take_append_drop, List.take_append_drop]
    omega

theorem errProb_le_maxErr {m : ℕ} (q : L → ℝ) (ρ : L → Matrix d d ℂ) (O : Fin m → Matrix d d ℂ)
    (k T : ℕ) (ε : ℝ) (x : L) (i : Fin m) : errProb q ρ k T (O i) ε x ≤ maxErr q ρ O k T ε x := by
  unfold maxErr
  exact le_ciSup (Set.finite_range (fun j : Fin m => errProb q ρ k T (O j) ε x)).bddAbove i

theorem wt_prod (p : L → ℝ) (ρ : L → Matrix d d ℂ) {m : ℕ} (O : Fin m → Matrix d d ℂ) (ε : ℝ)
    (k T : ℕ) (R : ℕ) (x : L) :
    wt p ρ O ε k T R x = p x * ∏ r ∈ Finset.range R, (1 + 2 * maxErr (prior p ρ O ε k T r) ρ O k T ε x) := by
  induction R with
  | zero => simp [wt]
  | succ R ih =>
    rw [Finset.prod_range_succ, ← mul_assoc, ← ih]
    rfl

end CA2

open P31 CA CA2 in
theorem solution {L d : Type} [Fintype L] [Fintype d] [DecidableEq d]
    (ρ : L → Matrix d d ℂ) (hρ : ∀ x, WildeQIT.IsDensityOperator (ρ x)) (p : L → ℝ)
    (hp0 : ∀ x, 0 ≤ p x) (hp1 : ∑ x, p x = 1) (m : ℕ) (hm : 1 ≤ m) (O : Fin m → Matrix d d ℂ)
    (hOh : ∀ i, (O i).IsHermitian) (hOn : ∀ i, ‖O i‖ ≤ 1) (ε : ℝ) (hε : 0 < ε) (k T R : ℕ)
    (hk : 1 ≤ k) (hT : 1 ≤ T) (hR : Odd R) :
    (∀ (x : L) (i : Fin m),
      ∑ y : Fin R → L with ε < |medianOdd (fun r => obs (O i) (ρ (y r))) - obs (O i) (ρ x)|,
          ∏ r : Fin R, alg1Law (prior p ρ O ε k T r) ρ k T x (y r) ≤
        (3 : ℝ) ^ (-(R : ℝ) / 2) * ∏ r : Fin R, (1 + 2 * maxErr (prior p ρ O ε k T r) ρ O k T ε x)) ∧
    (48 / ε ^ 2 ≤ (k : ℝ) → 2 * (m : ℝ) * Real.exp (-(T : ℝ) / 128) ≤ 1 / 8 →
      (∀ i : Fin m, ∑ x, p x * ∑ y : Fin R → L with
            ε < |medianOdd (fun r => obs (O i) (ρ (y r))) - obs (O i) (ρ x)|,
          ∏ r : Fin R, alg1Law (prior p ρ O ε k T r) ρ k T x (y r) ≤ (Real.sqrt 3 / 2) ^ R) ∧
      failureProb p ρ O ε k T R ≤ (m : ℝ) * (Real.sqrt 3 / 2) ^ R) := by
  classical
  have hq := fun r : ℕ => prior_facts ρ hρ p hp0 hp1 O ε k T r
  have ha0 : ∀ (r : ℕ) x y, 0 ≤ alg1Law (prior p ρ O ε k T r) ρ k T x y := fun r x y =>
    alg1Law_nonneg _ (hq r).2.1 ρ hρ k T x y
  have ha1 : ∀ (r : ℕ) x, ∑ y, alg1Law (prior p ρ O ε k T r) ρ k T x y ≤ 1 := fun r x =>
    alg1Law_sum_le_one _ (hq r).2.1 (hq r).2.2.1 ρ hρ k T hT x
  have h3pos : (0 : ℝ) < 3 := by norm_num
  have part1 : ∀ (x : L) (i : Fin m),
      ∑ y : Fin R → L with ε < |medianOdd (fun r => obs (O i) (ρ (y r))) - obs (O i) (ρ x)|,
          ∏ r : Fin R, alg1Law (prior p ρ O ε k T r) ρ k T x (y r) ≤
        (3 : ℝ) ^ (-(R : ℝ) / 2) * ∏ r : Fin R, (1 + 2 * maxErr (prior p ρ O ε k T r) ρ O k T ε x) := by
    intro x i
    set far : L → Prop := fun y => ε < |obs (O i) (ρ y) - obs (O i) (ρ x)| with hfar
    set c : L → ℝ := fun y => if far y then 3 else 1 with hc
    set a : Fin R → L → ℝ := fun r y => alg1Law (prior p ρ O ε k T r) ρ k T x y with ha
    have hc0 : ∀ y, 0 ≤ c y := fun y => by simp only [hc]; split_ifs <;> norm_num
    -- the median being far forces many far rounds
    have hkey : ∀ y : Fin R → L, ε < |medianOdd (fun r => obs (O i) (ρ (y r))) - obs (O i) (ρ x)| →
        1 ≤ (3 : ℝ) ^ (-(R : ℝ) / 2) * ∏ r, c (y r) := by
      intro y hy
      have hmf := median_far hR (fun r => obs (O i) (ρ (y r))) (obs (O i) (ρ x)) ε hy
      set N := (Finset.univ.filter (fun r => ε < |obs (O i) (ρ (y r)) - obs (O i) (ρ x)|)).card with hN
      have hprod : ∏ r, c (y r) = (3 : ℝ) ^ N := by
        simp only [hc, hfar]
        rw [Finset.prod_ite, Finset.prod_const, Finset.prod_const_one, mul_one]
      rw [hprod, ← Real.rpow_natCast, ← Real.rpow_add h3pos]
      apply Real.one_le_rpow (by norm_num)
      have : (R : ℝ) < 2 * (N : ℝ) := by exact_mod_cast hmf
      linarith
    calc ∑ y : Fin R → L with ε < |medianOdd (fun r => obs (O i) (ρ (y r))) - obs (O i) (ρ x)|,
          ∏ r : Fin R, a r (y r)
        ≤ ∑ y : Fin R → L, (3 : ℝ) ^ (-(R : ℝ) / 2) * ∏ r, (c (y r) * a r (y r)) := by
          rw [Finset.sum_filter]
          refine Finset.sum_le_sum (fun y _ => ?_)
          have hnn : 0 ≤ ∏ r, a r (y r) := Finset.prod_nonneg (fun r _ => ha0 r x (y r))
          split_ifs with hy
          · rw [Finset.prod_mul_distrib, ← mul_assoc]
            calc ∏ r, a r (y r) = 1 * ∏ r, a r (y r) := (one_mul _).symm
              _ ≤ _ := mul_le_mul_of_nonneg_right (hkey y hy) hnn
          · exact mul_nonneg (Real.rpow_nonneg h3pos.le _)
              (Finset.prod_nonneg (fun r _ => mul_nonneg (hc0 _) (ha0 r x (y r))))
      _ = (3 : ℝ) ^ (-(R : ℝ) / 2) * ∏ r : Fin R, ∑ y', c y' * a r y' := by
          rw [← Finset.mul_sum]
          congr 1
          exact (Fintype.prod_sum (fun r y' => c y' * a r y')).symm
      _ ≤ (3 : ℝ) ^ (-(R : ℝ) / 2) * ∏ r : Fin R, (1 + 2 * maxErr (prior p ρ O ε k T r) ρ O k T ε x) := by
          apply mul_le_mul_of_nonneg_left _ (Real.rpow_nonneg h3pos.le _)
          refine Finset.prod_le_prod (fun r _ => Finset.sum_nonneg (fun y' _ => mul_nonneg (hc0 _) (ha0 (r : ℕ) x y'))) ?_
          intro r _
          have hsplit : ∑ y', c y' * a r y' = ∑ y', a r y' + 2 * ∑ y' with far y', a r y' := by
            rw [Finset.sum_filter, Finset.mul_sum, ← Finset.sum_add_distrib]
            refine Finset.sum_congr rfl (fun y' _ => ?_)
            simp only [hc]
            split_ifs <;> ring
          rw [hsplit]
          have h1 := ha1 r x
          have h2 : ∑ y' with far y', a r y' ≤ maxErr (prior p ρ O ε k T r) ρ O k T ε x :=
            errProb_le_maxErr (prior p ρ O ε k T r) ρ O k T ε x i
          linarith
  refine ⟨part1, fun hk48 hTm => ?_⟩
  have hZ := (PrettyGoodShadow.eq_29_30_boosting ρ hρ p hp0 hp1 m hm O hOh hOn ε hε k T hk48 hT hTm).2 R
  have hpow : (3 : ℝ) ^ (-(R : ℝ) / 2) * (3 / 2 : ℝ) ^ R = (Real.sqrt 3 / 2) ^ R := by
    rw [div_pow, div_pow, Real.sqrt_eq_rpow, ← Real.rpow_natCast (3 ^ (1 / 2 : ℝ)), ← Real.rpow_mul (by norm_num),
      ← Real.rpow_natCast (3 : ℝ) R]
    rw [mul_div_assoc', ← Real.rpow_add h3pos]
    congr 2
    ring
  have hpart2a : ∀ i : Fin m, ∑ x, p x * ∑ y : Fin R → L with
        ε < |medianOdd (fun r => obs (O i) (ρ (y r))) - obs (O i) (ρ x)|,
      ∏ r : Fin R, alg1Law (prior p ρ O ε k T r) ρ k T x (y r) ≤ (Real.sqrt 3 / 2) ^ R := by
    intro i
    calc ∑ x, p x * ∑ y : Fin R → L with
            ε < |medianOdd (fun r => obs (O i) (ρ (y r))) - obs (O i) (ρ x)|,
          ∏ r : Fin R, alg1Law (prior p ρ O ε k T r) ρ k T x (y r)
        ≤ ∑ x, p x * ((3 : ℝ) ^ (-(R : ℝ) / 2) *
            ∏ r : Fin R, (1 + 2 * maxErr (prior p ρ O ε k T r) ρ O k T ε x)) :=
          Finset.sum_le_sum (fun x _ => mul_le_mul_of_nonneg_left (part1 x i) (hp0 x))
      _ = (3 : ℝ) ^ (-(R : ℝ) / 2) * ∑ x, wt p ρ O ε k T R x := by
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl (fun x _ => ?_)
          rw [wt_prod, ← Fin.prod_univ_eq_prod_range (fun r => 1 + 2 * maxErr (prior p ρ O ε k T r) ρ O k T ε x) R]
          ring
      _ ≤ (3 : ℝ) ^ (-(R : ℝ) / 2) * (3 / 2 : ℝ) ^ R :=
          mul_le_mul_of_nonneg_left hZ (Real.rpow_nonneg h3pos.le _)
      _ = (Real.sqrt 3 / 2) ^ R := hpow
  refine ⟨hpart2a, ?_⟩
  -- union bound over the observables
  unfold failureProb
  calc ∑ x, p x * ∑ y : Fin R → L with
          (∃ i, ε < |medianOdd (fun r => obs (O i) (ρ (y r))) - obs (O i) (ρ x)|),
        ∏ r : Fin R, alg1Law (prior p ρ O ε k T r) ρ k T x (y r)
      ≤ ∑ x, p x * ∑ i : Fin m, ∑ y : Fin R → L with
          ε < |medianOdd (fun r => obs (O i) (ρ (y r))) - obs (O i) (ρ x)|,
        ∏ r : Fin R, alg1Law (prior p ρ O ε k T r) ρ k T x (y r) := by
        refine Finset.sum_le_sum (fun x _ => mul_le_mul_of_nonneg_left ?_ (hp0 x))
        simp_rw [Finset.sum_filter]
        rw [Finset.sum_comm]
        refine Finset.sum_le_sum (fun y _ => ?_)
        have hnn : 0 ≤ ∏ r : Fin R, alg1Law (prior p ρ O ε k T r) ρ k T x (y r) :=
          Finset.prod_nonneg (fun r _ => ha0 r x (y r))
        split_ifs with h
        · obtain ⟨i0, hi0⟩ := h
          calc ∏ r : Fin R, alg1Law (prior p ρ O ε k T r) ρ k T x (y r)
              = (if ε < |medianOdd (fun r => obs (O i0) (ρ (y r))) - obs (O i0) (ρ x)| then
                  ∏ r : Fin R, alg1Law (prior p ρ O ε k T r) ρ k T x (y r) else 0) := (if_pos hi0).symm
            _ ≤ ∑ i, (if ε < |medianOdd (fun r => obs (O i) (ρ (y r))) - obs (O i) (ρ x)| then
                  ∏ r : Fin R, alg1Law (prior p ρ O ε k T r) ρ k T x (y r) else 0) :=
                Finset.single_le_sum (f := fun i => (if ε < |medianOdd (fun r => obs (O i) (ρ (y r))) -
                  obs (O i) (ρ x)| then ∏ r : Fin R, alg1Law (prior p ρ O ε k T r) ρ k T x (y r) else 0))
                  (fun i _ => by split_ifs <;> simp [hnn]) (Finset.mem_univ i0)
        · exact Finset.sum_nonneg (fun i _ => by split_ifs <;> simp [hnn])
    _ = ∑ i : Fin m, ∑ x, p x * ∑ y : Fin R → L with
          ε < |medianOdd (fun r => obs (O i) (ρ (y r))) - obs (O i) (ρ x)|,
        ∏ r : Fin R, alg1Law (prior p ρ O ε k T r) ρ k T x (y r) := by
        simp_rw [Finset.mul_sum]
        rw [Finset.sum_comm]
    _ ≤ ∑ i : Fin m, (Real.sqrt 3 / 2) ^ R := Finset.sum_le_sum (fun i _ => hpart2a i)
    _ = (m : ℝ) * (Real.sqrt 3 / 2) ^ R := by
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
