-- Prove2me | solution 1 for PrettyGoodShadow.lemma_4_9
-- status  : ACCEPTED   (prove)
-- author  : @wurtle
-- created : 2026-12-17T22:12:26.925864+00:00
-- url     : https://prove2.me/submissions/3a30a35e-21e1-4115-92ff-d439f4506be2

import Mathlib
import Definitions.hex_a1.hex_50.Def_WildeQIT_IsDensityOperator
import Definitions.hex_e7.hex_33.Def_QAlgorithms_Defs_Information
import Definitions.hex_53.hex_cf.Def_PrettyGoodShadow_Delta
import Definitions.hex_a0.hex_e6.Def_PrettyGoodShadow_labelRelEntropy
import Definitions.hex_c0.hex_0e.Def_PrettyGoodShadow_pgmEffect
import Theorems.hex_71.hex_fe.Thm_PrettyGoodShadow_lemma_4_10
import Theorems.hex_98.hex_fe.Thm_PrettyGoodShadow_data_processing_label

set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option linter.style.haveILetI false

open MeasureTheory Filter Topology Matrix
open scoped ComplexOrder MatrixOrder

open PrettyGoodShadow
open DimFreeShadow (ensembleState)
open ShadowTomography.UpperBound (tensorPow)
open QAlgorithms.Papers.Independent.Dependency50.P21 (relativeEntropy)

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

namespace KL

theorem trace_conj {n : Type} [Fintype n] [DecidableEq n] (U D : Matrix n n ℂ) (hU : star U * U = 1) :
    (U * D * star U).trace = D.trace := by
  rw [Matrix.trace_mul_cycle, hU, Matrix.one_mul]

theorem trace_diag_conj {n : Type} [Fintype n] [DecidableEq n] (d g : n → ℂ) (W : Matrix n n ℂ) :
    (diagonal d * W * diagonal g * star W).trace = ∑ i, ∑ j, d i * W i j * g j * star (W i j) := by
  simp only [Matrix.trace, Matrix.diag_apply]
  refine Finset.sum_congr rfl (fun i _ => ?_)
  rw [Matrix.mul_apply]
  refine Finset.sum_congr rfl (fun j _ => ?_)
  rw [Matrix.mul_diagonal, Matrix.diagonal_mul, Matrix.star_apply]

theorem scalar_klein (a b : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b) (hab : b = 0 → a = 0) :
    a - b ≤ a * Real.log a - a * Real.log b := by
  rcases eq_or_lt_of_le ha with h | h
  · subst h; simp; exact hb
  · have hb' : 0 < b := by
      rcases eq_or_lt_of_le hb with h' | h'
      · exact absurd (hab h'.symm) h.ne'
      · exact h'
    have hlog := Real.log_le_sub_one_of_pos (div_pos hb' h)
    rw [Real.log_div hb'.ne' h.ne'] at hlog
    have : a * (Real.log b - Real.log a) ≤ a * (b / a - 1) := mul_le_mul_of_nonneg_left hlog ha
    rw [mul_sub, mul_sub, mul_div_cancel₀ _ h.ne', mul_one] at this
    linarith

theorem klein {n : Type} [Fintype n] [DecidableEq n] (ρ σ : Matrix n n ℂ)
    (hρ : ρ.PosSemidef) (hσ : σ.PosSemidef) (htr : ρ.trace = σ.trace)
    (hs : LinearMap.ker σ.mulVecLin ≤ LinearMap.ker ρ.mulVecLin) :
    0 ≤ (cfc (fun x : ℝ => x * Real.log x) ρ - ρ * cfc Real.log σ).trace.re := by
  classical
  have hρh := hρ.isHermitian
  have hσh := hσ.isHermitian
  set U : Matrix n n ℂ := (hρh.eigenvectorUnitary : Matrix n n ℂ) with hUdef
  set V : Matrix n n ℂ := (hσh.eigenvectorUnitary : Matrix n n ℂ) with hVdef
  set lam := hρh.eigenvalues with hlam
  set mu := hσh.eigenvalues with hmu
  have hUU : star U * U = 1 := Matrix.mem_unitaryGroup_iff'.mp hρh.eigenvectorUnitary.2
  have hVV : star V * V = 1 := Matrix.mem_unitaryGroup_iff'.mp hσh.eigenvectorUnitary.2
  have hVV' : V * star V = 1 := Matrix.mem_unitaryGroup_iff.mp hσh.eigenvectorUnitary.2
  have hUU' : U * star U = 1 := Matrix.mem_unitaryGroup_iff.mp hρh.eigenvectorUnitary.2
  have hρeq : ρ = U * diagonal (fun i => ((lam i : ℝ) : ℂ)) * star U := by
    conv_lhs => rw [hρh.spectral_theorem]
    rw [Unitary.conjStarAlgAut_apply]; rfl
  have hσeq : σ = V * diagonal (fun j => ((mu j : ℝ) : ℂ)) * star V := by
    conv_lhs => rw [hσh.spectral_theorem]
    rw [Unitary.conjStarAlgAut_apply]; rfl
  have hcfcρ : cfc (fun x : ℝ => x * Real.log x) ρ =
      U * diagonal (fun i => ((lam i * Real.log (lam i) : ℝ) : ℂ)) * star U := by
    rw [hρh.cfc_eq]; unfold IsHermitian.cfc; rw [Unitary.conjStarAlgAut_apply]; rfl
  have hcfcσ : cfc Real.log σ = V * diagonal (fun j => ((Real.log (mu j) : ℝ) : ℂ)) * star V := by
    rw [hσh.cfc_eq]; unfold IsHermitian.cfc; rw [Unitary.conjStarAlgAut_apply]; rfl
  set W := star U * V with hW
  have hWW : W * star W = 1 := by
    rw [hW, star_mul, star_star, Matrix.mul_assoc, ← Matrix.mul_assoc V, hVV', Matrix.one_mul, hUU]
  have hWW' : star W * W = 1 := by
    rw [hW, star_mul, star_star, Matrix.mul_assoc, ← Matrix.mul_assoc U, hUU', Matrix.one_mul, hVV]
  set w : n → n → ℝ := fun i j => Complex.normSq (W i j) with hw
  have hw0 : ∀ i j, 0 ≤ w i j := fun i j => Complex.normSq_nonneg _
  have hrow : ∀ i, ∑ j, w i j = 1 := by
    intro i
    have h := congrArg (fun M => M i i) hWW
    simp only [Matrix.mul_apply, Matrix.one_apply_eq, star_apply] at h
    have h2 := congrArg Complex.re h
    simp only [Complex.re_sum, Complex.one_re] at h2
    rw [← h2]
    refine Finset.sum_congr rfl (fun j _ => ?_)
    simp only [hw, RCLike.star_def, Complex.mul_re, Complex.conj_re, Complex.conj_im, Complex.normSq_apply]
    ring
  have hcol : ∀ j, ∑ i, w i j = 1 := by
    intro j
    have h := congrArg (fun M => M j j) hWW'
    simp only [Matrix.mul_apply, Matrix.one_apply_eq, star_apply] at h
    have h2 := congrArg Complex.re h
    simp only [Complex.re_sum, Complex.one_re] at h2
    rw [← h2]
    refine Finset.sum_congr rfl (fun i _ => ?_)
    simp only [hw, RCLike.star_def, Complex.mul_re, Complex.conj_re, Complex.conj_im, Complex.normSq_apply]
    ring
  -- the support condition: `μ_j = 0`, `λ_i ≠ 0` forces `W_ij = 0`
  have hsupp : ∀ i j, mu j = 0 → w i j ≠ 0 → lam i = 0 := by
    intro i j hmj hwij
    -- the j-th column of V lies in ker σ
    set v : n → ℂ := fun a => V a j with hv
    have hσv : σ *ᵥ v = 0 := by
      have hσV : σ * V = V * diagonal (fun j => ((mu j : ℝ) : ℂ)) := by
        rw [hσeq, Matrix.mul_assoc, Matrix.mul_assoc, hVV, Matrix.mul_one]
      funext a
      have := congrArg (fun M => M a j) hσV
      simp only [Matrix.mul_diagonal] at this
      show ∑ b, σ a b * V b j = 0
      rw [← Matrix.mul_apply, this, hmj]; simp
    have hρv : ρ *ᵥ v = 0 := by
      have hk : v ∈ LinearMap.ker σ.mulVecLin := by
        rw [LinearMap.mem_ker, Matrix.mulVecLin_apply]; exact hσv
      have := hs hk
      rwa [LinearMap.mem_ker, Matrix.mulVecLin_apply] at this
    -- (U* ρ V)_{ij} = λ_i W_ij
    have hUρV : star U * ρ * V = diagonal (fun i => ((lam i : ℝ) : ℂ)) * W := by
      rw [hρeq, hW]
      simp only [← Matrix.mul_assoc]
      rw [hUU, Matrix.one_mul, Matrix.mul_assoc _ (star U)]
    have hentry := congrArg (fun M => M i j) hUρV
    simp only [Matrix.diagonal_mul] at hentry
    have hzero : (star U * ρ * V) i j = 0 := by
      rw [Matrix.mul_assoc, Matrix.mul_apply]
      apply Finset.sum_eq_zero
      intro a _
      have : (ρ * V) a j = 0 := by
        have := congrFun hρv a
        simp only [Matrix.mulVec, dotProduct, hv, Pi.zero_apply] at this
        rw [Matrix.mul_apply]; exact this
      rw [this, mul_zero]
    rw [hzero] at hentry
    have hWij : W i j ≠ 0 := by
      intro h; apply hwij; simp [hw, h]
    have := (mul_eq_zero.mp hentry.symm).resolve_right hWij
    exact_mod_cast this
  -- traces
  have hT1 : (cfc (fun x : ℝ => x * Real.log x) ρ).trace.re = ∑ i, lam i * Real.log (lam i) := by
    rw [hcfcρ, trace_conj _ _ hUU, trace_diagonal, Complex.re_sum]
    simp
  have hT2 : (ρ * cfc Real.log σ).trace.re = ∑ i, ∑ j, w i j * (lam i * Real.log (mu j)) := by
    have hprod : ρ * cfc Real.log σ = U * (diagonal (fun i => ((lam i : ℝ) : ℂ)) * W *
        diagonal (fun j => ((Real.log (mu j) : ℝ) : ℂ)) * star W) * star U := by
      rw [hρeq, hcfcσ, hW, star_mul, star_star]
      simp only [Matrix.mul_assoc, hUU', Matrix.mul_one]
    rw [hprod, trace_conj _ _ hUU, trace_diag_conj, Complex.re_sum]
    refine Finset.sum_congr rfl (fun i _ => ?_)
    rw [Complex.re_sum]
    refine Finset.sum_congr rfl (fun j _ => ?_)
    simp only [hw, RCLike.star_def, Complex.mul_re, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im,
      Complex.conj_re, Complex.conj_im, Complex.normSq_apply]
    ring
  have hsum_lam : ∑ i, lam i = ∑ j, mu j := by
    have h1 := hρh.trace_eq_sum_eigenvalues
    have h2 := hσh.trace_eq_sum_eigenvalues
    rw [htr, h2] at h1
    have := congrArg Complex.re h1
    simpa [Complex.re_sum] using this.symm
  have hlam0 : ∀ i, 0 ≤ lam i := hρ.eigenvalues_nonneg
  have hmu0 : ∀ j, 0 ≤ mu j := hσ.eigenvalues_nonneg
  rw [Matrix.trace_sub, Complex.sub_re, hT1, hT2]
  -- rewrite the first sum with the row sums of `w`
  have hfirst : ∑ i, lam i * Real.log (lam i) = ∑ i, ∑ j, w i j * (lam i * Real.log (lam i)) := by
    refine Finset.sum_congr rfl (fun i _ => ?_)
    rw [← Finset.sum_mul, hrow i, one_mul]
  have hkey : ∑ i, ∑ j, w i j * (lam i - mu j) ≤
      ∑ i, ∑ j, w i j * (lam i * Real.log (lam i)) - ∑ i, ∑ j, w i j * (lam i * Real.log (mu j)) := by
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_le_sum (fun i _ => ?_)
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_le_sum (fun j _ => ?_)
    rw [← mul_sub]
    by_cases hwij : w i j = 0
    · rw [hwij]; simp
    · apply mul_le_mul_of_nonneg_left _ (hw0 i j)
      exact scalar_klein _ _ (hlam0 i) (hmu0 j) (fun h => hsupp i j h hwij)
  have hzero : ∑ i, ∑ j, w i j * (lam i - mu j) = 0 := by
    simp only [mul_sub, Finset.sum_sub_distrib]
    rw [show ∑ i, ∑ j, w i j * lam i = ∑ i, lam i by
      refine Finset.sum_congr rfl (fun i _ => ?_); rw [← Finset.sum_mul, hrow i, one_mul]]
    rw [Finset.sum_comm (f := fun i j => w i j * mu j)]
    rw [show ∑ j, ∑ i, w i j * mu j = ∑ j, mu j by
      refine Finset.sum_congr rfl (fun j _ => ?_); rw [← Finset.sum_mul, hcol j, one_mul]]
    rw [hsum_lam, sub_self]
  rw [hfirst]
  linarith

end KL

open P31 in
theorem ensemble_facts {L d : Type} [Fintype L] [Fintype d] [DecidableEq d] (ρ : L → Matrix d d ℂ)
    (hρ : ∀ x, WildeQIT.IsDensityOperator (ρ x)) (q : L → ℝ) (hq0 : ∀ x, 0 ≤ q x)
    (hq1 : ∑ x, q x = 1) (n : ℕ) :
    (ensembleState q ρ n).PosSemidef ∧ (ensembleState q ρ n).trace = 1 := by
  classical
  have hR : ∀ x, (tensorPow (ρ x) n).PosSemidef := fun x =>
    tprod_posSemidef _ (fun _ => (hρ x).1)
  have hRtr : ∀ x, (tensorPow (ρ x) n).trace = 1 := fun x => by
    rw [tensorPow_eq_tprod, trace_tprod]; simp [(hρ x).2]
  refine ⟨?_, ?_⟩
  · unfold ensembleState
    exact posSemidef_finset_sum' _ _ (fun x _ => (hR x).smul (Complex.zero_le_real.mpr (hq0 x)))
  · unfold ensembleState
    rw [Matrix.trace_sum]
    simp_rw [Matrix.trace_smul, hRtr, smul_eq_mul, mul_one]
    rw [← Complex.ofReal_sum, hq1, Complex.ofReal_one]

theorem relEnt_toReal_nonneg {L d : Type} [Fintype L] [Fintype d] [DecidableEq d] (ρ : L → Matrix d d ℂ)
    (hρ : ∀ x, WildeQIT.IsDensityOperator (ρ x)) (q p : L → ℝ) (hq0 : ∀ x, 0 ≤ q x)
    (hq1 : ∑ x, q x = 1) (hp0 : ∀ x, 0 ≤ p x) (hp1 : ∑ x, p x = 1) (n : ℕ) :
    0 ≤ (relativeEntropy (ensembleState q ρ n) (ensembleState p ρ n)).toReal := by
  classical
  obtain ⟨hQ, hQt⟩ := ensemble_facts ρ hρ q hq0 hq1 n
  obtain ⟨hP, hPt⟩ := ensemble_facts ρ hρ p hp0 hp1 n
  unfold relativeEntropy
  split_ifs with hs
  · rw [EReal.toReal_coe]
    exact KL.klein _ _ hQ hP (by rw [hQt, hPt]) hs
  · simp

theorem solution {L d : Type} [Fintype L] [Fintype d] [DecidableEq d] (ρ : L → Matrix d d ℂ)
    (hρ : ∀ x, WildeQIT.IsDensityOperator (ρ x)) (A : Matrix d d ℂ) (hA : QAlgorithms.IsEffect A)
    (q p : L → ℝ) (hq0 : ∀ x, 0 ≤ q x) (hq1 : ∑ x, q x = 1) (hp0 : ∀ x, 0 ≤ p x)
    (hp1 : ∑ x, p x = 1) (hsupp : ∀ x, p x = 0 → q x = 0) (k T : ℕ) (hk : 1 ≤ k) (hT : 1 ≤ T) :
    (T : ℝ)⁻¹ * ∑ t ∈ Finset.Ico T (2 * T), ∑ x, q x * Delta p ρ A (k * t) k x ≤
      (labelRelEntropy q p + Real.log 2) / (T : ℝ) := by
  classical
  have hTpos : (0 : ℝ) < T := by exact_mod_cast hT
  set D : ℕ → ℝ := fun n => (relativeEntropy (ensembleState q ρ n) (ensembleState p ρ n)).toReal with hD
  set g : ℕ → ℝ := fun t => Real.log ((k : ℝ) * t + 1) with hg
  -- Lemma 4.10 for each round
  have hstep : ∀ t ∈ Finset.Ico T (2 * T), ∑ x, q x * Delta p ρ A (k * t) k x ≤
      (D (k * (t + 1)) - D (k * t)) + (g (t + 1) - g t) := by
    intro t ht
    have ht1 : 1 ≤ t := le_trans hT (Finset.mem_Ico.mp ht).1
    have hs : 1 ≤ k * t := Nat.one_le_iff_ne_zero.mpr (by
      intro h; rcases Nat.mul_eq_zero.mp h with h | h <;> omega)
    have h := PrettyGoodShadow.lemma_4_10 ρ hρ A hA q p hq0 hq1 hp0 hp1 hsupp (k * t) k hs hk
    have hkt : k * t + k = k * (t + 1) := by ring
    rw [hkt] at h
    have hlog : Real.log ((((k * t : ℕ) : ℝ) + k + 1) / (((k * t : ℕ) : ℝ) + 1)) = g (t + 1) - g t := by
      simp only [hg]
      push_cast
      rw [Real.log_div (by positivity) (by positivity)]
      congr 2
      ring
    rw [hlog] at h
    exact h
  -- telescoping
  have htel : ∀ f : ℕ → ℝ, ∑ t ∈ Finset.Ico T (2 * T), (f (t + 1) - f t) = f (2 * T) - f T := by
    intro f
    rw [Finset.sum_Ico_eq_sum_range]
    have := Finset.sum_range_sub (fun i => f (T + i)) (2 * T - T)
    rw [show 2 * T - T = T by omega] at this ⊢
    rw [show T + T = 2 * T by ring, add_zero] at this
    rw [← this]
    refine Finset.sum_congr rfl (fun i _ => ?_)
    rw [show T + (i + 1) = T + i + 1 by ring]
  have hsum : ∑ t ∈ Finset.Ico T (2 * T), ∑ x, q x * Delta p ρ A (k * t) k x ≤
      (D (k * (2 * T)) - D (k * T)) + (g (2 * T) - g T) := by
    calc ∑ t ∈ Finset.Ico T (2 * T), ∑ x, q x * Delta p ρ A (k * t) k x
        ≤ ∑ t ∈ Finset.Ico T (2 * T), ((D (k * (t + 1)) - D (k * t)) + (g (t + 1) - g t)) :=
          Finset.sum_le_sum hstep
      _ = (D (k * (2 * T)) - D (k * T)) + (g (2 * T) - g T) := by
          rw [Finset.sum_add_distrib, htel (fun t => D (k * t)), htel g]
  -- the endpoint bounds
  have hDtop : D (k * (2 * T)) ≤ labelRelEntropy q p := by
    have h := PrettyGoodShadow.data_processing_label ρ hρ q p hq0 hq1 hp0 hp1 hsupp (k * (2 * T))
    have hbot : relativeEntropy (ensembleState q ρ (k * (2 * T))) (ensembleState p ρ (k * (2 * T))) ≠ ⊥ := by
      unfold relativeEntropy; split_ifs
      · exact EReal.coe_ne_bot _
      · simp
    have := EReal.toReal_le_toReal h hbot (EReal.coe_ne_top _)
    rwa [EReal.toReal_coe] at this
  have hDbot : 0 ≤ D (k * T) := relEnt_toReal_nonneg ρ hρ q p hq0 hq1 hp0 hp1 _
  have hg2 : g (2 * T) - g T ≤ Real.log 2 := by
    simp only [hg]
    have h1 : (0 : ℝ) < k * T + 1 := by positivity
    rw [← Real.log_div (by positivity) h1.ne']
    apply Real.log_le_log (by positivity)
    rw [div_le_iff₀ h1]
    push_cast
    nlinarith
  rw [div_eq_inv_mul]
  apply mul_le_mul_of_nonneg_left _ (inv_nonneg.mpr hTpos.le)
  linarith
