-- Prove2me | solution 1 for P2M_GroundTheory_Heights__Heights_Targets_CurveSectionQuotientFinite_exists_nat_mul_mem_span_101d16f2b263
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-05T22:30:43.542399+00:00
-- url     : https://prove2.me/submissions/db350452-4c96-4c26-bfbd-ed9ddff07f1d

import Mathlib
import Definitions.hex_6e.hex_2d.Def_GroundTheory_HeightsAndTheta_Heights_OrbitLimits_StatementsCurveVertIndexSteps
import Definitions.hex_47.hex_5f.Def_GroundTheory_HeightsAndTheta_Heights_OrbitLimits_CurveCountObjects
import Definitions.hex_e4.hex_84.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_PLiftBirationalAmple
import Definitions.hex_44.hex_4f.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_PSectionLatticeFinite
import Definitions.hex_e5.hex_b4.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_AssemblyBase
import Definitions.hex_65.hex_bf.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_PSectionBounded
import Definitions.hex_e2.hex_06.Def_GroundTheory_HeightsAndTheta_Heights_HeightKernels_PCoordConeArithVar
import Definitions.hex_e9.hex_00.Def_GroundTheory_HeightsAndTheta_Heights_HeightKernels_PCurveCharts
import Definitions.hex_89.hex_54.Def_GroundTheory_HeightsAndTheta_Heights_HodgeLowerBound_PFnFieldTrdeg
import Definitions.hex_fb.hex_46.Def_GroundTheory_HeightsAndTheta_Heights_OrbitLimits_PCurveSectionQuotFinite
import Theorems.hex_f5.hex_88.Thm_P2M_GroundTheory_Heights__Heights_CurveAffineCharts_exists_nat_mul_mem_adjoin_e048a425d326
import Theorems.hex_e2.hex_07.Thm_P2M_GroundTheory_Heights__Heights_Targets_CurveSectionQuotientFinite_charZero_731492a89249
import Theorems.hex_8a.hex_f4.Thm_P2M_GroundTheory_Heights__Heights_Targets_CurveSectionQuotientFinite_div_mem_ratioField_74ee2f12bd9e
import Theorems.hex_c3.hex_bf.Thm_P2M_GroundTheory_Heights__Heights_Targets_CurveSectionQuotientFinite_isAlgebraic_of_mem_799ab91f19d4
import Theorems.hex_4e.hex_f0.Thm_P2M_GroundTheory_Heights__Heights_mem_curveRing_46da28e9018f
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
set_option autoImplicit false
set_option maxSynthPendingDepth 1

section
set_option maxSynthPendingDepth 1
namespace GroundTheory.Heights₂.Heights.Targets
open MvPolynomial ReciprocityTheory.ChartRestriction.G.Geo GroundTheory.Heights₂.Heights.CoordinateConeArithVar
noncomputable section
namespace CurveSectionQuotientFinite
variable {K : Type} [Fintype K] {ι : K → Type} [∀ k, Fintype (ι k)] {Ω : Type} [Field Ω]
theorem exists_nat_mul_mem_chartRingZ [CharZero Ω] (y : (Σ k, ι k) → Ω) (hP : IsArithVar (mCoordIdeal y) 1)
    (c : ∀ k, ι k) (hc : ∀ k, y ⟨k, c k⟩ ≠ 0) {q : Ω} (hq : q ∈ ratioField y c) :
    ∃ n : ℕ, n ≠ 0 ∧ (n : Ω) * q ∈ chartRingZ y c := by
  have hq' : q ∈ Algebra.adjoin ℚ (coneRatios y c) := by
    rw [← IntermediateField.adjoin_toSubalgebra_of_isAlgebraic
      (fun x hx => isAlgebraic_of_mem y hP c hc (IntermediateField.subset_adjoin _ _ hx))]
    exact hq
  exact CurveAffineCharts.exists_nat_mul_mem_adjoin hq'
end CurveSectionQuotientFinite
end
end GroundTheory.Heights₂.Heights.Targets
end
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
open GroundTheory GroundTheory.Heights₂ GroundTheory.Heights₂.Heights GroundTheory.Heights₂.Heights.Targets
open MvPolynomial ReciprocityTheory.ChartRestriction.G.Geo GroundTheory.Heights₂.Heights.CoordinateConeArithVar
noncomputable section
open GroundTheory.Heights₂.Heights.Targets.CurveSectionQuotientFinite
variable {K : Type} [Fintype K] {ι : K → Type} [∀ k, Fintype (ι k)] {Ω : Type} [Field Ω]
theorem solution (y : (Σ k, ι k) → Ω) (hP : IsArithVar (mCoordIdeal y) 1) {a : K → ℤ}
    {m x : Ω} (hm : m ∈ chartLat y a 1) (hx : x ∈ chartLat y a 1) (hx0 : x ≠ 0) :
    ∃ n : ℕ, n ≠ 0 ∧ (n : Ω) * m ∈ Submodule.span (curveRing y) {x} := by
  classical
  have := charZero y hP.2.2.1
  have key : ∀ c : ∀ k, ι k, ∃ n : ℕ, n ≠ 0 ∧
      ((∀ k, y ⟨k, c k⟩ ≠ 0) → (n : Ω) * (m / x) ∈ chartRingZ y c) := by
    intro c
    by_cases hc : ∀ k, y ⟨k, c k⟩ ≠ 0
    · obtain ⟨n, hn, h⟩ := exists_nat_mul_mem_chartRingZ y hP c hc (div_mem_ratioField y a c hc hm hx)
      exact ⟨n, hn, fun _ => h⟩
    · exact ⟨1, one_ne_zero, fun h => (hc h).elim⟩
  choose N hN0 hN using key
  have hb : ((∏ c, N c : ℕ) : Ω) * (m / x) ∈ curveRing y := by
    rw [mem_curveRing]
    intro c hc
    have e : ((∏ c', N c' : ℕ) : Ω) * (m / x) =
        ((∏ c' ∈ Finset.univ.erase c, N c' : ℕ) : Ω) * ((N c : Ω) * (m / x)) := by
      rw [← Finset.mul_prod_erase Finset.univ N (Finset.mem_univ c)]
      push_cast; ring
    rw [e]
    exact mul_mem (natCast_mem _ _) (hN c hc)
  refine ⟨∏ c, N c, Finset.prod_ne_zero_iff.mpr fun c _ => hN0 c,
    Submodule.mem_span_singleton.mpr ⟨⟨_, hb⟩, ?_⟩⟩
  rw [Subring.smul_def, smul_eq_mul]
  field_simp
