-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.Ar.Giv.conv_tail_enorm
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-29T09:50:32.481288+00:00
-- url     : https://prove2.me/submissions/370e9e44-f527-4ef4-89f9-d36b81a3893a

import Mathlib
import Definitions.hex_bd.hex_4f.Def_ReciprocityTheory_AnalyticForms_LeviForms_IsRegFamilyInhabitStatement
import Definitions.hex_fb.hex_a6.Def_ReciprocityTheory_AnalyticForms_LeviForms_ConvExpandStatement
import Definitions.hex_3c.hex_fa.Def_ReciprocityTheory_AnalyticForms_LeviForms_TailCut
import Definitions.hex_43.hex_ea.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_CompactPartIntegralsTendsto
import Definitions.hex_b1.hex_56.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_LocDensAddOfFunContinuousOn
import Definitions.hex_07.hex_ca.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_IsCompactRWSublevel
import Definitions.hex_85.hex_dc.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_MaMeasureEqOfConst
import Definitions.hex_a7.hex_04.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_TailBoundStatementHolds
import Definitions.hex_bb.hex_90.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_MixedEnergyRegularizationBoundStatement
import Definitions.hex_e8.hex_a1.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_ConvergenceStatementHolds
import Theorems.hex_46.hex_2d.Thm_ReciprocityTheory_AnForm_M_ima_apply
import Theorems.hex_6b.hex_e7.Thm_ReciprocityTheory_AnForm_M_rea_apply
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] ReciprocityTheory.AnForm.M.ima_apply
attribute [local simp] ReciprocityTheory.AnForm.M.rea_apply



set_option autoImplicit false
open MeasureTheory Metric Filter Topology ReciprocityTheory.AnForm ReciprocityTheory.AnForm.M ReciprocityTheory.AnForm.P ReciprocityTheory.AnForm.M.FinHolAtlas
open scoped ContDiff
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Giv
namespace GlobalTheory.CompanionTheory.Ar.Giv
theorem _root_.solution : ∀ {X : Type} [MeasurableSpace X] (ν : Measure X) (B : Set X) (r f : X → ℝ) (c R M : ℝ), MeasurableSet (Bᶜ ∩ {y | R ≤ r y}) → ν B = 0 → (∀ y ∉ B, |f y| ≤ c * Real.log (r y)) → (∀ y ∉ B, 0 ≤ Real.log (r y)) → ∫⁻ y in Bᶜ ∩ {y | R ≤ r y}, ENNReal.ofReal (Real.log (r y)) ∂ν ≤ ENNReal.ofReal M → ∫⁻ y in {y | y ∉ B ∧ r y ≤ R}ᶜ, ‖f y‖ₑ ∂ν ≤ ENNReal.ofReal (|c| * M) := by
  intro X _ ν B r f c R M hSm hB hf hl hM
  have hsub : {y | y ∉ B ∧ r y ≤ R}ᶜ ⊆ B ∪ (Bᶜ ∩ {y | R ≤ r y}) := by
    intro y hy
    by_cases hyB : y ∈ B
    · exact Or.inl hyB
    · refine Or.inr ⟨hyB, ?_⟩
      simp only [Set.mem_compl_iff, Set.mem_setOf_eq, not_and, not_le] at hy
      exact (hy hyB).le
  calc ∫⁻ y in {y | y ∉ B ∧ r y ≤ R}ᶜ, ‖f y‖ₑ ∂ν
      ≤ ∫⁻ y in B ∪ (Bᶜ ∩ {y | R ≤ r y}), ‖f y‖ₑ ∂ν := lintegral_mono_set hsub
    _ ≤ ∫⁻ y in B, ‖f y‖ₑ ∂ν + ∫⁻ y in Bᶜ ∩ {y | R ≤ r y}, ‖f y‖ₑ ∂ν := lintegral_union_le _ _ _
    _ = ∫⁻ y in Bᶜ ∩ {y | R ≤ r y}, ‖f y‖ₑ ∂ν := by
        rw [Measure.restrict_eq_zero.2 hB, lintegral_zero_measure, zero_add]
    _ ≤ ∫⁻ y in Bᶜ ∩ {y | R ≤ r y}, ENNReal.ofReal |c| * ENNReal.ofReal (Real.log (r y)) ∂ν := by
        refine setLIntegral_mono' hSm fun y hy => ?_
        rw [Real.enorm_eq_ofReal_abs, ← ENNReal.ofReal_mul (abs_nonneg c)]
        exact ENNReal.ofReal_le_ofReal ((hf y hy.1).trans
          (mul_le_mul_of_nonneg_right (le_abs_self c) (hl y hy.1)))
    _ = ENNReal.ofReal |c| * ∫⁻ y in Bᶜ ∩ {y | R ≤ r y}, ENNReal.ofReal (Real.log (r y)) ∂ν :=
        lintegral_const_mul' _ _ ENNReal.ofReal_ne_top
    _ ≤ ENNReal.ofReal |c| * ENNReal.ofReal M := by gcongr
    _ = ENNReal.ofReal (|c| * M) := (ENNReal.ofReal_mul (abs_nonneg c)).symm
end GlobalTheory.CompanionTheory.Ar.Giv
