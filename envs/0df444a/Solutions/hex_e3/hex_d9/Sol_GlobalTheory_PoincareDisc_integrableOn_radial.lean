-- Prove2me | solution 1 for GlobalTheory.PoincareDisc.integrableOn_radial
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-27T11:24:17.44247+00:00
-- url     : https://prove2.me/submissions/a5827336-cc50-4e00-b673-7b7f74295e79

import Mathlib
import Definitions.hex_56.hex_77.Def_Development_AbelianVarietyTheory_BlockTheory_DivisorBase_ModelDdcForms
import Definitions.hex_8f.hex_63.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LogSingularIntegrableDisc

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open ReciprocityTheory.AnForm ReciprocityTheory.AnForm.M GlobalTheory.IndefiniteRowSideFullHecke.ModelDdcForms MeasureTheory
open scoped ContDiff
open GlobalTheory GlobalTheory.PoincareDisc
open Real Set Filter Topology
open scoped ENNReal
namespace GlobalTheory.PoincareDisc
theorem _root_.solution {r : ℝ} (hr0 : 0 < r) (hr1 : r < 1) :
    IntegrableOn (fun s : ℝ => 1 / (s * Real.log s ^ 2)) (Ioc 0 r) := by
  have hcont : ContinuousOn (fun s : ℝ => -(Real.log s)⁻¹) (Icc 0 r) := by
    intro x hx
    rcases eq_or_lt_of_le hx.1 with h | h
    · subst h
      apply ContinuousAt.continuousWithinAt
      rw [← continuousWithinAt_compl_self, ContinuousWithinAt]
      simp only [Real.log_zero, inv_zero, neg_zero]
      simpa using (Real.tendsto_log_nhdsNE_zero.inv_tendsto_atBot).neg
    · apply ContinuousAt.continuousWithinAt
      have hne : Real.log x ≠ 0 := by
        have := Real.log_neg h (lt_of_le_of_lt hx.2 hr1)
        exact this.ne
      exact ((Real.continuousAt_log h.ne').inv₀ hne).neg
  have hderiv : ∀ x ∈ Ioo (0 : ℝ) r, HasDerivAt (fun s : ℝ => -(Real.log s)⁻¹)
      (1 / (x * Real.log x ^ 2)) x := by
    intro x hx
    have hne : Real.log x ≠ 0 := (Real.log_neg hx.1 (hx.2.trans hr1)).ne
    have h := ((Real.hasDerivAt_log hx.1.ne').inv hne).neg
    refine h.congr_deriv ?_
    field_simp
  have hpos : ∀ x ∈ Ioo (0 : ℝ) r, 0 ≤ 1 / (x * Real.log x ^ 2) := by
    intro x hx
    have := hx.1
    positivity
  exact intervalIntegral.integrableOn_deriv_of_nonneg hcont hderiv hpos
end GlobalTheory.PoincareDisc
