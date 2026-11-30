-- Prove2me | solution 1 for LiCriterion.biconditional_rh_li_of_standard_hypotheses
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-27T20:33:13.089001+00:00
-- url     : https://prove2.me/submissions/6fb051cc-8696-4f1d-b00a-d706b00ab92d

import Mathlib.Analysis.SpecialFunctions.Gamma.Deligne
import Mathlib.NumberTheory.LSeries.Nonvanishing
import Definitions.hex_9e.hex_a2.Def_Lc_LiCriterion_GenusOnePairedSumFormula
import Definitions.hex_d7.hex_8b.Def_Lc_LiCriterion_HadamardBridge
import Definitions.hex_07.hex_7c.Def_Lc_LiCriterion_HadamardSummabilityBridge
import Definitions.hex_f9.hex_83.Def_Lc_LiCriterion_RHBridge
import Theorems.hex_8c.hex_9f.Thm_LiCriterion_rh_equiv_mathlib
import Theorems.hex_3f.hex_a5.Thm_LiCriterion_li_criterion_equiv


set_option autoImplicit false
open Complex
open scoped Topology
open LiCriterion
namespace LiCriterion
theorem _root_.solution
    (hgenus : Summable (fun ρ : NontrivialZero => (1 : ℝ) / ‖ρ.val‖ ^ 2))
    (hhad : ∃ a : ℂ, ∀ s : ℂ, riemannXi s = Complex.exp a * xiE1ShiftedProd s) :
    (RiemannHypothesis ↔
      (∀ n : ℕ, 0 ≤ (taylorCoeff riemannXi n).re)) := by
  rw [rh_equiv_mathlib]
  exact li_criterion_equiv hgenus hhad
end LiCriterion
