-- Prove2me | Theorems.hex_2a.hex_79.Thm_GlobalTheory_PoincareGrowth_logChain
-- name    : GlobalTheory.PoincareGrowth.logChain
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-27T11:14:54.645855+00:00
-- url     : https://prove2.me/theorems/2a790d04-04b9-4c15-960d-c781611cdd30
-- title:
--   Poincare Growth: log Chain
-- statement:
--   The Poincare Growth construction uses the log Chain property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/PoincareFormTwoSidedBound.lean#L45-L61
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/PoincareFormTwoSidedBound.lean#L45-L61

import Mathlib
import Definitions.hex_56.hex_77.Def_Development_AbelianVarietyTheory_BlockTheory_DivisorBase_ModelDdcForms
import Definitions.hex_6d.hex_50.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LeviFormLogPotentialFormulaStatement
import Definitions.hex_b7.hex_ba.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_BoundaryPotentialSmoothOffDivisorStatement
import Definitions.hex_d9.hex_92.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PoincareFormTwoSidedBound
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open ReciprocityTheory.AnForm ReciprocityTheory.AnForm.M GlobalTheory.IndefiniteRowSideFullHecke.ModelDdcForms MeasureTheory
open scoped ContDiff Topology
open GlobalTheory GlobalTheory.PoincareGrowth
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]

theorem GlobalTheory.PoincareGrowth.logChain {n : ℕ} (G : (Fin n → ℂ) → ℝ) (z w : Fin n → ℂ) (hG : ContDiffAt ℝ 2 G z)
    (hpos : 0 < G z) :
    1 / Real.pi * levi (fun y => Real.log (G y)) z w =
      1 / Real.pi * levi G z w / G z -
        1 / Real.pi * ((fderiv ℝ G z w ^ 2 + fderiv ℝ G z (Complex.I • w) ^ 2) / 4) / G z ^ 2 := by sorry
