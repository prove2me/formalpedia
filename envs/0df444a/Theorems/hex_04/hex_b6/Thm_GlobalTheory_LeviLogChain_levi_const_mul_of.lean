-- Prove2me | Theorems.hex_04.hex_b6.Thm_GlobalTheory_LeviLogChain_levi_const_mul_of
-- name    : GlobalTheory.LeviLogChain.levi_const_mul_of
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-27T10:22:06.113075+00:00
-- url     : https://prove2.me/theorems/04b64791-fd28-4645-9c9f-c136a4d7f6d1
-- title:
--   Levi Log Chain: levi const mul of
-- statement:
--   The Levi Log Chain construction uses the levi const mul of property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/LeviFormLogPotentialFormula.lean#L28-L38
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/LeviFormLogPotentialFormula.lean#L28-L38

import Mathlib
import Definitions.hex_56.hex_77.Def_Development_AbelianVarietyTheory_BlockTheory_DivisorBase_ModelDdcForms
import Definitions.hex_d1.hex_ef.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LeviFormLogPotentialFormula
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open ReciprocityTheory.AnForm ReciprocityTheory.AnForm.M GlobalTheory.IndefiniteRowSideFullHecke.ModelDdcForms MeasureTheory Filter Topology
open scoped ContDiff
noncomputable section
open GlobalTheory GlobalTheory.LeviLogChain
variable {e : ℕ}

theorem GlobalTheory.LeviLogChain.levi_const_mul_of {f : (Fin e → ℂ) → ℝ} {z : Fin e → ℂ} (c : ℝ) (hf : ContDiffAt ℝ 2 f z)
    (w : Fin e → ℂ) : levi (fun x => c * f x) z w = c * levi f z w := by sorry
