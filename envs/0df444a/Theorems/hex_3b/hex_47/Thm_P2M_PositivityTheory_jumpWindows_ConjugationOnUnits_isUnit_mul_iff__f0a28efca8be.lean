-- Prove2me | Theorems.hex_3b.hex_47.Thm_P2M_PositivityTheory_jumpWindows_ConjugationOnUnits_isUnit_mul_iff__f0a28efca8be
-- name    : P2M_PositivityTheory_jumpWindows_ConjugationOnUnits_isUnit_mul_iff__f0a28efca8be
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-29T04:54:12.311747+00:00
-- url     : https://prove2.me/theorems/3b475b2c-d2b5-5f43-8315-39d7b0962c74
-- title:
--   P2 M Positivity Theory jump Windows Conjugation On Units is Unit mul iff  f0a28efca8be: P2 M Positivity Theory jump Windows Conjugation On Units is Unit mul iff  f0a28efca8be
-- statement:
--   The P2 M Positivity Theory jump Windows Conjugation On Units is Unit mul iff  f0a28efca8be construction uses the P2 M Positivity Theory jump Windows Conjugation On Units is Unit mul iff  f0a28efca8be property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/PublishedTheorems/SmoothVectorEstimates/ConjugationOnUnits.lean#L28-L30
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/PublishedTheorems/SmoothVectorEstimates/ConjugationOnUnits.lean#L28-L30

import Definitions.hex_23.hex_de.Def_Development_WeilBound_CoreStatements_PublishedTheorems_SmoothVectorEstimates_MirabolicColumnBlock
import Definitions.hex_11.hex_4a.Def_Development_WeilBound_CoreStatements_PublishedTheorems_SmoothVectorEstimates_ConjugationOnUnits
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MeasureTheory Matrix GlobalTheory.CuspGeneric Topology
open scoped ContDiff
open PositivityTheory PositivityTheory.jumpWindows PositivityTheory.jumpWindows.ConjugationOnUnits
variable {ι : Type} [Fintype ι] {a : ℕ}

theorem P2M_PositivityTheory_jumpWindows_ConjugationOnUnits_isUnit_mul_iff__f0a28efca8be {A B : Matrix (Fin a) (Fin a) (ι → ℂ)} :
    IsUnit (A * B) ↔ IsUnit A ∧ IsUnit B := by sorry

alias «PositivityTheory».«jumpWindows».«ConjugationOnUnits».«isUnit_mul_iff'» := P2M_PositivityTheory_jumpWindows_ConjugationOnUnits_isUnit_mul_iff__f0a28efca8be
