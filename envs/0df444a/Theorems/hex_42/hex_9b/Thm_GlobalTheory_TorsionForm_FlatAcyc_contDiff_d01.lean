-- Prove2me | Theorems.hex_42.hex_9b.Thm_GlobalTheory_TorsionForm_FlatAcyc_contDiff_d01
-- name    : GlobalTheory.TorsionForm.FlatAcyc.contDiff_d01
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-27T11:33:41.69191+00:00
-- url     : https://prove2.me/theorems/429bc34c-2773-4c1b-a3d5-2e80bd6bc0a9
-- title:
--   Flat Acyc: cont Diff d01
-- statement:
--   The Flat Acyc construction uses the cont Diff d01 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/WedgeContrSelfApply.lean#L27-L29
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/WedgeContrSelfApply.lean#L27-L29

import Mathlib
import Definitions.hex_9c.hex_e0.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DbarEqZeroOfHolomorphic
import Definitions.hex_30.hex_3b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_WedgeContrSelfApply
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open Matrix GlobalTheory.IndefiniteRowSideFullHecke.SiegelReframe GlobalTheory.TorsionForm GlobalTheory.TorsionForm.FlatAcyc
open scoped Real ContDiff
open GlobalTheory GlobalTheory.TorsionForm GlobalTheory.TorsionForm.FlatAcyc
variable {g : ℕ} {W : Type} [NormedAddCommGroup W] [NormedSpace ℝ W] [Module ℂ W]
  [SMulCommClass ℝ ℂ W] [ContinuousConstSMul ℂ W]

theorem GlobalTheory.TorsionForm.FlatAcyc.contDiff_d01 {F : (Fin g → ℂ) → W} (hF : ContDiff ℝ 2 F) (v : Fin g → ℂ) :
    ContDiff ℝ 1 (fun z => d01 F z v) := by sorry
