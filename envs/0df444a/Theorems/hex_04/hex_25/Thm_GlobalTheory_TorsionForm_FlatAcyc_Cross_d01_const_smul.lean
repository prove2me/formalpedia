-- Prove2me | Theorems.hex_04.hex_25.Thm_GlobalTheory_TorsionForm_FlatAcyc_Cross_d01_const_smul
-- name    : GlobalTheory.TorsionForm.FlatAcyc.Cross.d01_const_smul
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-27T11:33:27.792786+00:00
-- url     : https://prove2.me/theorems/04256be3-654c-411f-84a5-9e26fd2cf44e
-- title:
--   Cross: d01 const smul
-- statement:
--   The Cross construction uses the d01 const smul property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/MixedDbarPartialCommutation.lean#L18-L22
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/MixedDbarPartialCommutation.lean#L18-L22

import Mathlib
import Definitions.hex_9c.hex_e0.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DbarEqZeroOfHolomorphic
import Definitions.hex_30.hex_3b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_WedgeContrSelfApply
import Definitions.hex_c6.hex_25.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MixedDbarPartialCommutation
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
open GlobalTheory GlobalTheory.TorsionForm GlobalTheory.TorsionForm.FlatAcyc GlobalTheory.TorsionForm.FlatAcyc.Cross

theorem GlobalTheory.TorsionForm.FlatAcyc.Cross.d01_const_smul {g m : ℕ} (c : ℂ) {F : (Fin g → ℂ) → Ext m} {z : Fin g → ℂ}
    (hF : DifferentiableAt ℝ F z) (v : Fin g → ℂ) :
    d01 (fun z' => c • F z') z v = c • d01 F z v := by sorry
