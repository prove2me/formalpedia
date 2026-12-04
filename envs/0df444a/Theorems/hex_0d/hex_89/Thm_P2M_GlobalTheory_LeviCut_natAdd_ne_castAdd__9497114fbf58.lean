-- Prove2me | Theorems.hex_0d.hex_89.Thm_P2M_GlobalTheory_LeviCut_natAdd_ne_castAdd__9497114fbf58
-- name    : P2M_GlobalTheory_LeviCut_natAdd_ne_castAdd__9497114fbf58
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-04T11:50:11.570358+00:00
-- url     : https://prove2.me/theorems/0d898c91-dfde-5635-8eab-1ec76d970ead
-- title:
--   P2 M Global Theory Levi Cut nat Add ne cast Add  9497114fbf58: P2 M Global Theory Levi Cut nat Add ne cast Add  9497114fbf58
-- statement:
--   The P2 M Global Theory Levi Cut nat Add ne cast Add  9497114fbf58 construction uses the P2 M Global Theory Levi Cut nat Add ne cast Add  9497114fbf58 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/DualWeylRestrictionRowOperators.lean#L43-L44
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/DualWeylRestrictionRowOperators.lean#L43-L44

import Mathlib
import Definitions.hex_c9.hex_1f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_NablaSchur
import Definitions.hex_f1.hex_ff.Def_Formalism_PieriBlockIdeals_PieriColumnMinors_HighestWeightMemWZero
import Definitions.hex_0d.hex_17.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DualWeylRestrictionRowOperators
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MvPolynomial Formalism.GradedWeylDivisibility TensorProduct
noncomputable section
open GlobalTheory GlobalTheory.LeviCut

theorem P2M_GlobalTheory_LeviCut_natAdd_ne_castAdd__9497114fbf58 {p q : ℕ} (b : Fin q) (d : Fin p) : Fin.natAdd p b ≠ Fin.castAdd q d := by sorry

alias «GlobalTheory».«LeviCut».«natAdd_ne_castAdd'» := P2M_GlobalTheory_LeviCut_natAdd_ne_castAdd__9497114fbf58
