-- Prove2me | Theorems.hex_1b.hex_b4.Thm_GlobalTheory_HoweR_mat_eq_sum_eab
-- name    : GlobalTheory.HoweR.mat_eq_sum_eab
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-04T02:54:14.878799+00:00
-- url     : https://prove2.me/theorems/1bb4d21d-9f21-598a-8111-6c35728f70a1
-- title:
--   Howe R: mat eq sum eab
-- statement:
--   The Howe R construction uses the mat eq sum eab property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/SameBlockIffIsLeft.lean#L14-L17
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/SameBlockIffIsLeft.lean#L14-L17

import Definitions.hex_b6.hex_b0.Def_Development_AbelianVarietyTheory_Definitions_Divisors_ActAtApply
import Definitions.hex_53.hex_7b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SameBlockIffIsLeft
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped TensorProduct
open Formalism.BasicNotions.TH GlobalTheory.FockAlg GlobalTheory.RealLift GlobalTheory.HoweR
open GlobalTheory GlobalTheory.HoweR

theorem GlobalTheory.HoweR.mat_eq_sum_eab {p q : ℕ} (X : Mat p q) : X = ∑ a, ∑ b, X a b • Eab a b := by sorry
