-- Prove2me | Theorems.hex_17.hex_9b.Thm_GlobalTheory_BCT_exists_support_of_stTw_ne_zero
-- name    : GlobalTheory.BCT.exists_support_of_stTw_ne_zero
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-04T12:33:37.410252+00:00
-- url     : https://prove2.me/theorems/179b0fa1-ed57-54e3-899d-0c8c8012b646
-- title:
--   BCT: exists support of st Tw ne zero
-- statement:
--   The BCT construction uses the exists support of st Tw ne zero property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsNeZeroOfTwOrbNeZero.lean#L46-L52
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsNeZeroOfTwOrbNeZero.lean#L46-L52

import Mathlib
import Definitions.hex_d3.hex_d6.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_BaseChangeLevelFamilyIff
import Definitions.hex_c1.hex_b9.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ThLInvolutive
import Definitions.hex_d2.hex_9d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsNeZeroOfTwOrbNeZero
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Polynomial Filter
open GlobalTheory.CuspRep GlobalTheory.PRep Formalism.UG Formalism.BasicNotions GlobalTheory.UnitaryBC
open scoped Classical TensorProduct
open GlobalTheory GlobalTheory.BCT

theorem GlobalTheory.BCT.exists_support_of_stTw_ne_zero (E : Type) [Field E] [NumberField E] [IsCMField E] (n : ℕ) (w : Pl E)
    (Q : (w.adicCompletion E)[X]) (φ : GLw n w → ℂ) (h : stTw n w Q φ ≠ 0) :
    ∃ y, φ y ≠ 0 ∧ (nrmL n w y).val.charpoly = Q := by sorry
