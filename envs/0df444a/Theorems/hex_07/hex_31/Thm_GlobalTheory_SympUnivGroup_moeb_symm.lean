-- Prove2me | Theorems.hex_07.hex_31.Thm_GlobalTheory_SympUnivGroup_moeb_symm
-- name    : GlobalTheory.SympUnivGroup.moeb_symm
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-27T11:24:55.354528+00:00
-- url     : https://prove2.me/theorems/073118d0-0492-5a6c-9122-62c778c7f16e
-- title:
--   Symp Univ Group: moeb symm
-- statement:
--   The Symp Univ Group construction uses the moeb symm property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/SiegelActionIsMulAction.lean#L159-L181
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/SiegelActionIsMulAction.lean#L159-L181

import Mathlib
import Definitions.hex_43.hex_d6.Def_Development_AbelianVarietyTheory_BlockTheory_DivisorBase_SiegelReframe
import Definitions.hex_c5.hex_54.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ImportsMoreLast
import Definitions.hex_b2.hex_ab.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MapOfRealAdd
import Definitions.hex_05.hex_bd.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ImportsFurtherAlt
import Definitions.hex_31.hex_4d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MapOfRealOne
import Definitions.hex_cb.hex_2e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SiegelActionIsMulAction
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix MeasureTheory GlobalTheory.IndefiniteRowSideFullHecke.SiegelReframe
open scoped Real ContDiff
open GlobalTheory GlobalTheory.SympUnivGroup
variable {g : ℕ}

theorem GlobalTheory.SympUnivGroup.moeb_symm (γ : Sp g) {τ : Matrix (Fin g) (Fin g) ℂ} (hτ : τ.IsSymm)
    (hd : (den γ τ).det ≠ 0) : (moeb γ τ).IsSymm := by sorry
