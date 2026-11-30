-- Prove2me | Theorems.hex_39.hex_35.Thm_GlobalTheory_ResidueRoot_norm_p_lt_one
-- name    : GlobalTheory.ResidueRoot.norm_p_lt_one
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-28T06:51:10.626561+00:00
-- url     : https://prove2.me/theorems/3935f4c0-e743-4c68-a1f2-d249cf0c6da2
-- title:
--   Residue Root: norm p lt one
-- statement:
--   The Residue Root construction uses the norm p lt one property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/ExistsMemWpNormSubLtOne.lean#L23-L27
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/ExistsMemWpNormSubLtOne.lean#L23-L27

import Mathlib
import Definitions.hex_0a.hex_2f.Def_Formalism_SharpRestriction_GlobalSchurBounds_GL3Theta
import Definitions.hex_53.hex_a9.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ExistsPowSubOneNormLtOne
import Definitions.hex_8c.hex_75.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ExistsMemWpNormSubLtOne
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.MainNotions
open GlobalTheory GlobalTheory.ResidueRoot
open Polynomial
variable {p : ℕ} [hp : Fact p.Prime]

theorem GlobalTheory.ResidueRoot.norm_p_lt_one : ‖(p : ℂ_[p])‖ < 1 := by sorry
