-- Prove2me | Theorems.hex_03.hex_30.Thm_GlobalTheory_Core_Rk_five_le_half_kfk
-- name    : GlobalTheory.Core.Rk.five_le_half_kfk
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-28T22:35:56.967309+00:00
-- url     : https://prove2.me/theorems/03301bbb-2c2f-54cb-90dc-883c8ba6a19b
-- title:
--   Rk: five le half kfk
-- statement:
--   The Rk construction uses the five le half kfk property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DecoratedLatticeProofs/FiveLeHalfKfk.lean#L19-L37
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DecoratedLatticeProofs/FiveLeHalfKfk.lean#L19-L37

import Mathlib
import Definitions.hex_6c.hex_a3.Def_Development_AbelianVarietyTheory_Definitions_LatticeFrames_KerInclOn
import Definitions.hex_c8.hex_4a.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_FiveLeHalfKfk
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.MainNotions.S GlobalTheory.Core.Rk
open scoped InnerProductSpace
open GlobalTheory GlobalTheory.Core GlobalTheory.Core.Rk

theorem GlobalTheory.Core.Rk.five_le_half_kfk (D : D7) : 5 ≤ kfk D / 2 := by sorry
