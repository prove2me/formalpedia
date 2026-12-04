-- Prove2me | Theorems.hex_1a.hex_bc.Thm_UpperTheory_altChain_of_permSplit
-- name    : UpperTheory.altChain_of_permSplit
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-12-04T13:10:57.14074+00:00
-- url     : https://prove2.me/theorems/1abc93b8-9361-5aac-8748-9c8d861da34e
-- title:
--   Upper Theory: alt Chain of perm Split
-- statement:
--   The Upper Theory construction uses the alt Chain of perm Split property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/BuildingsResidueChars/AltChainOfPermSplit.lean#L5-L46
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/BuildingsResidueChars/AltChainOfPermSplit.lean#L5-L46

import Definitions.hex_6a.hex_ec.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_AutomorphicForms_TupleActions_InstMulActionTup
import Definitions.hex_e8.hex_03.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_BuildingsResidueChars_AltChainOfPermSplit
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory

theorem UpperTheory.altChain_of_permSplit :
    UpperTheory.V.Af.BA.PermSplit → UpperTheory.V.Af.BA.AltChain := by sorry
