-- Prove2me | Theorems.hex_13.hex_62.Thm_UpperTheory_V_Fb_isAdmissible_toModule
-- name    : UpperTheory.V.Fb.isAdmissible_toModule
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-12-19T00:31:53.054426+00:00
-- url     : https://prove2.me/theorems/1362cb30-a85c-55b5-8c89-489755666f14
-- title:
--   Fb: is Admissible to Module
-- statement:
--   The Fb construction uses the is Admissible to Module property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/AutomorphicForms/FoundBridge.lean#L152-L153
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/AutomorphicForms/FoundBridge.lean#L152-L153

import Definitions.hex_39.hex_94.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_AutomorphicForms_SiegelHeights_AutomorphicFormsLeSm
import Definitions.hex_7b.hex_99.Def_GroundTheory_AutomorphicForms_TensorProductTheorem_CuspidalRep
import Definitions.hex_72.hex_f7.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_AutomorphicForms_FoundBridge
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField Matrix GlobalTheory.CuspRep GroundTheory.Automorphic GroundTheory.Automorphic.AutomorphicForm
open UpperTheory UpperTheory.V UpperTheory.V.Fb
attribute [local instance 100] LieRing.ofAssociativeRing
variable (E : Type) [Field E] [NumberField E] [IsTotallyReal E] (a : ℕ)
variable {E a}

theorem UpperTheory.V.Fb.isAdmissible_toModule (π : TR.CuspSub E a) : (toModule π).IsAdmissible := by sorry
