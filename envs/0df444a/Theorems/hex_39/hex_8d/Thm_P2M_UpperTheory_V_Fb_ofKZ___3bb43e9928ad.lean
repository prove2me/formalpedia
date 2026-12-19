-- Prove2me | Theorems.hex_39.hex_8d.Thm_P2M_UpperTheory_V_Fb_ofKZ___3bb43e9928ad
-- name    : P2M_UpperTheory_V_Fb_ofKZ___3bb43e9928ad
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-12-19T00:31:56.631354+00:00
-- url     : https://prove2.me/theorems/398dda25-0447-502f-8931-2b27d04aeaea
-- title:
--   P2 M Upper Theory V Fb of KZ   3bb43e9928ad: P2 M Upper Theory V Fb of KZ   3bb43e9928ad
-- statement:
--   The P2 M Upper Theory V Fb of KZ   3bb43e9928ad construction uses the P2 M Upper Theory V Fb of KZ   3bb43e9928ad property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/AutomorphicForms/FoundBridge.lean#L59-L62
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/AutomorphicForms/FoundBridge.lean#L59-L62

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

theorem P2M_UpperTheory_V_Fb_ofKZ___3bb43e9928ad (X : TR.Lie E a) (ψ : smoothKZ E a) :
    ofKZ E a ((gkModule E a).ρ (lieEq E a X) ψ) = TR.lie E a X (ofKZ E a ψ) := by sorry

alias «UpperTheory».«V».«Fb».«ofKZ_ρ» := P2M_UpperTheory_V_Fb_ofKZ___3bb43e9928ad
