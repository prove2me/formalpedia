-- Prove2me | Theorems.hex_40.hex_9c.Thm_P2M_UpperTheory_V_Fb_carrierEq___149dab3a26b1
-- name    : P2M_UpperTheory_V_Fb_carrierEq___149dab3a26b1
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-12-19T00:31:53.544627+00:00
-- url     : https://prove2.me/theorems/409cec82-a426-5da5-a3c9-7e1e55a86b1c
-- title:
--   P2 M Upper Theory V Fb carrier Eq   149dab3a26b1: P2 M Upper Theory V Fb carrier Eq   149dab3a26b1
-- statement:
--   The P2 M Upper Theory V Fb carrier Eq   149dab3a26b1 construction uses the P2 M Upper Theory V Fb carrier Eq   149dab3a26b1 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/AutomorphicForms/FoundBridge.lean#L166-L167
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/AutomorphicForms/FoundBridge.lean#L166-L167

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

theorem P2M_UpperTheory_V_Fb_carrierEq___149dab3a26b1 (π : TR.CuspSub E a) (k : GL (Fin a) (Af E)) (ψ : carrier π) :
    carrierEq π ((toModule π).τ k ψ) = π.op (.fin k) (carrierEq π ψ) := by sorry

alias «UpperTheory».«V».«Fb».«carrierEq_τ» := P2M_UpperTheory_V_Fb_carrierEq___149dab3a26b1
