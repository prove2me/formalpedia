-- Prove2me | Theorems.hex_2c.hex_56.Thm_P2M_UpperTheory_V_Cm_carrierEq___efe89863ba7b
-- name    : P2M_UpperTheory_V_Cm_carrierEq___efe89863ba7b
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-19T00:35:59.923837+00:00
-- url     : https://prove2.me/theorems/2c56990d-f32f-506d-a9fa-bbc4cd6da6ee
-- title:
--   P2 M Upper Theory V Cm carrier Eq   efe89863ba7b: P2 M Upper Theory V Cm carrier Eq   efe89863ba7b
-- statement:
--   The P2 M Upper Theory V Cm carrier Eq   efe89863ba7b construction uses the P2 M Upper Theory V Cm carrier Eq   efe89863ba7b property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/AutomorphicForms/CmBridge.lean#L142-L143
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/AutomorphicForms/CmBridge.lean#L142-L143

import Definitions.hex_cb.hex_68.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_AutomorphicForms_ArchimedeanCompact_AutomorphicFormsLeSm
import Definitions.hex_72.hex_f7.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_AutomorphicForms_FoundBridge
import Definitions.hex_81.hex_2a.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_AutomorphicForms_CmBridge
import Theorems.hex_40.hex_9c.Thm_P2M_UpperTheory_V_Fb_carrierEq___149dab3a26b1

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
open UpperTheory UpperTheory.V UpperTheory.V.Cm
open Fb (Stab)
attribute [local instance 100] LieRing.ofAssociativeRing
variable (E : Type) [Field E] [NumberField E] [IsTotallyComplex E] (a : ℕ)
variable {E a}

theorem P2M_UpperTheory_V_Cm_carrierEq___efe89863ba7b (π : CuspSub E a) (k : GL (Fin a) (Af E)) (ψ : carrier π) :
    carrierEq π ((toModule π).τ k ψ) = π.op (.fin k) (carrierEq π ψ) := by sorry

alias «UpperTheory».«V».«Cm».«carrierEq_τ» := P2M_UpperTheory_V_Cm_carrierEq___efe89863ba7b
