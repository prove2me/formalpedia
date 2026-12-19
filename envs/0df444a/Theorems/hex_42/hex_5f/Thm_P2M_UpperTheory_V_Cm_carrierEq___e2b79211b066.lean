-- Prove2me | Theorems.hex_42.hex_5f.Thm_P2M_UpperTheory_V_Cm_carrierEq___e2b79211b066
-- name    : P2M_UpperTheory_V_Cm_carrierEq___e2b79211b066
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-19T00:36:10.921697+00:00
-- url     : https://prove2.me/theorems/425fa27e-2f4d-5b4f-8858-c770b9e4f6b6
-- title:
--   P2 M Upper Theory V Cm carrier Eq   e2b79211b066: P2 M Upper Theory V Cm carrier Eq   e2b79211b066
-- statement:
--   The P2 M Upper Theory V Cm carrier Eq   e2b79211b066 construction uses the P2 M Upper Theory V Cm carrier Eq   e2b79211b066 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/AutomorphicForms/CmBridge.lean#L136-L137
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/AutomorphicForms/CmBridge.lean#L136-L137

import Definitions.hex_cb.hex_68.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_AutomorphicForms_ArchimedeanCompact_AutomorphicFormsLeSm
import Definitions.hex_72.hex_f7.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_AutomorphicForms_FoundBridge
import Definitions.hex_81.hex_2a.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_AutomorphicForms_CmBridge
import Theorems.hex_ec.hex_03.Thm_P2M_UpperTheory_V_Fb_carrierEq___531eb6e66d9b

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

theorem P2M_UpperTheory_V_Cm_carrierEq___e2b79211b066 (π : CuspSub E a) (X : Lie E a) (ψ : carrier π) :
    carrierEq π ((toModule π).gk.ρ (lieEq E a X) ψ) = π.op (.lie X) (carrierEq π ψ) := by sorry

alias «UpperTheory».«V».«Cm».«carrierEq_ρ» := P2M_UpperTheory_V_Cm_carrierEq___e2b79211b066
