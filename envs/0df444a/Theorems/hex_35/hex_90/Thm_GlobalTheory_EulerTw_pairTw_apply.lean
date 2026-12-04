-- Prove2me | Theorems.hex_35.hex_90.Thm_GlobalTheory_EulerTw_pairTw_apply
-- name    : GlobalTheory.EulerTw.pairTw_apply
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-04T12:41:33.422104+00:00
-- url     : https://prove2.me/theorems/35906f4f-b588-5fde-b75f-e8d21d2136d4
-- title:
--   Euler Tw: pair Tw apply
-- statement:
--   The Euler Tw construction uses the pair Tw apply property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/TwOrbEqFinsum.lean#L18-L19
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/TwOrbEqFinsum.lean#L18-L19

import Mathlib
import Definitions.hex_1c.hex_cb.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_T2SpaceFiniteAdeleRing
import Definitions.hex_a3.hex_52.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TwOrbEqFinsum
import Theorems.hex_eb.hex_10.Thm_GlobalTheory_LocalData_isLocalField

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Matrix Polynomial Filter GlobalTheory.CuspRep GlobalTheory.PRep Formalism.UG Formalism.BasicNotions GlobalTheory.UnitaryBC Formalism.L2.Host GlobalTheory.BCT
open scoped Classical TensorProduct
attribute [local instance] GlobalTheory.LocalData.complRel GlobalTheory.LocalData.isLocalField
noncomputable section
open GlobalTheory GlobalTheory.EulerTw

theorem GlobalTheory.EulerTw.pairTw_apply {G₁ G₂ : Type} [Group G₁] [Group G₂] (θ₁ : G₂ →* G₁) (θ₂ : G₁ →* G₂) (y : G₁ × G₂) :
    pairTw θ₁ θ₂ y = (θ₁ y.2, θ₂ y.1) := by sorry

attribute [defeq] GlobalTheory.EulerTw.pairTw_apply
