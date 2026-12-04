-- Prove2me | Theorems.hex_06.hex_cf.Thm_GlobalTheory_HTRho_FilDim_mSub_rAct
-- name    : GlobalTheory.HTRho.FilDim.mSub_rAct
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-03T22:38:28.139494+00:00
-- url     : https://prove2.me/theorems/06cf6fbf-f42d-5130-b4a4-a1e56c71305c
-- title:
--   Fil Dim: m Sub r Act
-- statement:
--   The Fil Dim construction uses the m Sub r Act property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/MonoidAlgebraActionViaRingActionApply.lean#L55-L65
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/MonoidAlgebraActionViaRingActionApply.lean#L55-L65

import Mathlib
import Definitions.hex_b1.hex_c4.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_QActMSubAlgebraMap
import Definitions.hex_bd.hex_1c.Def_Development_AbelianVarietyTheory_Definitions_Divisors_KottwitzDimSignatureOneOne
import Definitions.hex_57.hex_03.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MonoidAlgebraActionViaRingActionApply
import Theorems.hex_9c.hex_3d.Thm_GlobalTheory_SqZero_UnitInChart_map

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Module GlobalTheory.HTRho
noncomputable section
open GlobalTheory GlobalTheory.HTRho GlobalTheory.HTRho.FilDim
variable {k H O C : Type*} [Field k] [AddCommGroup H] [Module k H] [Ring O] [CommRing C] [Algebra C O]

theorem GlobalTheory.HTRho.FilDim.mSub_rAct (σ : O →+* Module.End k H) (χ : C →+* k) (G : Submodule k H)
    (hG : ∀ a, ∀ x ∈ G, σ a x ∈ G) :
    (mSub (rAct σ G hG) χ ⊤).map G.subtype = mSub σ χ G := by sorry
