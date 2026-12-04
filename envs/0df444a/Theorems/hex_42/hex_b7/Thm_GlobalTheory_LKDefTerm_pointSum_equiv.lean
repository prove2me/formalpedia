-- Prove2me | Theorems.hex_42.hex_b7.Thm_GlobalTheory_LKDefTerm_pointSum_equiv
-- name    : GlobalTheory.LKDefTerm.pointSum_equiv
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-12-04T03:31:53.054097+00:00
-- url     : https://prove2.me/theorems/42b7b06a-c27b-5db7-9433-5e0a01beeed0
-- title:
--   LKDef Term: point Sum equiv
-- statement:
--   The LKDef Term construction uses the point Sum equiv property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/KottwitzTermEqDefinitePairOfLocalIsometry.lean#L10-L34
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/KottwitzTermEqDefinitePairOfLocalIsometry.lean#L10-L34

import Mathlib
import Definitions.hex_d0.hex_18.Def_Development_AbelianVarietyTheory_Definitions_Divisors_DiagHermitianTrivialOfSumFourSquares
import Definitions.hex_da.hex_97.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_BaseChangeCentralizerComm
import Definitions.hex_55.hex_67.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_KottwitzPairTermEqPointSumAnyTrivialisationStatement
import Definitions.hex_6b.hex_27.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_KottwitzTermEqDefinitePairOfLocalIsometry
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix NumberField GlobalTheory.LKTrip GlobalTheory.LKRes GlobalTheory.LKMid GlobalTheory.LKDef GlobalTheory.LKCount
open scoped TensorProduct Classical
open GlobalTheory GlobalTheory.LKDefTerm

theorem GlobalTheory.LKDefTerm.pointSum_equiv {Γ Γ' G₁ G₂ : Type} [Group Γ] [Group Γ'] [Group G₁] [Group G₂] (e : Γ ≃* Γ')
    (ι₁ : Γ →* G₁) (ι₂ : Γ →* G₂) (ι₁' : Γ' →* G₁) (ι₂' : Γ' →* G₂) (h₁ : ∀ y, ι₁' (e y) = ι₁ y)
    (h₂ : ∀ y, ι₂' (e y) = ι₂ y) (θ : G₂ →* G₂) (K₁ : Subgroup G₁) (K₂ : Subgroup G₂) (γ : G₁) (δ : G₂)
    (f : G₁ → ℂ) (φ : G₂ → ℂ) :
    pointSum ι₁ ι₂ θ K₁ K₂ γ δ f φ = pointSum ι₁' ι₂' θ K₁ K₂ γ δ f φ := by sorry
