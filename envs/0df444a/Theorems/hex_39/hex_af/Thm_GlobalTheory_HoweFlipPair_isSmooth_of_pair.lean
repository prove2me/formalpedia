-- Prove2me | Theorems.hex_39.hex_af.Thm_GlobalTheory_HoweFlipPair_isSmooth_of_pair
-- name    : GlobalTheory.HoweFlipPair.isSmooth_of_pair
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-06T14:00:09.697866+00:00
-- url     : https://prove2.me/theorems/39af932c-28aa-5942-9dad-431fcfb4d1b5
-- title:
--   Howe Flip Pair: is Smooth of pair
-- statement:
--   The Howe Flip Pair construction uses the is Smooth of pair property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/SmoothUnitaryHomSpaceDimension.lean#L127-L164
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/SmoothUnitaryHomSpaceDimension.lean#L127-L164

import Mathlib
import Definitions.hex_52.hex_3c.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SiegelWeilAnisotropicHermitian
import Definitions.hex_1e.hex_d9.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsMidJacAt
import Definitions.hex_ce.hex_0f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IndicatorIntMMemSB
import Definitions.hex_78.hex_32.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_HoweDualityOfMinguezStatement
import Definitions.hex_39.hex_2e.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_ThetaPairContragredientQuotientStatement
import Definitions.hex_35.hex_2d.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_SmoothContragredientIrreducibleAndReflexiveStatement
import Definitions.hex_4e.hex_42.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_ThetaCorrespondenceLargeRank
import Definitions.hex_cb.hex_1e.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_EventuallyCompSideMulEq
import Definitions.hex_be.hex_7e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SmoothUnitaryHomSpaceDimension
import Theorems.hex_02.hex_ef.Thm_ReciprocityTheory_L2DbarEstimates_Ck_d

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory.PRep GlobalTheory.SmGL GlobalTheory.SplitWeil GlobalTheory.ThetaGL GlobalTheory.SplitFlip Matrix
open scoped TensorProduct
open GlobalTheory GlobalTheory.HoweFlipPair
variable {k : Type} [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k]
variable {n d : ℕ} {ν α : kˣ →* ℂˣ} {U W : Type} [AddCommGroup U] [Module ℂ U] [AddCommGroup W] [Module ℂ W]

theorem GlobalTheory.HoweFlipPair.isSmooth_of_pair (hν : IsSmoothChar ν) (π : Representation ℂ (GL (Fin d) k) U)
    (σ : Representation ℂ (GL (Fin n) k) W) (hσ : σ.IsIrreducible)
    (Q : SB (Matrix (Fin n) (Fin d) k) →ₗ[ℂ] U →ₗ[ℂ] W) (hQ0 : Q ≠ 0)
    (hQ : ∀ (g : GL (Fin n) k) (h : GL (Fin d) k) (Ψ Ψ' : SB (Matrix (Fin n) (Fin d) k)),
      (Ψ' : Matrix (Fin n) (Fin d) k → ℂ) = omB ν α g h Ψ → ∀ u, Q Ψ' (π h u) = σ g (Q Ψ u)) :
    IsSmooth σ := by sorry
