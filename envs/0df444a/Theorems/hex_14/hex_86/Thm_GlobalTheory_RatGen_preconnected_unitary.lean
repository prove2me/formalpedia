-- Prove2me | Theorems.hex_14.hex_86.Thm_GlobalTheory_RatGen_preconnected_unitary
-- name    : GlobalTheory.RatGen.preconnected_unitary
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-04T06:57:31.969575+00:00
-- url     : https://prove2.me/theorems/1486fac3-e21d-57ab-84db-40136e3675ae
-- title:
--   Rat Gen: preconnected unitary
-- statement:
--   The Rat Gen construction uses the preconnected unitary property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/RationalPointsGenerate.lean#L37-L106
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/RationalPointsGenerate.lean#L37-L106

import Mathlib
import Definitions.hex_30.hex_4a.Def_Formalism_LocalToGlobal_IndefiniteReal_LinksDefs
import Definitions.hex_96.hex_3b.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_MemClosureUnitary
import Definitions.hex_75.hex_a6.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsBoundUnitary
import Definitions.hex_a2.hex_7f.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_RealAdelesCmFieldEquivComplexCmType
import Definitions.hex_02.hex_56.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_AdelicUnitaryEqRealMulFiniteSplit
import Definitions.hex_1b.hex_8f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_RationalPointsGenerate
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.RatGen
open scoped TensorProduct Matrix ComplexOrder
open Formalism.UG GlobalTheory.UnRep.WeakApprox

theorem GlobalTheory.RatGen.preconnected_unitary {K R A : Type} [Field K] [CharZero K] [CommRing R] [TopologicalSpace R]
    [IsTopologicalRing R] [IsArtinianRing R] (ι : K →+* R) (c : K →+* K) (σ : R →+* R)
    (hσι : ∀ x, σ (ι x) = ι (c x)) (hc : ∀ x, c (c x) = x) (hne : ∃ z, c z ≠ z) (hσ : ∀ x, σ (σ x) = x)
    (h2 : ∀ x : R, IsUnit x → ContinuousAt Ring.inverse x)
    [TopologicalSpace A] [PreconnectedSpace A] (p : A → R) (hp : Continuous p) (hpσ : ∀ a, σ (p a) = p a)
    (a₀ a₁ : A) (h₀ : p a₀ = 0) (h₁ : p a₁ = 1) {n : ℕ}
    (J : Matrix (Fin n) (Fin n) R) (hJ : cT σ J = J) (hdet : IsUnit J.det)
    (hdef : ∀ S : Matrix (Fin n) (Fin n) R, Sᵀ * Jᵀ + Jᵀ * S.map σ = 0 → IsUnit (1 + S).det) :
    PreconnectedSpace (UJ σ J) := by sorry
