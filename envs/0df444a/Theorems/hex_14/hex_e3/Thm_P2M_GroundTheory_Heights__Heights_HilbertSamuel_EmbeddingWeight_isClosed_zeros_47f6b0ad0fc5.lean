-- Prove2me | Theorems.hex_14.hex_e3.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_EmbeddingWeight_isClosed_zeros_47f6b0ad0fc5
-- name    : P2M_GroundTheory_Heights__Heights_HilbertSamuel_EmbeddingWeight_isClosed_zeros_47f6b0ad0fc5
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-29T04:20:34.438809+00:00
-- url     : https://prove2.me/theorems/14e3da2e-d94a-5324-9851-ac82471f0f3b
-- title:
--   P2 M Ground Theory Heights  Heights Hilbert Samuel Embedding Weight is Closed zeros 47f6b0ad0fc5: P2 M Ground Theory Heights  Heights Hilbert Samuel Embedding Weight is Closed zeros 47f6b0ad0fc5
-- statement:
--   The P2 M Ground Theory Heights  Heights Hilbert Samuel Embedding Weight is Closed zeros 47f6b0ad0fc5 construction uses the P2 M Ground Theory Heights  Heights Hilbert Samuel Embedding Weight is Closed zeros 47f6b0ad0fc5 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HilbertSamuel/PEmbeddingWeight.lean#L141-L144
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HilbertSamuel/PEmbeddingWeight.lean#L141-L144

import Mathlib
import Definitions.hex_c2.hex_b4.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_StatementsEmbeddingWeight
import Definitions.hex_e2.hex_06.Def_GroundTheory_HeightsAndTheta_Heights_HeightKernels_PCoordConeArithVar
import Definitions.hex_e3.hex_e1.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_InterBridgeB
import Definitions.hex_21.hex_4d.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_PEmbeddingWeight
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
open GroundTheory GroundTheory.Heights₂ GroundTheory.Heights₂.Heights GroundTheory.Heights₂.Heights.HilbertSamuel
open MvPolynomial ReciprocityTheory.ChartRestriction.G.Geo Filter Topology Set ComplexConjugate Manifold
noncomputable section
open GroundTheory.Heights₂.Heights.HilbertSamuel.EmbeddingWeight
variable {K : Type} [Fintype K] {ι : K → Type} [∀ k, Fintype (ι k)]

theorem P2M_GroundTheory_Heights__Heights_HilbertSamuel_EmbeddingWeight_isClosed_zeros_47f6b0ad0fc5 (P : Ideal (MRing ι)) :
    IsClosed {z : (Σ k, ι k) → ℂ | ∀ f ∈ P, eval z (map (Int.castRingHom ℂ) f) = 0} := by sorry

alias «GroundTheory».«Heights₂».«Heights».«HilbertSamuel».«EmbeddingWeight».«isClosed_zeros» := P2M_GroundTheory_Heights__Heights_HilbertSamuel_EmbeddingWeight_isClosed_zeros_47f6b0ad0fc5
