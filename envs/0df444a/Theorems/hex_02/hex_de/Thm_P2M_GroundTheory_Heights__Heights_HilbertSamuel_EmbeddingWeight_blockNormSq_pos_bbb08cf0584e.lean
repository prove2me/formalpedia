-- Prove2me | Theorems.hex_02.hex_de.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_EmbeddingWeight_blockNormSq_pos_bbb08cf0584e
-- name    : P2M_GroundTheory_Heights__Heights_HilbertSamuel_EmbeddingWeight_blockNormSq_pos_bbb08cf0584e
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-28T13:20:43.870481+00:00
-- url     : https://prove2.me/theorems/02dee242-25e5-4075-89ac-7c14b8aa3bad
-- title:
--   P2 M Ground Theory Heights  Heights Hilbert Samuel Embedding Weight block Norm Sq pos bbb08cf0584e: P2 M Ground Theory Heights  Heights Hilbert Samuel Embedding Weight block Norm Sq pos bbb08cf0584e
-- statement:
--   The P2 M Ground Theory Heights  Heights Hilbert Samuel Embedding Weight block Norm Sq pos bbb08cf0584e construction uses the P2 M Ground Theory Heights  Heights Hilbert Samuel Embedding Weight block Norm Sq pos bbb08cf0584e property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HilbertSamuel/PEmbeddingWeight.lean#L28-L31
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HilbertSamuel/PEmbeddingWeight.lean#L28-L31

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

theorem P2M_GroundTheory_Heights__Heights_HilbertSamuel_EmbeddingWeight_blockNormSq_pos_bbb08cf0584e {z : (Σ k, ι k) → ℂ} (hz : ∀ k, ∃ i, z ⟨k, i⟩ ≠ 0) (k : K) :
    0 < blockNormSq z k := by sorry

alias «GroundTheory».«Heights₂».«Heights».«HilbertSamuel».«EmbeddingWeight».«blockNormSq_pos» := P2M_GroundTheory_Heights__Heights_HilbertSamuel_EmbeddingWeight_blockNormSq_pos_bbb08cf0584e
