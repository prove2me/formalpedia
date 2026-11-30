-- Prove2me | Theorems.hex_19.hex_3f.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_EmbeddingWeight_exists_smul_sphere_77974e0aaa00
-- name    : P2M_GroundTheory_Heights__Heights_HilbertSamuel_EmbeddingWeight_exists_smul_sphere_77974e0aaa00
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-29T04:19:18.973404+00:00
-- url     : https://prove2.me/theorems/193f11e2-70fd-5df3-a3f2-6136ba40256e
-- title:
--   P2 M Ground Theory Heights  Heights Hilbert Samuel Embedding Weight exists smul sphere 77974e0aaa00: P2 M Ground Theory Heights  Heights Hilbert Samuel Embedding Weight exists smul sphere 77974e0aaa00
-- statement:
--   The P2 M Ground Theory Heights  Heights Hilbert Samuel Embedding Weight exists smul sphere 77974e0aaa00 construction uses the P2 M Ground Theory Heights  Heights Hilbert Samuel Embedding Weight exists smul sphere 77974e0aaa00 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HilbertSamuel/PEmbeddingWeight.lean#L160-L171
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HilbertSamuel/PEmbeddingWeight.lean#L160-L171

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

theorem P2M_GroundTheory_Heights__Heights_HilbertSamuel_EmbeddingWeight_exists_smul_sphere_77974e0aaa00 {z : (Σ k, ι k) → ℂ} (hz : ∀ k, ∃ i, z ⟨k, i⟩ ≠ 0) :
    ∃ c : K → ℂ, (∀ k, c k ≠ 0) ∧ ∀ k, blockNormSq (fun p => c p.1 * z p) k = 1 := by sorry

alias «GroundTheory».«Heights₂».«Heights».«HilbertSamuel».«EmbeddingWeight».«exists_smul_sphere» := P2M_GroundTheory_Heights__Heights_HilbertSamuel_EmbeddingWeight_exists_smul_sphere_77974e0aaa00
