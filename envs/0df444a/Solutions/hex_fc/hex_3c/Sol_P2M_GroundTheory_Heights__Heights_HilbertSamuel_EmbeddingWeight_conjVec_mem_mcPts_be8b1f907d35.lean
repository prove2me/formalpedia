-- Prove2me | solution 1 for P2M_GroundTheory_Heights__Heights_HilbertSamuel_EmbeddingWeight_conjVec_mem_mcPts_be8b1f907d35
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-29T08:23:41.217823+00:00
-- url     : https://prove2.me/submissions/dc14a8f9-275a-4f4e-adec-44f1ba1ae19b

import Mathlib
import Definitions.hex_c2.hex_b4.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_StatementsEmbeddingWeight
import Definitions.hex_e2.hex_06.Def_GroundTheory_HeightsAndTheta_Heights_HeightKernels_PCoordConeArithVar
import Definitions.hex_e3.hex_e1.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_InterBridgeB
import Definitions.hex_21.hex_4d.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_PEmbeddingWeight
import Theorems.hex_d1.hex_1f.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_EmbeddingWeight_conjVec_mem_blockNonzero_a81e138086ce
import Theorems.hex_6d.hex_02.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_EmbeddingWeight_eval_conjVec_f121b5e88a1c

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
namespace GroundTheory.Heights₂.Heights.HilbertSamuel.EmbeddingWeight
theorem _root_.solution {P : Ideal (MRing ι)} {z : (Σ k, ι k) → ℂ} (hz : z ∈ mcPts P) :
    conjVec z ∈ mcPts P :=
  ⟨conjVec_mem_blockNonzero hz.1, fun f hf => by rw [eval_conjVec, hz.2 f hf, map_zero]⟩
end GroundTheory.Heights₂.Heights.HilbertSamuel.EmbeddingWeight
