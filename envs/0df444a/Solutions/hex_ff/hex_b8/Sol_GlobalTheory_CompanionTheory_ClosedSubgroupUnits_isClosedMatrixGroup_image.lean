-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.ClosedSubgroupUnits.isClosedMatrixGroup_image
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-03T22:28:02.734747+00:00
-- url     : https://prove2.me/submissions/8082e4f0-de0b-4c14-b651-98f9702f6f36

import Mathlib
import Definitions.hex_cc.hex_a9.Def_Development_AbelianVarietyTheory_PublishedTheorems_TwistedTraceFormula_IsClosedEmbeddingOfLocallyCompact
import Definitions.hex_47.hex_d4.Def_GroundTheory_AutomorphicForms_DixmierMalliavin
import Definitions.hex_26.hex_af.Def_GroundTheory_AutomorphicForms_HarishChandraRegularity_ExpHaar
import Definitions.hex_97.hex_e1.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ExistsSmoothLogMemLieAlg
import Definitions.hex_8f.hex_17.Def_Development_AutomorphicSpectrum_Proofs_GlobalProofs_IsClosedMatrixGroupImage
import Theorems.hex_ee.hex_de.Thm_GlobalTheory_CompanionTheory_ClosedSubgroupUnits_isClosedEmbedding_jHom

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
open scoped Manifold ContDiff Topology
open MeasureTheory Set GroundTheory.Automorphic
open scoped Matrix.Norms.L2Operator
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.ClosedSubgroupUnits
open Matrix
variable {n : Type} [Fintype n] [DecidableEq n] {m : ℕ}
namespace GlobalTheory.CompanionTheory.ClosedSubgroupUnits
theorem _root_.solution (e : n ⊕ n ≃ Fin m) (H : Subgroup (Matrix n n ℂ)ˣ)
    (hH : IsClosed (H : Set (Matrix n n ℂ)ˣ)) :
    SmoothVectors.IsClosedMatrixGroup (jHom e '' (H : Set (Matrix n n ℂ)ˣ)) := by
  refine ⟨(isClosedEmbedding_jHom e).isClosedMap _ hH, ⟨1, H.one_mem, map_one _⟩, ?_, ?_⟩
  · rintro _ ⟨u, hu, rfl⟩ _ ⟨v, hv, rfl⟩
    exact ⟨u * v, H.mul_mem hu hv, map_mul _ _ _⟩
  · rintro _ ⟨u, hu, rfl⟩
    refine ⟨jHom e u⁻¹, ⟨u⁻¹, H.inv_mem hu, rfl⟩, ?_, ?_⟩
    · rw [← map_mul, inv_mul_cancel, map_one]
    · rw [← map_mul, mul_inv_cancel, map_one]
end GlobalTheory.CompanionTheory.ClosedSubgroupUnits
