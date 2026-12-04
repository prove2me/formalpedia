-- Prove2me | solution 1 for GroundTheory.ProfCoh.infLocalDecompHom_surjective
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-12-04T01:48:58.571328+00:00
-- url     : https://prove2.me/submissions/25ceb953-ece1-4450-85f1-048eaaf17802

import Mathlib
import Definitions.hex_dc.hex_07.Def_GroundTheory_ProfiniteCohomology_GlobalClassFormation_LocalLimits_InfLiesOver
import Definitions.hex_de.hex_e2.Def_GroundTheory_ProfiniteCohomology_GlobalClassFormation_LocalLimits_ApplyCompletionEmbeddingOfLocalDecompHomEqOne
import Definitions.hex_bb.hex_1e.Def_GroundTheory_ProfiniteCohomology_GlobalClassFormation_LocalLimits_InfRange
import Theorems.hex_3d.hex_ae.Thm_GroundTheory_ProfCoh_coe_infLocalDecompHom


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
open GroundTheory GroundTheory.ProfCoh
open NumberField GroundTheory.Global FiniteSubfield
open scoped NumberField.LiesOver
local notation "ℚ̄" => AlgebraicClosure ℚ
noncomputable section
variable {K : FiniteSubfield} {v : NumberField.InfinitePlace K.1}
  (ι : ℚ̄ →ₐ[K.1] AlgebraicClosure v.Completion)
variable (F : FiniteSubfield) [Fact (K ≤ F)] [F.1.fixingSubgroup.Normal]
namespace GroundTheory.ProfCoh
theorem _root_.solution : Function.Surjective (infLocalDecompHom ι F) := by
  intro τ
  let _ : Algebra (infPlaceOfEmbedding ι F : NumberField.InfinitePlace F.1).Completion
      (AlgebraicClosure v.Completion) := (infCompletionEmbedding ι F).toRingHom.toAlgebra
  have : IsScalarTower v.Completion (infPlaceOfEmbedding ι F : NumberField.InfinitePlace F.1).Completion
      (AlgebraicClosure v.Completion) :=
    IsScalarTower.of_algebraMap_eq fun a ↦ ((infCompletionEmbedding ι F).commutes a).symm
  let ψ := infiniteDecompositionToLocal v (infPlaceOfEmbedding ι F : NumberField.InfinitePlace F.1) τ
  refine ⟨ψ.liftNormal (AlgebraicClosure v.Completion), Subtype.ext ?_⟩
  rw [coe_infLocalDecompHom, decompHom_eq_iff]
  intro x
  rw [infEmbedLevel_apply, infEmbedLevel_apply, ← infCompletionEmbedding_algebraMap,
    ← infCompletionEmbedding_algebraMap]
  change algebraMap _ (AlgebraicClosure v.Completion)
      (algebraMap F.1 (infPlaceOfEmbedding ι F : NumberField.InfinitePlace F.1).Completion (τ.1 x)) =
    (ψ.liftNormal (AlgebraicClosure v.Completion)) (algebraMap _ _
      (algebraMap F.1 (infPlaceOfEmbedding ι F : NumberField.InfinitePlace F.1).Completion x))
  rw [AlgEquiv.liftNormal_commutes, infiniteDecompositionToLocal_apply]
  exact congrArg (algebraMap _ (AlgebraicClosure v.Completion))
    (infiniteDecomposition_smul_coe τ (WithAbs.toAbs _ x)).symm
end GroundTheory.ProfCoh
