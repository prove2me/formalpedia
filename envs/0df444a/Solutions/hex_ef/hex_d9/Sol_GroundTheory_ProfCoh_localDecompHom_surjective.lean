-- Prove2me | solution 1 for GroundTheory.ProfCoh.localDecompHom_surjective
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-12-04T01:06:05.874966+00:00
-- url     : https://prove2.me/submissions/16b9ded2-03b5-4922-967a-3832c2c0b607

import Mathlib
import Definitions.hex_a9.hex_bb.Def_GroundTheory_ProfiniteCohomology_GlobalClassFormation_LocalLimits_LiesOver
import Definitions.hex_24.hex_45.Def_GroundTheory_LocalFields_ExtensionsOfDegree
import Definitions.hex_de.hex_e2.Def_GroundTheory_ProfiniteCohomology_GlobalClassFormation_LocalLimits_ApplyCompletionEmbeddingOfLocalDecompHomEqOne
import Theorems.hex_12.hex_e8.Thm_GroundTheory_ProfCoh_coe_localDecompHom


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
open Polynomial IsDedekindDomain NumberField IntermediateField GroundTheory.Global GroundTheory.Global.SemiLocal
  FiniteSubfield
local notation "ℚ̄" => AlgebraicClosure ℚ
noncomputable section
variable {K : FiniteSubfield} {v : HeightOneSpectrum (𝓞 K.1)}
  (ι : ℚ̄ →ₐ[K.1] AlgebraicClosure (v.adicCompletion K.1))
variable (F : FiniteSubfield) [Fact (K ≤ F)] [F.1.fixingSubgroup.Normal]
namespace GroundTheory.ProfCoh
theorem _root_.solution : Function.Surjective (localDecompHom ι F) := by
  intro τ
  let _ : Algebra ((placeOfEmbedding ι F).1.adicCompletion F.1)
      (AlgebraicClosure (v.adicCompletion K.1)) := (completionEmbedding ι F).toRingHom.toAlgebra
  have : IsScalarTower (v.adicCompletion K.1) ((placeOfEmbedding ι F).1.adicCompletion F.1)
      (AlgebraicClosure (v.adicCompletion K.1)) :=
    IsScalarTower.of_algebraMap_eq fun a ↦ ((completionEmbedding ι F).commutes a).symm
  let ψ := decompositionToLocal v (placeOfEmbedding ι F).1 τ
  refine ⟨ψ.liftNormal (AlgebraicClosure (v.adicCompletion K.1)), Subtype.ext ?_⟩
  rw [coe_localDecompHom, decompHom_eq_iff]
  intro x
  rw [embedLevel_apply, embedLevel_apply, ← completionEmbedding_algebraMap,
    ← completionEmbedding_algebraMap]
  change algebraMap _ (AlgebraicClosure (v.adicCompletion K.1))
      (algebraMap F.1 ((placeOfEmbedding ι F).1.adicCompletion F.1) (τ.1 x)) =
    (ψ.liftNormal (AlgebraicClosure (v.adicCompletion K.1))) (algebraMap _ _
      (algebraMap F.1 ((placeOfEmbedding ι F).1.adicCompletion F.1) x))
  rw [AlgEquiv.liftNormal_commutes, decompositionToLocal_algebraMap]
end GroundTheory.ProfCoh
