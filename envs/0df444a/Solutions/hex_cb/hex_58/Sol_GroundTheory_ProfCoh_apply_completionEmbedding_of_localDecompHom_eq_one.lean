-- Prove2me | solution 1 for GroundTheory.ProfCoh.apply_completionEmbedding_of_localDecompHom_eq_one
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-04T11:59:43.201826+00:00
-- url     : https://prove2.me/submissions/0d1be44b-98dc-4c77-8b83-1fa74ac0914c

import Mathlib
import Definitions.hex_a9.hex_bb.Def_GroundTheory_ProfiniteCohomology_GlobalClassFormation_LocalLimits_LiesOver
import Definitions.hex_24.hex_45.Def_GroundTheory_LocalFields_ExtensionsOfDegree
import Definitions.hex_de.hex_e2.Def_GroundTheory_ProfiniteCohomology_GlobalClassFormation_LocalLimits_ApplyCompletionEmbeddingOfLocalDecompHomEqOne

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
attribute [local instance] nontriviallyNormedFieldAdicCompletion
namespace GroundTheory.ProfCoh
theorem _root_.solution (F : FiniteSubfield) [Fact (K ≤ F)]
    [F.1.fixingSubgroup.Normal]
    {σ : Gal(AlgebraicClosure (v.adicCompletion K.1)/v.adicCompletion K.1)}
    (hσ : localDecompHom ι F σ = 1) (y : (placeOfEmbedding ι F).1.adicCompletion F.1) :
    σ (completionEmbedding ι F y) = completionEmbedding ι F y := by
  have : σ.toAlgHom.comp (completionEmbedding ι F) = completionEmbedding ι F :=
    algHom_ext_adicCompletion F fun x ↦ by
      change σ (completionEmbedding ι F (algebraMap F.1 _ x)) =
        completionEmbedding ι F (algebraMap F.1 _ x)
      rw [completionEmbedding_algebraMap, ← ι_localDecompHom_apply, hσ, OneMemClass.coe_one,
        AlgEquiv.one_apply]
  exact DFunLike.congr_fun this y
end GroundTheory.ProfCoh
