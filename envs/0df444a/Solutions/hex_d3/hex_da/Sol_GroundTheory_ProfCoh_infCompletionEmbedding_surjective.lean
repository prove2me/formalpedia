-- Prove2me | solution 1 for GroundTheory.ProfCoh.infCompletionEmbedding_surjective
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-12-04T12:06:41.838855+00:00
-- url     : https://prove2.me/submissions/431930ff-90dd-4e39-88aa-15251a58b9ee

import Mathlib
import Definitions.hex_dc.hex_07.Def_GroundTheory_ProfiniteCohomology_GlobalClassFormation_LocalLimits_InfLiesOver
import Definitions.hex_de.hex_e2.Def_GroundTheory_ProfiniteCohomology_GlobalClassFormation_LocalLimits_ApplyCompletionEmbeddingOfLocalDecompHomEqOne
import Definitions.hex_bb.hex_1e.Def_GroundTheory_ProfiniteCohomology_GlobalClassFormation_LocalLimits_InfRange
import Theorems.hex_df.hex_c3.Thm_GroundTheory_ProfCoh_isAlgClosed_infCompletion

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
omit [F.1.fixingSubgroup.Normal]
namespace GroundTheory.ProfCoh
theorem _root_.solution {r : F.1} (hr : r ^ 2 = -1) :
    Function.Surjective (infCompletionEmbedding ι F) := by
  have := isAlgClosed_infCompletion ι F hr
  let _ : Algebra (infPlaceOfEmbedding ι F : NumberField.InfinitePlace F.1).Completion
      (AlgebraicClosure v.Completion) := (infCompletionEmbedding ι F).toRingHom.toAlgebra
  have : IsScalarTower v.Completion (infPlaceOfEmbedding ι F : NumberField.InfinitePlace F.1).Completion
      (AlgebraicClosure v.Completion) :=
    IsScalarTower.of_algebraMap_eq fun a ↦ ((infCompletionEmbedding ι F).commutes a).symm
  have : Algebra.IsIntegral (infPlaceOfEmbedding ι F : NumberField.InfinitePlace F.1).Completion
      (AlgebraicClosure v.Completion) := Algebra.IsIntegral.tower_top v.Completion
  exact (IsAlgClosed.algebraMap_bijective_of_isIntegral
    (k := (infPlaceOfEmbedding ι F : NumberField.InfinitePlace F.1).Completion)
    (K := AlgebraicClosure v.Completion)).2
end GroundTheory.ProfCoh
