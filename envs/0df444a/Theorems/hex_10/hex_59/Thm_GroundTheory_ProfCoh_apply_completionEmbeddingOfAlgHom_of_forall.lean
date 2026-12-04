-- Prove2me | Theorems.hex_10.hex_59.Thm_GroundTheory_ProfCoh_apply_completionEmbeddingOfAlgHom_of_forall
-- name    : GroundTheory.ProfCoh.apply_completionEmbeddingOfAlgHom_of_forall
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-04T11:58:23.38603+00:00
-- url     : https://prove2.me/theorems/10590618-9424-5f34-915d-f25919654e70
-- title:
--   Prof Coh: apply completion Embedding Of Alg Hom of forall
-- statement:
--   The Prof Coh construction uses the apply completion Embedding Of Alg Hom of forall property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/ProfiniteCohomology/RestrictedRamification/BaseChangePlaces.lean#L197-L207
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/ProfiniteCohomology/RestrictedRamification/BaseChangePlaces.lean#L197-L207

import Mathlib
import Definitions.hex_98.hex_87.Def_GroundTheory_ProfiniteCohomology_RestrictedRamification_LocalMaps
import Definitions.hex_f7.hex_d2.Def_GroundTheory_ProfiniteCohomology_GlobalClassFormation_LocalLimits_IsScalarTowerFiniteSubfieldAlgebraicClosure
import Definitions.hex_5b.hex_10.Def_GroundTheory_ProfiniteCohomology_RestrictedRamification_BaseChangePlaces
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
open IsDedekindDomain NumberField GroundTheory.Global GroundTheory.Global.SemiLocal
open scoped TensorProduct
universe u
noncomputable section
variable {F L : Type u} [Field F] [NumberField F] [Field L] [NumberField L] [Algebra F L]
  {v : HeightOneSpectrum (𝓞 F)}
variable (j : L →ₐ[F] AlgebraicClosure (v.adicCompletion F))

theorem GroundTheory.ProfCoh.apply_completionEmbeddingOfAlgHom_of_forall
    (g : Gal(AlgebraicClosure (v.adicCompletion F) / v.adicCompletion F)) (hg : ∀ x, g (j x) = j x)
    (y : (placeOfAlgHom j).1.adicCompletion L) :
    g (completionEmbeddingOfAlgHom j y) = completionEmbeddingOfAlgHom j y := by sorry
