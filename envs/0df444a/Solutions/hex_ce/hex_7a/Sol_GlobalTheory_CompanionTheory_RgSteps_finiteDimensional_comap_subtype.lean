-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.RgSteps.finiteDimensional_comap_subtype
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-30T16:40:43.780154+00:00
-- url     : https://prove2.me/submissions/39ad70d3-c045-4b74-b348-14010cae5cf9

import Definitions.hex_9a.hex_b6.Def_CompanionTheory_RealGroups_DiscreteSeries_DiscreteSeriesClassification_DiscreteSeriesExhaustion_SimpleDistinctness_ScalarCharacterOfL2Embedding
import Definitions.hex_43.hex_48.Def_CompanionTheory_SpectralGeometry_LocalGlobalProofs_StableLattices_FiniteDimensionalComapSubtype

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.RgSteps
open CompanionTheory.RgExh
open Formalism.REAL (GlRel IsWeight)
open CompanionTheory.D.LK (LocFin)
open CompanionTheory.D.DSIC (KStab)
variable {n : ℕ}
namespace GlobalTheory.CompanionTheory.RgSteps
theorem _root_.solution {V : Type} [AddCommGroup V] [Module ℂ V]
    (S T : Submodule ℂ V) [FiniteDimensional ℂ T] : FiniteDimensional ℂ (T.comap S.subtype) := by
  refine FiniteDimensional.of_injective
    (LinearMap.codRestrict T (S.subtype ∘ₗ (T.comap S.subtype).subtype) fun x => x.2) ?_
  intro x y hxy
  have hv : ((x : S) : V) = ((y : S) : V) := congrArg (fun w : T => (w : V)) hxy
  exact Subtype.ext (Subtype.ext hv)
end GlobalTheory.CompanionTheory.RgSteps
