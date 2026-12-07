-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.GJHaar.lintegral_ent
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T17:26:26.389488+00:00
-- url     : https://prove2.me/submissions/51fb31c5-629a-4e38-b2ba-f206136efe58

import Mathlib
import Definitions.hex_8f.hex_d6.Def_PositivityTheory_AutomorphicForms_PublishedInputs_CuspidalContinuity_ArchimedeanCuspidal_KFiniteVectors_LocalWhittakerDuality_WhittakerFunctionalEquationAdditive
import Definitions.hex_32.hex_4a.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_GodementJacquetMinusOne
import Theorems.hex_11.hex_07.Thm_GlobalTheory_CompanionTheory_GJHaar_measurable_ent
import Theorems.hex_ff.hex_0b.Thm_GlobalTheory_CompanionTheory_GJHaar_map_ent

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory Matrix GroundTheory.LocalField GroundTheory.Automorphic Ad3 Ad3.K.GL2LocalData
open scoped ValuativeRel ENNReal NNReal
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.GJHaar
variable {F : Type} [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
  [MeasurableSpace F] [BorelSpace F]
namespace GlobalTheory.CompanionTheory.GJHaar
theorem _root_.solution (ψ : AddChar F Circle) (E : (Fin 2 × Fin 2 → F) → ℝ≥0∞) (hE : Measurable E) :
    ∫⁻ X, E X ∂(Measure.pi fun _ : Fin 2 × Fin 2 => selfDualMeasure ψ) =
      ∫⁻ r₂, ∫⁻ b, ∫⁻ a, E (ent r₂ b a) ∂selfDualMeasure ψ ∂selfDualMeasure ψ ∂LFS.vol2 ψ := by
  haveI : SigmaFinite (LFS.vol2 ψ) := by unfold LFS.vol2; infer_instance
  rw [map_ent, lintegral_map hE measurable_ent,
    lintegral_prod (fun p : (Fin 2 → F) × F × F => E (ent p.1 p.2.1 p.2.2))
      (hE.comp measurable_ent).aemeasurable]
  refine lintegral_congr fun r₂ => ?_
  rw [lintegral_prod (fun q : F × F => E (ent r₂ q.1 q.2))
    ((hE.comp measurable_ent).comp measurable_prodMk_left).aemeasurable]
end GlobalTheory.CompanionTheory.GJHaar
