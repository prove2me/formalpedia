-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.GodementFE.aestronglyMeasurable_whittakerGL2_diag
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T18:15:07.539732+00:00
-- url     : https://prove2.me/submissions/a1dbaf9e-4e3e-45d1-b86e-bd8766f0ff7b

import Mathlib
import Definitions.hex_5c.hex_cc.Def_PositivityTheory_AutomorphicForms_PublishedInputs_CuspidalContinuity_ArchimedeanCuspidal_KFiniteVectors_LocallyConstantMajorants_GammaSplitting_ComplexMatrixMajorantIntegrable
import Definitions.hex_77.hex_ea.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_IntegrableMulCIff
import Definitions.hex_63.hex_8f.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_AestronglyMeasurableWhittakerDiagUnits
import Theorems.hex_33.hex_3f.Thm_GlobalTheory_CompanionTheory_GodementFE_stronglyMeasurable_whittakerGL2_diag

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory Matrix
open Ad3.K Ad3.K.LC Ad3.K.LC.C GlobalTheory.CompanionTheory.GodementFE
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.GodementFE
namespace GlobalTheory.CompanionTheory.GodementFE
theorem _root_.solution : ∀ (k : ℕ) (f : SchwartzMap (Fin 2 → ℂ) ℂ) (g : Matrix (Fin 2) (Fin 2) ℂ),
    AEStronglyMeasurable (fun a : ℂˣ => W2 k f (d2 a * g)) mulC := fun k f g =>
  ((stronglyMeasurable_whittakerGL2_diag k f g).comp_measurable val_measEmb.measurable).aestronglyMeasurable
end GlobalTheory.CompanionTheory.GodementFE
