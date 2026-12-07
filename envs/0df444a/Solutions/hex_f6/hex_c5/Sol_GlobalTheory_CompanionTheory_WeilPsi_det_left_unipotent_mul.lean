-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.WeilPsi.det_left_unipotent_mul
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T08:30:27.418202+00:00
-- url     : https://prove2.me/submissions/e37b8a1e-fbc4-4cf3-960a-42552344ba1b

import Mathlib
import Definitions.hex_44.hex_6c.Def_PositivityTheory_AutomorphicForms_PublishedInputs_CuspidalContinuity_ArchimedeanCuspidal_KFiniteVectors_LocalWhittakerDuality_WSteps
import Definitions.hex_1c.hex_4f.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_WeilAdditiveCharacterHypothesis
import Theorems.hex_ab.hex_10.Thm_GlobalTheory_CompanionTheory_WeilPsi_unipotent_mul_val_real

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MeasureTheory Matrix GroundTheory.LocalField GroundTheory.Automorphic Ad3 Ad3.K.GL2LocalData
open scoped ValuativeRel
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.WeilPsi
variable {F : Type} [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
  [MeasurableSpace F] [BorelSpace F]
variable {E : Type} [CommRing E] [Algebra F E] [TopologicalSpace E] [MeasurableSpace E]
namespace GlobalTheory.CompanionTheory.WeilPsi
theorem _root_.solution (x : F) (g : GL (Fin 2) F) : ((uni2 x * g).val).det = (g.val).det := by
  rw [unipotent_mul_val_real, Matrix.det_fin_two_of, Matrix.det_fin_two g.val]
  ring
end GlobalTheory.CompanionTheory.WeilPsi
