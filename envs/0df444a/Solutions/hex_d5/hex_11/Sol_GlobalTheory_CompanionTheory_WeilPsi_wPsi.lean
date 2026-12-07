-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.WeilPsi.wPsi
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T08:38:40.722894+00:00
-- url     : https://prove2.me/submissions/8f77fa13-911b-484f-934d-d09f2ce494c1

import Mathlib
import Definitions.hex_44.hex_6c.Def_PositivityTheory_AutomorphicForms_PublishedInputs_CuspidalContinuity_ArchimedeanCuspidal_KFiniteVectors_LocalWhittakerDuality_WSteps
import Definitions.hex_1c.hex_4f.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_WeilAdditiveCharacterHypothesis
import Theorems.hex_4e.hex_db.Thm_GlobalTheory_CompanionTheory_WeilPsi_weil_whittaker_unipotent_equivariance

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
namespace GlobalTheory.CompanionTheory.WeilPsi
theorem _root_.solution : Ad3.K.GL2LocalData.WPsi := by
  unfold Ad3.K.GL2LocalData.WPsi Ad3.K.GL2LocalData.ForEF
  intro F _ _ _ _ _ _ _ χ _ _ E _ _ _ _ _ _ _ _ _ σ _ η _ c Φ x g
  exact weil_whittaker_unipotent_equivariance χ σ _ _ c Φ x g
end GlobalTheory.CompanionTheory.WeilPsi
