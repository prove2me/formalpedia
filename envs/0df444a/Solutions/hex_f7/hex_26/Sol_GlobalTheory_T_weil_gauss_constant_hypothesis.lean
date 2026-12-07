-- Prove2me | solution 1 for GlobalTheory.T.weil_gauss_constant_hypothesis
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T21:59:15.196134+00:00
-- url     : https://prove2.me/submissions/71cad07e-3756-47b0-851b-362163972c4d

import Mathlib
import Definitions.hex_d8.hex_92.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_WeilGaussConstantHypothesis
import Definitions.hex_44.hex_6c.Def_PositivityTheory_AutomorphicForms_PublishedInputs_CuspidalContinuity_ArchimedeanCuspidal_KFiniteVectors_LocalWhittakerDuality_WSteps
import Definitions.hex_bc.hex_1c.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_WeilGaussConstantHypothesisStatement
import Theorems.hex_af.hex_7b.Thm_GlobalTheory_CompanionTheory_GaussLam_wGaussLam


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory Matrix GroundTheory.LocalField GroundTheory.Automorphic Ad3 Ad3.K.GL2LocalData
open scoped ValuativeRel
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : Ad3.K.GL2LocalData.WGaussLam := by
  first | exact @GlobalTheory.CompanionTheory.GaussLam.wGaussLam | exact GlobalTheory.CompanionTheory.GaussLam.wGaussLam | (intros; apply GlobalTheory.CompanionTheory.GaussLam.wGaussLam <;> assumption)
end _root_.GlobalTheory.T
