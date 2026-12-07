-- Prove2me | solution 1 for GlobalTheory.T.weil_representation_whittaker_hypothesis
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-07T01:15:12.367044+00:00
-- url     : https://prove2.me/submissions/e1c7292d-13de-4fe7-9d3d-a7c92b545a32

import Mathlib
import Definitions.hex_44.hex_6c.Def_PositivityTheory_AutomorphicForms_PublishedInputs_CuspidalContinuity_ArchimedeanCuspidal_KFiniteVectors_LocalWhittakerDuality_WSteps
import Definitions.hex_03.hex_d2.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_WeilRepresentationWhittakerHypothesis
import Definitions.hex_f3.hex_73.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_WeilRepresentationWhittakerHypothesisStatement
import Theorems.hex_2c.hex_54.Thm_GlobalTheory_CompanionTheory_SplitRep_gauss_step
import Theorems.hex_b2.hex_89.Thm_GlobalTheory_CompanionTheory_SplitRep_rep_w
import Theorems.hex_9c.hex_5e.Thm_GlobalTheory_CompanionTheory_WeilRepW_gauss_step
import Theorems.hex_a0.hex_f9.Thm_GlobalTheory_CompanionTheory_WeilRepW_lam_mul_self
import Theorems.hex_65.hex_02.Thm_GlobalTheory_CompanionTheory_WeilRepW_lam_sq
import Theorems.hex_7f.hex_90.Thm_GlobalTheory_CompanionTheory_WeilRepW_rep_w
import Theorems.hex_d9.hex_99.Thm_GlobalTheory_CompanionTheory_WeilRepW_wRepW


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
namespace _root_.GlobalTheory.T
theorem _root_.solution : Ad3.K.GL2LocalData.WRepW := by
  first | exact @GlobalTheory.CompanionTheory.WeilRepW.wRepW | exact GlobalTheory.CompanionTheory.WeilRepW.wRepW | (intros; apply GlobalTheory.CompanionTheory.WeilRepW.wRepW <;> assumption) | exact @GlobalTheory.CompanionTheory.WeilRepW.wRepW | exact GlobalTheory.CompanionTheory.WeilRepW.wRepW | (intros; apply GlobalTheory.CompanionTheory.WeilRepW.wRepW <;> assumption) | exact @GlobalTheory.CompanionTheory.WeilRepW.rep_w | exact GlobalTheory.CompanionTheory.WeilRepW.rep_w | (intros; apply GlobalTheory.CompanionTheory.WeilRepW.rep_w <;> assumption) | exact @GlobalTheory.CompanionTheory.WeilRepW.gauss_step | exact GlobalTheory.CompanionTheory.WeilRepW.gauss_step | (intros; apply GlobalTheory.CompanionTheory.WeilRepW.gauss_step <;> assumption) | exact @GlobalTheory.CompanionTheory.WeilRepW.lam_mul_self | exact GlobalTheory.CompanionTheory.WeilRepW.lam_mul_self | (intros; apply GlobalTheory.CompanionTheory.WeilRepW.lam_mul_self <;> assumption) | exact @GlobalTheory.CompanionTheory.WeilRepW.lam_sq | exact GlobalTheory.CompanionTheory.WeilRepW.lam_sq | (intros; apply GlobalTheory.CompanionTheory.WeilRepW.lam_sq <;> assumption)
end _root_.GlobalTheory.T
