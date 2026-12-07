-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.TateC.norm_cF
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T08:21:29.702675+00:00
-- url     : https://prove2.me/submissions/8486f802-2767-407c-ae00-3754aecd79eb

import Mathlib
import Definitions.hex_c1.hex_bd.Def_PositivityTheory_AutomorphicForms_PublishedInputs_CuspidalContinuity_ArchimedeanCuspidal_KFiniteVectors_LocallyConstantMajorants_GammaSplitting_FunctionalEquationGL2GL1Complex
import Definitions.hex_42.hex_99.Def_GroundTheory_GlobalFields_TateThesis_GaussianComplexFourier
import Definitions.hex_95.hex_7a.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_TateLocalL1
import Theorems.hex_65.hex_31.Thm_GroundTheory_LocalField_Abstract_norm_norm


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MeasureTheory Complex Ad3.K Ad3.K.LC Ad3.K.LC.C
open scoped Real
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.TateC
namespace GlobalTheory.CompanionTheory.TateC
theorem _root_.solution {x : ℂ} (hx : x ≠ 0) (n : ℤ) (s : ℂ) : ‖cF n s x‖ = (‖x‖ ^ 2) ^ s.re := by
  have hn : ‖x‖ ≠ 0 := norm_ne_zero_iff.2 hx
  have hp : 0 < ‖x‖ ^ 2 := by positivity
  have h1 : ‖x / (‖x‖ : ℂ)‖ = 1 := by
    rw [norm_div, Complex.norm_real, norm_norm, div_self hn]
  rw [cF, norm_mul, norm_zpow, h1, one_zpow, one_mul, Complex.norm_cpow_eq_rpow_re_of_pos hp]
end GlobalTheory.CompanionTheory.TateC
