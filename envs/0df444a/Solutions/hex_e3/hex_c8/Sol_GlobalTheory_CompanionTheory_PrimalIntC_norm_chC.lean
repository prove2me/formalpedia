-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.PrimalIntC.norm_chC
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-06T08:24:01.297706+00:00
-- url     : https://prove2.me/submissions/9368293c-9393-4648-9248-72c76c81ac37

import Mathlib
import Definitions.hex_5c.hex_cc.Def_PositivityTheory_AutomorphicForms_PublishedInputs_CuspidalContinuity_ArchimedeanCuspidal_KFiniteVectors_LocallyConstantMajorants_GammaSplitting_ComplexMatrixMajorantIntegrable
import Definitions.hex_95.hex_7a.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_TateLocalL1
import Definitions.hex_22.hex_78.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_PrimitiveIntegrableComplex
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
open MeasureTheory Matrix
open Ad3 Ad3.K Ad3.K.LC Ad3.K.LC.C
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.PrimalIntC
namespace GlobalTheory.CompanionTheory.PrimalIntC
theorem _root_.solution (n : ℤ) (z : ℂ) (a : ℂˣ) : ‖chC n z a‖ = ‖(a : ℂ)‖ ^ (2 * z.re) := by
  have ha : 0 < ‖(a : ℂ)‖ := norm_pos_iff.2 a.ne_zero
  have h1 : ‖((a : ℂ) / (‖(a : ℂ)‖ : ℂ)) ^ n‖ = 1 := by
    rw [norm_zpow, norm_div, Complex.norm_real, norm_norm, div_self ha.ne', _root_.one_zpow]
  have h2 : ‖(((‖(a : ℂ)‖ ^ 2 : ℝ) : ℂ)) ^ z‖ = ‖(a : ℂ)‖ ^ (2 * z.re) := by
    rw [Complex.norm_cpow_eq_rpow_re_of_pos (by positivity), ← Real.rpow_natCast, ← Real.rpow_mul ha.le]
    norm_num
  unfold chC
  rw [norm_mul, h1, h2, one_mul]
end GlobalTheory.CompanionTheory.PrimalIntC
