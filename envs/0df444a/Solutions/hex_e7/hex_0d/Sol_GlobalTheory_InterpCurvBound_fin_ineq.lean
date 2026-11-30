-- Prove2me | solution 1 for GlobalTheory.InterpCurvBound.fin_ineq
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-27T11:29:32.959925+00:00
-- url     : https://prove2.me/submissions/270af5ba-ebc2-4f38-8327-b5f94ff63e6f

import Mathlib
import Definitions.hex_55.hex_98.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_WeightBoundConst
import Definitions.hex_b8.hex_11.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ChernCurvatureHermitianFormulaStatement
import Definitions.hex_a8.hex_e7.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_InterpolatedConnectionDifferenceStatement
import Definitions.hex_96.hex_d2.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DdbarFormInterpolatedHermitianStatement
import Definitions.hex_ea.hex_2b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_InterpolatedFormConstantFormulaStatement
import Definitions.hex_8e.hex_74.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_InterpolatedFormDichotomyStatement
import Definitions.hex_ae.hex_e5.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_InterpolationPositiveFrameStatement
import Definitions.hex_d0.hex_f3.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_InterpolatedMetricCurvatureBound

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix Filter Topology Set GlobalTheory.HermFrame GlobalTheory.IndefiniteRowSideFullHecke.HermitianInterpolation GlobalTheory.InterpCurv
open scoped ComplexOrder ContDiff
noncomputable section
open GlobalTheory GlobalTheory.InterpCurvBound
namespace GlobalTheory.InterpCurvBound
theorem _root_.solution {x y w : ℂ} {σ a b c₀ c₃ k M : ℝ} (hσ0 : 0 ≤ σ) (hσ1 : σ ≤ 1) (ha : 0 ≤ a)
    (hb : 0 ≤ b) (hM : 0 ≤ M) (hx : ‖x‖ ≤ c₀ * M * a) (hy : ‖y‖ ≤ c₃ * M * b)
    (hw : |w.re| ≤ k * M * ((1 - σ) * a + σ * b)) :
    |((((1 - σ : ℝ) : ℂ) * x + (σ : ℂ) * y + w).re)| ≤ (|c₀| + |c₃| + k) * M * ((1 - σ) * a + σ * b) := by
  rw [Complex.add_re, Complex.add_re, Complex.re_ofReal_mul, Complex.re_ofReal_mul]
  have h1 : |x.re| ≤ |c₀| * M * a := (Complex.abs_re_le_norm x).trans (hx.trans
    (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (le_abs_self _) hM) ha))
  have h2 : |y.re| ≤ |c₃| * M * b := (Complex.abs_re_le_norm y).trans (hy.trans
    (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (le_abs_self _) hM) hb))
  have hs' : 0 ≤ 1 - σ := by linarith
  have h3 : |(1 - σ) * x.re + σ * y.re + w.re| ≤ (1 - σ) * |x.re| + σ * |y.re| + |w.re| := by
    refine (abs_add_three _ _ _).trans ?_
    rw [abs_mul, abs_mul, abs_of_nonneg hs', abs_of_nonneg hσ0]
  have e1 : (1 - σ) * |x.re| ≤ |c₀| * M * ((1 - σ) * a + σ * b) := by
    have : 0 ≤ |c₀| * M * (σ * b) := by positivity
    have : (1 - σ) * |x.re| ≤ (1 - σ) * (|c₀| * M * a) := mul_le_mul_of_nonneg_left h1 hs'
    nlinarith
  have e2 : σ * |y.re| ≤ |c₃| * M * ((1 - σ) * a + σ * b) := by
    have : 0 ≤ |c₃| * M * ((1 - σ) * a) := by positivity
    have : σ * |y.re| ≤ σ * (|c₃| * M * b) := mul_le_mul_of_nonneg_left h2 hσ0
    nlinarith
  nlinarith
end GlobalTheory.InterpCurvBound
