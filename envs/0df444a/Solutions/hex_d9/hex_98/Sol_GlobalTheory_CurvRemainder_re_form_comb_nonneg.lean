-- Prove2me | solution 1 for GlobalTheory.CurvRemainder.re_form_comb_nonneg
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-27T10:59:48.1848+00:00
-- url     : https://prove2.me/submissions/c562b7fb-ceb3-49c4-a0cc-6533ffb825f6

import Definitions.hex_55.hex_98.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_WeightBoundConst
import Definitions.hex_ac.hex_f4.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_InterpolatedFormDichotomy
import Theorems.hex_4a.hex_44.Thm_GlobalTheory_CurvRemainder_re_form_comb
import Theorems.hex_49.hex_cb.Thm_GlobalTheory_CurvRemainder_re_form_nonneg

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
open GlobalTheory GlobalTheory.CurvRemainder
open ComplexConjugate
variable {n : Type} [Fintype n]
namespace GlobalTheory.CurvRemainder
theorem _root_.solution {P₀ P : Matrix n n ℂ} (h₀ : P₀.PosSemidef) (h₁ : P.PosSemidef)
    {σ : ℝ} (hσ0 : 0 ≤ σ) (hσ1 : σ ≤ 1) (x : n → ℂ) :
    0 ≤ (form (((1 - σ : ℝ) : ℂ) • P₀ + (σ : ℂ) • P) x x).re := by
  rw [re_form_comb]
  exact add_nonneg (mul_nonneg (by linarith) (re_form_nonneg h₀ x))
    (mul_nonneg hσ0 (re_form_nonneg h₁ x))
end GlobalTheory.CurvRemainder
