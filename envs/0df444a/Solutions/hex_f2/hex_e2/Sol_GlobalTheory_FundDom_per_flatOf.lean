-- Prove2me | solution 1 for GlobalTheory.FundDom.per_flatOf
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-27T10:54:04.021042+00:00
-- url     : https://prove2.me/submissions/115c9533-1bed-4ad7-97a0-c1e7d61b05fb

import Mathlib
import Definitions.hex_43.hex_d6.Def_Development_AbelianVarietyTheory_BlockTheory_DivisorBase_SiegelReframe
import Definitions.hex_48.hex_54.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TorusFundamentalDomainCovers

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix MeasureTheory GlobalTheory.IndefiniteRowSideFullHecke.SiegelReframe
open scoped Real ContDiff
open GlobalTheory GlobalTheory.FundDom
namespace GlobalTheory.FundDom
theorem _root_.solution {g : ℕ} (A : Matrix (Fin g) (Fin g) ℂ) (hA : (A.map Complex.im).det ≠ 0)
    (z : Fin g → ℂ) : per A (flatOf A z) = z := by
  have hinv : (A.map Complex.im)⁻¹ * A.map Complex.im = 1 :=
    Matrix.nonsing_inv_mul _ (isUnit_iff_ne_zero.2 hA)
  set p : Fin g → ℝ := (fun i => (z i).im) ᵥ* (A.map Complex.im)⁻¹ with hp
  have hpi : p ᵥ* A.map Complex.im = fun i => (z i).im := by
    rw [hp, Matrix.vecMul_vecMul, hinv, Matrix.vecMul_one]
  funext i
  apply Complex.ext
  · simp only [per, flatOf, Sum.elim_inl, Sum.elim_inr, ← hp, Pi.add_apply, Complex.add_re,
      Complex.ofReal_re, Pi.sub_apply]
    simp only [Matrix.vecMul, dotProduct, Complex.re_sum, Complex.re_ofReal_mul,
      Matrix.map_apply]
    ring
  · have := congrFun hpi i
    simp only [per, flatOf, Sum.elim_inl, Sum.elim_inr, ← hp, Pi.add_apply, Complex.add_im,
      Complex.ofReal_im, add_zero]
    simp only [Matrix.vecMul, dotProduct, Complex.im_sum, Complex.im_ofReal_mul,
      Matrix.map_apply] at this ⊢
    exact this
end GlobalTheory.FundDom
