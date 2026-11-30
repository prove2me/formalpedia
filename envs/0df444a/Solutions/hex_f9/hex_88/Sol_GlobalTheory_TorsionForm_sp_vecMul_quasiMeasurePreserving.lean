-- Prove2me | solution 1 for GlobalTheory.TorsionForm.sp_vecMul_quasiMeasurePreserving
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-27T12:24:19.294966+00:00
-- url     : https://prove2.me/submissions/c56b6251-2960-427a-9882-819936b46dc9

import Mathlib
import Definitions.hex_eb.hex_7a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExtMapApply
import Definitions.hex_b5.hex_1c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FundamentalDomainSymplecticPreimage

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
open Matrix MeasureTheory Set GlobalTheory.IndefiniteRowSideFullHecke.SiegelReframe GlobalTheory.TorsionForm
open scoped ContDiff
open GlobalTheory GlobalTheory.TorsionForm
namespace GlobalTheory.TorsionForm
theorem _root_.solution {g : ℕ} (γ : Sp g) :
    Measure.QuasiMeasurePreserving (fun x : Fl g => x ᵥ* γ.mat) volume volume := by
  have h : γ.mat * (γ⁻¹).mat = 1 := congrArg Subtype.val (mul_inv_cancel γ)
  have hd : (γ.mat).det ≠ 0 := by
    intro h0
    have := congrArg Matrix.det h
    rw [Matrix.det_mul, h0, zero_mul, Matrix.det_one] at this
    exact zero_ne_one this
  have hdet : LinearMap.det (Matrix.toLin' (γ.mat)ᵀ) ≠ 0 := by
    rw [LinearMap.det_toLin', Matrix.det_transpose]; exact hd
  have := Measure.LinearMap.quasiMeasurePreserving (volume : Measure (Fl g)) _ hdet
  convert this using 1
  funext x
  rw [Matrix.toLin'_apply, Matrix.mulVec_transpose]
end GlobalTheory.TorsionForm
