-- Prove2me | solution 1 for GlobalTheory.TranslFlat.flatOf_add_per
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-27T12:41:56.310812+00:00
-- url     : https://prove2.me/submissions/b1522c91-7cdc-4adb-b793-f232304a5fb4

import Mathlib
import Definitions.hex_43.hex_d6.Def_Development_AbelianVarietyTheory_BlockTheory_DivisorBase_SiegelReframe
import Definitions.hex_45.hex_8d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TranslationPreservesFlatForm
import Theorems.hex_88.hex_8b.Thm_GlobalTheory_TranslFlat_im_per
import Theorems.hex_10.hex_dc.Thm_GlobalTheory_TranslFlat_re_per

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
noncomputable section
open GlobalTheory GlobalTheory.TranslFlat
variable {g : ℕ} {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
namespace GlobalTheory.TranslFlat
theorem _root_.solution (τ : Matrix (Fin g) (Fin g) ℂ) (h : IsUnit (τ.map Complex.im).det)
    (z : Fin g → ℂ) (x : Fl g) : flatOf τ (z + per τ x) = flatOf τ z + x := by
  have hi : (fun i => (z i + per τ x i).im) = (fun i => (z i).im) + (fun i => (per τ x i).im) := by
    ext i; simp
  have hinv : (τ.map Complex.im) * (τ.map Complex.im)⁻¹ = 1 := Matrix.mul_nonsing_inv _ h
  have hp : ((fun i => x (Sum.inl i)) ᵥ* τ.map Complex.im) ᵥ* (τ.map Complex.im)⁻¹ = fun i => x (Sum.inl i) := by
    rw [Matrix.vecMul_vecMul, hinv, Matrix.vecMul_one]
  ext (i | i)
  · simp only [flatOf, Pi.add_apply, Sum.elim_inl]
    rw [hi, im_per, Matrix.add_vecMul, hp, Pi.add_apply]
  · simp only [flatOf, Pi.add_apply, Sum.elim_inr, Pi.sub_apply]
    rw [hi, im_per, Matrix.add_vecMul, hp, Matrix.add_vecMul, Pi.add_apply, Complex.add_re,
      show (per τ x i).re = (fun i => (per τ x i).re) i from rfl, re_per]
    simp only [Pi.add_apply]
    ring
end GlobalTheory.TranslFlat
