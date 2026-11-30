-- Prove2me | solution 1 for GlobalTheory.AlmostEt.Inhab.isTrData_gaussianInt
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-28T00:51:31.201154+00:00
-- url     : https://prove2.me/submissions/08787de8-40ff-4e56-8ff3-7021987b1d53

import Mathlib
import Definitions.hex_6a.hex_90.Def_Development_AbelianVarietyTheory_Definitions_Foundations_NotCoboundaryConstantOne
import Definitions.hex_07.hex_ee.Def_Development_AbelianVarietyTheory_Definitions_Foundations_NotIsTrDataGaussianIntOne

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.AlmostEt GlobalTheory.AlmostEt.Inhab
namespace GlobalTheory.AlmostEt.Inhab
theorem _root_.solution :
    IsTrData (⊥ : Subalgebra ℤ GaussianInt) ⊤ (fun x => x + star x)
      ![1, ⟨0, 1⟩] ![1, ⟨0, -1⟩] 2 where
  le := bot_le
  e_mem := by rw [Algebra.mem_bot]; exact ⟨2, by simp⟩
  a_mem := fun _ => trivial
  b_mem := fun _ => trivial
  tr_mem := fun x _ => by
    rw [Algebra.mem_bot]; exact ⟨2 * x.re, by ext <;> simp <;> ring⟩
  tr_add := fun x _ y _ => by rw [star_add]; ring
  tr_mul := fun β hβ x _ => by
    rw [Algebra.mem_bot] at hβ; obtain ⟨n, rfl⟩ := hβ
    ext <;> simp <;> ring
  left := fun x _ => by ext <;> simp [Fin.sum_univ_two] <;> ring
  right := fun x _ => by ext <;> simp [Fin.sum_univ_two] <;> ring
  sum := by ext <;> simp [Fin.sum_univ_two]
end GlobalTheory.AlmostEt.Inhab
