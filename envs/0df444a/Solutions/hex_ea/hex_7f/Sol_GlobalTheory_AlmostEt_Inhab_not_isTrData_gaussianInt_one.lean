-- Prove2me | solution 1 for GlobalTheory.AlmostEt.Inhab.not_isTrData_gaussianInt_one
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-28T00:51:04.246489+00:00
-- url     : https://prove2.me/submissions/609a2b02-f701-4a6e-96f8-878678202350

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
theorem _root_.solution {n : ℕ} (a b : Fin n → GaussianInt) :
    ¬ IsTrData (⊥ : Subalgebra ℤ GaussianInt) ⊤ (fun x => x + star x) a b 1 := by
  intro h
  have h1 := h.left 1 trivial
  have h2 : (2 : GaussianInt) ∣ 1 * 1 := by
    rw [← h1]
    refine Finset.dvd_sum fun i _ => Dvd.dvd.mul_left (Dvd.intro (((b i * 1).re : ℤ) : GaussianInt) ?_) _
    ext <;> simp <;> ring
  obtain ⟨c, hc⟩ := h2
  have := congrArg Zsqrtd.re hc
  simp at this
  omega
end GlobalTheory.AlmostEt.Inhab
