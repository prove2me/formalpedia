-- Prove2me | solution 1 for Noba2021.Bridges.positiveAverageIncreasesSmoothness
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-09T17:17:09.41414+00:00
-- url     : https://prove2.me/submissions/74ee883b-936e-408d-bcdb-9528ea235a03

import Theorems.hex_f4.hex_fd.Thm_Noba2021_Bridges_positiveIntervalAverageDerivative
import Mathlib
open MeasureTheory Set Filter
set_option autoImplicit false

theorem solution (f : ℝ → ℝ) (ε : ℝ) (n : ℕ) (hf : ContDiff ℝ n f) :
    let A (x : ℝ) := (∫ s in ε..2*ε, f (x+s))/ε
    ContDiff ℝ (n+1:ℕ) A := by
  dsimp only
  let A (x : ℝ) := (∫ s in ε..2*ε, f (x+s))/ε
  have H := (Noba2021.Bridges.positiveIntervalAverageDerivative f ε hf.continuous).1
  have hD : deriv A = fun x => (f (x+2*ε)-f (x+ε))/ε := funext (fun x => (H x).deriv)
  have hC (a : ℝ) : ContDiff ℝ n (fun x : ℝ => f (x+a)) :=
    hf.comp (show ContDiff ℝ n (fun x : ℝ => x+a) from contDiff_id.add contDiff_const)
  change ContDiff ℝ (↑n+1) A
  refine contDiff_succ_iff_deriv.mpr ⟨fun x => (H x).differentiableAt,by simp,?_⟩
  rw [hD]
  exact ((hC (2*ε)).sub (hC ε)).div_const ε
