-- Prove2me | solution 1 for ElliottHalberstam.ehLevelPsi_of_nonpos
-- status  : ACCEPTED   (prove)
-- author  : @Rasmus Østergaard
-- created : 2026-12-13T13:08:55.128117+00:00
-- url     : https://prove2.me/submissions/83f39c85-444e-4c98-95a6-b1cd6da1b5ed

import Mathlib
import Definitions.hex_cf.hex_7f.Def_EH_Basic

section
open Finset Real ArithmeticFunction

namespace ElliottHalberstam

theorem EPsi_one (x : ℝ) : EPsi x 1 = 0 := by
  have h (a : ZMod 1) : psiMod x 1 a = Chebyshev.psi x := by
    rw [psiMod, filter_true_of_mem fun p _ ↦ Subsingleton.elim _ _, Chebyshev.psi]
  simp [EPsi, h]

end ElliottHalberstam
end

open Finset Real ArithmeticFunction
open ElliottHalberstam
theorem solution {θ : ℝ} (hθ : θ ≤ 0) : EHLevelPsi θ := by
  intro A _
  refine ⟨1, one_pos, fun x hx ↦ ?_⟩
  have hfl : ⌊x ^ θ⌋₊ ≤ 1 :=
    Nat.floor_le_one_of_le_one (rpow_le_one_of_one_le_of_nonpos (by linarith) hθ)
  have hsum : ∑ q ∈ Icc 1 ⌊x ^ θ⌋₊, EPsi x q = 0 := by
    refine sum_eq_zero fun q hq ↦ ?_
    obtain rfl : q = 1 := by simp only [mem_Icc] at hq; omega
    exact EPsi_one x
  rw [hsum]
  have : (0 : ℝ) < Real.log x := Real.log_pos (by linarith)
  have : (0 : ℝ) < x := by linarith
  positivity
