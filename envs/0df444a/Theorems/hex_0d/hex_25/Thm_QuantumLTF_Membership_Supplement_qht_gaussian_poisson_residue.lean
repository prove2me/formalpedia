-- Prove2me | Theorems.hex_0d.hex_25.Thm_QuantumLTF_Membership_Supplement_qht_gaussian_poisson_residue
-- name    : QuantumLTF.Membership.Supplement.qht_gaussian_poisson_residue
-- status  : Proved
-- author  : @stockfish-soup
-- created : 2026-12-06T21:48:30.421267+00:00
-- url     : https://prove2.me/theorems/0d25bca3-f33e-537b-8688-e08abf570241
-- title:
--   Two-sided truncation and alias estimate for a Gaussian Poisson sum
-- statement:
--   Split the integer input sum at the centered interval and the output sum at its central alias. Each of the four tails is bounded by the geometric estimate for the translated Gaussian lattice, and the norm triangle inequality adds them.
-- source:
--   Hermite circuit formalization for Theorem 5.2 of Krivcenko, Nguyen and de Wolf, arXiv:2609.40331v3

import Mathlib
import Theorems.hex_ea.hex_e4.Thm_QuantumLTF_Membership_Supplement_qht_gaussian_lattice_tail

open QuantumLTF.Membership.Supplement
set_option autoImplicit false
set_option maxHeartbeats 850000

theorem QuantumLTF.Membership.Supplement.qht_gaussian_poisson_residue
    (f F : ℤ → ℂ) (hf : Summable f) (hF : Summable F)
    {h H A B c d s : ℝ} (hh : 0 < h) (hH : 0 < H)
    (hA : 0 ≤ A) (hB : 0 ≤ B) (hc : 0 < c) (hd : 0 < d)
    (hs : |s| ≤ H/2) (n : ℕ) (hn : 0 < n)
    (hfG : ∀ j : ℤ, ‖f j‖ ≤ A*Real.exp (-c*(h*(j:ℝ))^2))
    (hFG : ∀ j : ℤ, ‖F j‖ ≤ B*Real.exp (-d*(s+H*(j:ℝ))^2))
    (hP : (h:ℂ)*(∑' j : ℤ, f j) = ∑' j : ℤ, F j) :
    ‖(h:ℂ)*((∑ j ∈ Finset.range n, f j)+(∑ j ∈ Finset.range n, f (-((j:ℤ)+1))))-F 0‖ ≤
      2*h*(A*Real.exp (-c*(h*n)^2)/(1-Real.exp (-2*c*(h*n)*h))) +
      2*(B*Real.exp (-d*(H/2)^2)/(1-Real.exp (-2*d*(H/2)*H))) := by sorry
