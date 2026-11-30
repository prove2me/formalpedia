-- Prove2me | solution 1 for CohnElkies.exists_minusPolynomial_uniform_weighted_bound
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-10-19T11:37:30.968836+00:00
-- url     : https://prove2.me/submissions/c00613a5-9d1a-4952-996c-a9288ae16135

import Mathlib
import Definitions.hex_6a.hex_34.Def_SpherePacking
import Theorems.hex_c2.hex_60.Thm_CohnElkies_minusPolynomial_imaginary_norm_ge_three_beta
import Theorems.hex_35.hex_34.Thm_CohnElkies_exists_minusPolynomial_uniform_norm_ratio

set_option autoImplicit true
open CohnElkies
set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 800000
noncomputable section
open Filter Set
open scoped Topology
namespace CohnElkies
theorem _root_.solution
    {ε : ℝ} (hε : 0 < ε) :
    ∃ C : ℝ, 0 < C ∧
      ∀ u : ℝ, 1 + ε / 4 ≤ u → ∀ T : ℝ,
        ‖minusPolynomial ε
          ((T : ℂ) + Complex.I * (u : ℂ))‖ ≤
          C * (1 + |T| ^ 3) *
            ‖minusPolynomial ε (Complex.I * (u : ℂ))‖ := by
  obtain ⟨C, hC, hbound⟩ :=
    exists_minusPolynomial_uniform_norm_ratio hε
  refine ⟨C, hC, ?_⟩
  intro u hu T
  have hden : 0 <
      ‖minusPolynomial ε (Complex.I * (u : ℂ))‖ := by
    have hbeta := beta_pos hε
    have hnorm :=
      minusPolynomial_imaginary_norm_ge_three_beta hε hu
    nlinarith
  exact (div_le_iff₀ hden).mp (hbound u hu T)
end CohnElkies
