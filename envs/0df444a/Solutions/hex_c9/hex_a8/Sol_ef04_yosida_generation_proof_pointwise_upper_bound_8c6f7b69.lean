-- Prove2me | solution 1 for ef04_yosida_generation_proof_pointwise_upper_bound_8c6f7b69
-- status  : ACCEPTED   (prove)
-- author  : @Yasufumi Nakata
-- created : 2026-12-03T00:52:57.475629+00:00
-- url     : https://prove2.me/submissions/e61b3859-ce91-44a6-b92c-42e65f94b8b4

import Definitions.hex_2f.hex_a1.Def_auto_M04_6e37b463_UniformBoundedFunction

set_option autoImplicit false
open EthierKurtz
open scoped Topology

theorem solution
    {E : Type*}
    (A A' : Submodule ℝ (UniformBoundedFunction E × UniformBoundedFunction E))
    (hsub : A' ≤ A)
    (hdiss : ∀ fg ∈ A, ∀ a : ℝ, 0 < a →
      a * ‖fg.1‖ ≤ ‖a • fg.1 - fg.2‖)
    (L : Submodule ℝ (UniformBoundedFunction E))
    (hrange : ∃ a : ℝ, 0 < a ∧
      closure ((fun fg : UniformBoundedFunction E × UniformBoundedFunction E =>
        a • fg.1 - fg.2) '' (A' : Set _)) = (L : Set _) ∧
      closure ((fun fg : UniformBoundedFunction E × UniformBoundedFunction E =>
        fg.1) '' (A' : Set _)) = (L : Set (UniformBoundedFunction E))) 
    : ∀ b : ℝ, 0 < b →
      ∀ fg1 fg2 : UniformBoundedFunction E × UniformBoundedFunction E,
      ∀ h1 : fg1 ∈ A', ∀ h2 : fg2 ∈ A',
        b * ‖fg1.1 - fg2.1‖ ≤
          ‖(b • fg1.1 - fg1.2) - (b • fg2.1 - fg2.2)‖ := by
  intro b hb fg1 fg2 h1 h2
  have h := hdiss (fg1 - fg2) (hsub (A'.sub_mem h1 h2)) b hb
  change b * ‖fg1.1 - fg2.1‖ ≤ ‖b • (fg1.1 - fg2.1) - (fg1.2 - fg2.2)‖ at h
  simpa only [smul_sub, sub_sub_sub_comm] using h

