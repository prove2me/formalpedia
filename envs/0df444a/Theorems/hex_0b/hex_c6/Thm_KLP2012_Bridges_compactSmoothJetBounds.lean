-- Prove2me | Theorems.hex_0b.hex_c6.Thm_KLP2012_Bridges_compactSmoothJetBounds
-- name    : KLP2012.Bridges.compactSmoothJetBounds
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-13T17:49:47.664399+00:00
-- url     : https://prove2.me/theorems/0bc62a73-4ae2-5e8e-9a36-150c53883f8a
-- title:
--   Compact smooth test functions have global bounded Lipschitz first jet
-- statement:
--   Compact support bounds the first two derivatives, and the mean-value inequality yields the Lipschitz derivative bound.
-- source:
--   Kyprianou, Loeffen and Pérez (2012), https://arxiv.org/abs/1008.2363

import Mathlib
open Set
open scoped Topology ContDiff
noncomputable section
set_option autoImplicit false

theorem KLP2012.Bridges.compactSmoothJetBounds (f : ℝ → ℝ) (hC : ContDiff ℝ 2 f) (hSupport : HasCompactSupport f)
    (R : ℝ) :
    ∃ M L R' : ℝ,
      0≤M ∧ 0≤L ∧ max 0 R < R' ∧ (∀ x,‖deriv f x‖≤M) ∧
      (∀ y z : ℝ,‖deriv f y-deriv f z‖≤L*‖y-z‖) ∧
      (∀ y≥R',f y=0)  := by sorry
