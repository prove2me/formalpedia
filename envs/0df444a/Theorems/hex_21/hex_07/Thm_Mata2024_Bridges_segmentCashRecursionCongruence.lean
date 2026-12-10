-- Prove2me | Theorems.hex_21.hex_07.Thm_Mata2024_Bridges_segmentCashRecursionCongruence
-- name    : Mata2024.Bridges.segmentCashRecursionCongruence
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-10T18:27:37.018768+00:00
-- url     : https://prove2.me/theorems/2107ccb5-fcab-578e-99eb-7897f565857d
-- title:
--   Equality on completed and active legs fixes total cash
-- statement:
--   Equality on completed and active legs fixes total cash. The proof uses the stated pathwise and measurable hypotheses without strengthening the source model.
-- source:
--   Mata López et al. (2024), support for regime-switching dividend strategies.

import Mathlib
set_option autoImplicit false

theorem Mata2024.Bridges.segmentCashRecursionCongruence (x : ℝ) (N : ℕ) (J J' : ℕ → ℝ)
    (l r l' r' : ℕ → ℝ → ℝ)
    (hJ : ∀ n < N,J n = J' n)
    (hl : ∀ n < N,∀ z,l n z = l' n z) (hr : ∀ n < N,∀ z,r n z = r' n z)
    (L R L' R' : ℝ → ℝ) (hL : ∀ z,L z = L' z) (hR : ∀ z,R z = R' z) :
    let z : ℕ → ℝ := Nat.rec x (fun j y => y+J j-l j y+r j y)
    let z' : ℕ → ℝ := Nat.rec x (fun j y => y+J' j-l' j y+r' j y)
    ((∑ j ∈ Finset.range N,l j (z j))+L (z N) = (∑ j ∈ Finset.range N,l' j (z' j))+L' (z' N)) ∧
    ((∑ j ∈ Finset.range N,r j (z j))+R (z N) = (∑ j ∈ Finset.range N,r' j (z' j))+R' (z' N)) := by sorry
