-- Prove2me | Theorems.hex_16.hex_ed.Thm_Young_Hybrid_outer_mul
-- name    : Young.Hybrid.outer_mul
-- status  : Proved
-- author  : @Rasmus Østergaard
-- created : 2026-12-17T16:20:45.458282+00:00
-- url     : https://prove2.me/theorems/16ed4e15-13f1-531a-9592-6fcbb2632989
-- title:
--   The fibres of the outer tuple
-- statement:
--   **The fibres of the outer tuple**: if $(a, X_1X_2) = (b, X_1X_2) = (a, b) = 1$, then $(a X_1, b X_2)$ has the same outer tuple as $(q_1, q_2)$, and its coprime parts are $a$ and $b$.
--
--   **Role.** Part of the Lean formalisation of M. P. Young, *The large sieve for self-dual Eisenstein series of varying levels*, Acta Arith. (2024), arXiv:2208.03358, module `QSplit`.
-- source:
--   https://github.com/RasmusRahbekOestergaard-New/ErdosMath/blob/b193a61cf816dd758b6a55b000b3be0569e3005a/Young/Young/Hybrid/QSplit.lean#L176-L219

import Definitions.hex_e4.hex_f5.Def_Young_Hybrid_QSplit
import Mathlib

open Finset
open Young
open Young.Hybrid

theorem Young.Hybrid.outer_mul {q₁ q₂ a b : ℕ} (ha : a ≠ 0) (hb : b ≠ 0)
    (hax : Nat.Coprime a (oX₁ (outer q₁ q₂) * oX₂ (outer q₁ q₂)))
    (hbx : Nat.Coprime b (oX₁ (outer q₁ q₂) * oX₂ (outer q₁ q₂))) (hab : Nat.Coprime a b) :
    outer (a * oX₁ (outer q₁ q₂)) (b * oX₂ (outer q₁ q₂)) = outer q₁ q₂ ∧
      qO (a * oX₁ (outer q₁ q₂)) (b * oX₂ (outer q₁ q₂)) = a ∧
      qO (b * oX₂ (outer q₁ q₂)) (a * oX₁ (outer q₁ q₂)) = b := by sorry
