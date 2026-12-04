-- Prove2me | Theorems.hex_3c.hex_17.Thm_AdlerVonStengel2026_cook_unresolved
-- name    : AdlerVonStengel2026.cook_unresolved
-- status  : Proved
-- author  : @Meshaal Alenezi
-- created : 2026-12-04T07:38:19.966553+00:00
-- url     : https://prove2.me/theorems/3c174582-764d-5f18-8841-69fb456a1fde
-- title:
--   Section 7.3: an unresolved equilibrium of Dantzig's game
-- statement:
--   If $(p,t)$ is a column equilibrium of $K$ with $t=0$ and $d^\top p=0$, and $p=(k,h)$, then $k,h\ge0$, $A^\top k\ge0$, $Ah\le0$, $b^\top k=c^\top h$ and $(k,h)\ne0$; if $b^\top k>0$ then $(D)$ is infeasible, and if $b^\top k<0$ then $(P)$ is infeasible.
-- source:
--   I. Adler, B. von Stengel, Simplified Equivalence of Linear Programming and Zero-Sum Games, arXiv:2612.00930v1 (2026), Section 7.3, proof of the Cook reduction theorem

import Definitions.hex_57.hex_ce.Def_AdlerVonStengel2026_Defs
import Mathlib

namespace AdlerVonStengel2026

open Matrix

theorem cook_unresolved {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) (b : Fin m → ℝ) (c : Fin n → ℝ)
    (a : Option (Idx m n) → ℝ) (ha : IsColEq (Kmat A b c) a) (ht : a none = 0)
    (hd : dvec b c ⬝ᵥ (a ∘ some) = 0) :
    0 ≤ (fun i => a (some (Sum.inl i))) ∧ 0 ≤ (fun j => a (some (Sum.inr j))) ∧
    0 ≤ Aᵀ *ᵥ (fun i => a (some (Sum.inl i))) ∧ A *ᵥ (fun j => a (some (Sum.inr j))) ≤ 0 ∧
    b ⬝ᵥ (fun i => a (some (Sum.inl i))) = c ⬝ᵥ (fun j => a (some (Sum.inr j))) ∧
    ((fun i => a (some (Sum.inl i))) ≠ 0 ∨ (fun j => a (some (Sum.inr j))) ≠ 0) ∧
    (0 < b ⬝ᵥ (fun i => a (some (Sum.inl i))) → ¬ ∃ y, DFeas A c y) ∧
    (b ⬝ᵥ (fun i => a (some (Sum.inl i))) < 0 → ¬ ∃ x, PFeas A b x) := by sorry

end AdlerVonStengel2026
