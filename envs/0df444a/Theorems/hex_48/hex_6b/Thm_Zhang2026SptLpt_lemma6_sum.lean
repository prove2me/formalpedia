-- Prove2me | Theorems.hex_48.hex_6b.Thm_Zhang2026SptLpt_lemma6_sum
-- name    : Zhang2026SptLpt.lemma6_sum
-- status  : Proved
-- author  : @Meshaal Alenezi
-- created : 2026-12-13T15:05:11.816372+00:00
-- url     : https://prove2.me/theorems/486bd689-9d4b-56ff-a149-ffe1d1d1011b
-- title:
--   Lemma 6: S_H F(σ) <= sum_j (n - j + h) p_j
-- statement:
--   For positive speeds and jobs indexed in nondecreasing order of size, every equilibrium satisfies S_H F(σ) <= sum_j (n - j + h) p_j (paper indexing).
-- source:
--   L. Zhang, The price of anarchy in scheduling games under mixed SPT-LPT coordination mechanisms: Exact and speed-dependent bounds, arXiv:2612.13182 (2026), Section 6.2, proof of Lemma 6

import Definitions.hex_1f.hex_8f.Def_Zhang2026SptLpt_Defs
import Mathlib

namespace Zhang2026SptLpt

open Finset Filter Topology

theorem lemma6_sum {n m : ℕ} (s : Fin m → ℝ) (h : ℕ) (hs : ∀ i, 0 < s i) (p : Fin n → ℝ)
    (hp : ∀ j, 0 < p j) (hpm : Monotone p) (σ : Fin n → Fin m) (hσ : IsNE p s h σ) :
    (∑ i ∈ univ.filter (fun i : Fin m => (i : ℕ) < h), s i) * totalCT p s h σ ≤
      ∑ j : Fin n, ((n : ℝ) - 1 - (j : ℕ) + h) * p j := by
  sorry

end Zhang2026SptLpt
