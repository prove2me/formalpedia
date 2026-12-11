-- Prove2me | Theorems.hex_32.hex_6d.Thm_Casey2026_lemma5
-- name    : Casey2026.lemma5
-- status  : Proved
-- author  : @Meshaal Alenezi
-- created : 2026-12-09T19:51:31.9361+00:00
-- url     : https://prove2.me/theorems/326d72cf-1d5d-5f65-ad1b-6988ebe9ba13
-- title:
--   Lemma 5: Core+ with payments bounded by remainders
-- statement:
--   $W$ satisfies Core+ if and only if some payment system supporting $W$ is capped, has $p_{i,c}\le r_i$ for all $i,c$, and has $\sum_{i\in N_c}r_i<n/k$ for all $c\notin W$.
-- source:
--   M. M. Casey, Two Paths to Core+, arXiv:2612.06283v1 (2026), Lemma 5

import Definitions.hex_5b.hex_7d.Def_Casey2026_Defs
import Mathlib

namespace Casey2026

theorem lemma5 {V C : Type*} [Fintype V] [Fintype C] [DecidableEq C] (E : Election V C) (W : Finset C) :
    CorePlus E W ↔
      ∃ P, Supports E P W ∧ Capped E P W ∧ (∀ i c, P.pay i c ≤ P.rem i) ∧
        ∀ c ∉ W, ∑ i ∈ approversIn E Finset.univ c, P.rem i < quota E := by sorry

end Casey2026
