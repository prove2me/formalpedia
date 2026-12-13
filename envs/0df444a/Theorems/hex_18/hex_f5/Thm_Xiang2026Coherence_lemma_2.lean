-- Prove2me | Theorems.hex_18.hex_f5.Thm_Xiang2026Coherence_lemma_2
-- name    : Xiang2026Coherence.lemma_2
-- status  : Proved
-- author  : @Meshaal Alenezi
-- created : 2026-12-13T18:01:09.943049+00:00
-- url     : https://prove2.me/theorems/18f53891-4028-549d-8765-cf5e060212f7
-- title:
--   Lemma 2: |g(r, s)| ≤ 2 on the box
-- statement:
--   For r, s in [-1,1]^n, |g(r, s)| ≤ 2.
-- source:
--   Y. Xiang, The single-particle coherence witness in networks: exact classical bound and product-branch hierarchy, arXiv:2612.15921 (2026), Lemma 2

import Definitions.hex_36.hex_69.Def_Xiang2026Coherence_Defs
import Mathlib

namespace Xiang2026Coherence

open Finset

theorem lemma_2 (n : ℕ) (r s : Fin n → ℝ) (hr : ∀ i, -1 ≤ r i ∧ r i ≤ 1)
    (hs : ∀ i, -1 ≤ s i ∧ s i ≤ 1) : |gfun r s| ≤ 2 := by
  sorry

end Xiang2026Coherence
