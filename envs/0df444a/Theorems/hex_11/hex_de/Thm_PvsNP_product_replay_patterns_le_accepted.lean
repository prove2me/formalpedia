-- Prove2me | Theorems.hex_11.hex_de.Thm_PvsNP_product_replay_patterns_le_accepted
-- name    : PvsNP.product_replay_patterns_le_accepted
-- status  : Proved
-- author  : @Jie Luo
-- created : 2026-11-27T22:36:28.831546+00:00
-- url     : https://prove2.me/theorems/11defa71-2313-4e5c-bd77-b569f77bebdc
-- title:
--   Independent replay choices give a product bound on accepted words
-- statement:
--   Partition the positions of a word into regions, and prescribe a finite set of allowed patterns on each region. If independently choosing one pattern per region always gives an accepted word, the product of the pattern counts is at most the number of accepted words.
-- source:
--   Original finite counting step for exact one-way single-head MCSP replay.

import Mathlib.Data.Fintype.BigOperators

set_option autoImplicit false

theorem PvsNP.product_replay_patterns_le_accepted {Region Position Symbol : Type*} [Fintype Region]
    (owner : Position → Region)
    (patterns : (r : Region) → Finset ({i : Position // owner i = r} → Symbol))
    (accepted : Finset (Position → Symbol))
    (replays : ∀ profile : (r : Region) → ↥(patterns r),
      (fun i => (profile (owner i)).val ⟨i, rfl⟩) ∈ accepted) :
    (∏ r : Region, (patterns r).card) ≤ accepted.card := by sorry
