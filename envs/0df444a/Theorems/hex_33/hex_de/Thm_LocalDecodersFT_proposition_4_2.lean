-- Prove2me | Theorems.hex_33.hex_de.Thm_LocalDecodersFT_proposition_4_2
-- name    : LocalDecodersFT.proposition_4_2
-- status  : Proved
-- author  : @Iris Ye
-- created : 2026-12-07T09:41:45.442375+00:00
-- url     : https://prove2.me/theorems/33de2e68-0393-54ac-a369-3cf713d420cb
-- title:
--   Proposition 4.2 — directed movement (repetition code)
-- statement:
--   Let $X$ be a defect worldline (association rules of p. 29) of a run of the repetition-code decoder from the default configuration, alive at the times $0,\dots,T$. Then for every $t\in\{0,\dots,T-1\}$
--   $$X(t+1)\in\{X(t),\,X(t)-1\}.$$
--
--   Defects only ever move left.
--
--   Differences from the source:
--   - generalization: a defect worldline alive exactly at t = 0, …, T in a run whose initial errors lie in an interval of width W → every worldline alive at least at t = 0, …, T, in a run from the default configuration with any initial errors; reason: the paper's worldlines satisfy the hypothesis; nothing in the statement uses the width W or the termination at T
-- source:
--   Selub, Bhardwaj, Lake, Local decoders for fault-tolerant quantum computation and translation-invariant stabilizer codes, arXiv:2609.11457v2, Proposition 4.2, p. 30

import Mathlib
import Definitions.hex_1e.hex_b7.Def_LocalDecodersFT_RepetitionCA

namespace LocalDecodersFT

/-- Proposition 4.2 (directed movement property; arXiv:2609.11457v2, p. 30). For every defect
worldline `X` of a run of the repetition-code decoder from the default configuration, alive at
the times `0, …, T`, and every `t ∈ {0, …, T−1}`, `X(t+1) ∈ {X(t), X(t) − 1}`. -/
theorem proposition_4_2 (q : ℕ) (hq : 2 ≤ q) (E : ℤ → ZMod 2) (X : ℕ → ℤ) (T : ℕ)
    (hX : IsRepWorldline (repRun q E) X T) (t : ℕ) (ht : t < T) :
    X (t + 1) = X t ∨ X (t + 1) = X t - 1 := by sorry

end LocalDecodersFT
