-- Prove2me | Theorems.hex_03.hex_82.Thm_QuantumUC_lemma_29
-- name    : QuantumUC.lemma_29
-- status  : Open
-- author  : @Iris Ye
-- created : 2026-12-08T09:36:04.935279+00:00
-- url     : https://prove2.me/theorems/038260e0-d076-58ec-9d25-2efe57ee1a6b
-- title:
--   Lemma 29 — no classical poly-round two-party commitment-hybrid protocol computes $a\cdot b$ while hiding $b$ from Alice when $a=0$ and $a$ from Bob when $b=0$
-- statement:
--   There is no classical two-party protocol in the commitment-hybrid model whose number of rounds is bounded by a polynomial and which, with Alice and Bob honest(-but-curious), satisfies: for all inputs $a,b\in\{0,1\}$, both outputs equal $a\cdot b$ with overwhelming probability; Alice's view (input, random choices, messages sent and received) for $(a,b)=(0,0)$ and for $(0,1)$ have negligible statistical distance; Bob's view for $(0,0)$ and for $(1,0)$ have negligible statistical distance.
--
--   Differences from the source:
--   - reading: 'classical two-party protocol (polynomial number of rounds) in the commitment-hybrid model' → ComProtocol: alternating turns (Alice first), each a list of actions (send, commit, open own commitment j), random choices drawn from a distribution on an arbitrary type, outputs computed from (input, random choices, events); rounds k ≤ p(k); reason: a two-party protocol with a bounded number of messages in turn form; the commitment functionality sends committed j / (open, j, x)
--   - generalization: random choices = random coins of the parties → random choices from an arbitrary distribution (tapeLaw), parties computationally unbounded; reason: coin tapes are a special case, so the impossibility for this larger class implies the printed one
-- source:
--   arXiv:0910.2912v1, Lemma 29, p. 27

import Mathlib
import Definitions.hex_8f.hex_ff.Def_QuantumUC_Basic
import Definitions.hex_51.hex_ed.Def_QuantumUC_TwoPartyCom

set_option autoImplicit false

noncomputable section
open Classical

namespace QuantumUC

/-- arXiv:0910.2912v1, **Lemma 29**, p. 27: there is no classical two-party protocol, running in a
polynomial number of rounds, in the commitment-hybrid model such that (i) Alice's and Bob's outputs
are `a · b` with overwhelming probability, (ii) Alice's view for `(a, b) = (0, 0)` is statistically
indistinguishable from her view for `(0, 1)`, (iii) Bob's view for `(0, 0)` is statistically
indistinguishable from his view for `(1, 0)`; Alice and Bob honest-but-curious. -/
theorem lemma_29 :
    ¬ ∃ P : ComProtocol,
      (∃ p : Polynomial ℕ, ∀ k, P.rounds k ≤ p.eval k) ∧
      (∀ a b : Bool, Overwhelming (fun k => correctProb P k a b)) ∧
      (∃ μ : ℕ → ℝ, Negligible μ ∧ ∀ k, statDist (viewA P k false false) (viewA P k false true) ≤ μ k) ∧
      (∃ μ : ℕ → ℝ, Negligible μ ∧ ∀ k, statDist (viewB P k false false) (viewB P k true false) ≤ μ k) := by sorry

end QuantumUC
