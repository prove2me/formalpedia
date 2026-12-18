-- Prove2me | Theorems.hex_44.hex_ff.Thm_QaryBPQM_lemma_21
-- name    : QaryBPQM.lemma_21
-- status  : Proved
-- author  : @Iris Ye
-- created : 2026-12-07T09:33:35.522748+00:00
-- url     : https://prove2.me/theorems/44ff0931-1a28-570b-8f57-86e074d88577
-- title:
--   Lemma 21 — limiting behaviour of the channel fidelity
-- statement:
--   Fix $q\ge2$. Over all symmetric $q$-ary PSCs $W$ (with outputs in any finite-dimensional space):
--
--   1. $F(W)\to1$ as $I(W)\to0$: for every $\varepsilon>0$ there is $\delta>0$ such that $I(W)<\delta$ implies $|F(W)-1|<\varepsilon$;
--   2. $F(W)\to0$ as $I(W)\to\log q$: for every $\varepsilon>0$ there is $\delta>0$ such that $\log q-I(W)<\delta$ implies $F(W)<\varepsilon$.
--
--   So a useless channel has fidelity $1$ and a perfect channel has fidelity $0$, continuously in the Holevo information.
--
--   Differences from the source:
--   - generalization: q prime ("we restrict our analysis to prime q for simplicity", PDF p. 2) → every integer q ≥ 2; reason: no proof in the paper uses primality (the update rules rely only on the DFT diagonalization, PDF p. 2); every prime satisfies q ≥ 2, so the Lean statement specializes to the source
--   - reading: "when I(W) → 0, we have F(W) → 1 and when I(W) → log q, F(W) → 0" → two uniform ε–δ statements over all symmetric q-ary PSCs on any finite output space, with I(W) < δ and log q − I(W) < δ; reason: the limit is over channels with fixed q; 0 ≤ I(W) ≤ log q, so these one-sided neighbourhoods are the approach sets. The printed proof treats I(W) = 0 exactly; the limit statement is kept
-- source:
--   A. Mandal, H. D. Pfister, Belief Propagation with Quantum Messages for Symmetric Q-ary Pure-State Channels, arXiv:2601.21330v1, Lemma 21 (Appendix C-B, PDF p. 11)

import Mathlib
import Definitions.hex_16.hex_a0.Def_QaryBPQM_Basic
import Definitions.hex_d9.hex_f9.Def_QaryBPQM_Measures

namespace QaryBPQM

open Finset
open scoped Kronecker Matrix InnerProductSpace

/-- arXiv:2601.21330v1, Lemma 21 (Appendix C-B, PDF p. 11): for fixed `q`, over all symmetric q-ary
PSCs `W` (on any finite-dimensional output space), `F(W) → 1` as `I(W) → 0` and `F(W) → 0` as
`I(W) → log q`, stated as uniform limits. -/
theorem lemma_21 {q : ℕ} [NeZero q] (hq : 2 ≤ q) :
    (∀ ε > 0, ∃ δ > 0, ∀ (ι : Type) [Fintype ι] [DecidableEq ι]
      (ψ : ZMod q → EuclideanSpace ℂ ι), IsSymPSC ψ →
        holevo (pureChan ψ) < δ → |chanFid (pureChan ψ) - 1| < ε) ∧
    (∀ ε > 0, ∃ δ > 0, ∀ (ι : Type) [Fintype ι] [DecidableEq ι]
      (ψ : ZMod q → EuclideanSpace ℂ ι), IsSymPSC ψ →
        Real.log q - holevo (pureChan ψ) < δ → chanFid (pureChan ψ) < ε) := by sorry

end QaryBPQM
