-- Prove2me | Theorems.hex_24.hex_e2.Thm_QReverseShannon_strong_converse_ea
-- name    : QReverseShannon.strong_converse_ea
-- status  : Open
-- author  : @Iris Ye
-- created : 2026-12-08T08:46:55.354409+00:00
-- url     : https://prove2.me/theorems/24e2c314-fc8c-5661-93b1-b2e8f0126967
-- title:
--   Strong converse for entanglement-assisted classical communication, with free entanglement and back communication
-- statement:
--   Let $\mathcal N$ be a channel with isometric extension $U$ (nonempty input) and let $\delta>0$. Then there are $\delta'>0$ and $n_0$ such that for all $n\ge n_0$ the following holds. Take any protocol that sends a uniformly random message from a set of size $M\ge2^{n(C_E(\mathcal N)+\delta)}$ through $n$ uses of $\mathcal N$, assisted by an arbitrary shared pure state and arbitrary quantum back communication between the channel uses. Its average probability of correct decoding is at most $2^{-n\delta'}$.
--
--   Differences from the source:
--   - reading: code at a rate C_E + δ → message set of size M ≥ 2^{n(C_E(N)+δ)}; reason: n(C_E + δ) bits per n uses
--   - reading: probability of successful decoding → average over a uniformly random message; reason: as in the guessing bound (footnote 12)
--   - encoding: exp(−nδ′) → 2^{−nδ′}; reason: Sec. I-B: exp is base 2
--   - reading: for some δ′ depending on δ (asymptotic) → ∃ δ' > 0, ∃ n₀, ∀ n ≥ n₀, uniformly over all protocols; reason: the strong-converse statement for all large n
--   - encoding: arbitrary entangled states and back communication are free → n rounds, each with one channel use from Alice followed by an arbitrary quantum message from Bob, from an arbitrary shared pure state; adaptive isometric encodings; Bob's output measured in the computational basis; reason: Bob's messages before the first use are part of the shared state; mixed states and POVMs are purified/dilated into these
--   - encoding: a channel N → isometric extension U with A nonempty; reason: Stinespring; excludes only the zero-dimensional input
-- source:
--   Bennett, Devetak, Harrow, Shor, Winter, The quantum reverse Shannon theorem and resource tradeoffs for simulating quantum channels, arXiv:0912.5537v5, Sec. IV-E1, pp. 27-28

import Definitions.hex_a6.hex_59.Def_QReverseShannon_Assisted

/-!
Bennett, Devetak, Harrow, Shor, Winter, arXiv:0912.5537v5, Sec. IV-E1, pp. 27-28: "they give us
strong converses for coding theorems, proving that attempting to code at a rate `C_E + δ` results
in the probability of successful decoding being `≤ exp(−nδ′)`, again for some δ′ depending on δ.
… This establishes that `C_E(N)` is the optimal cbit rate for simulation, and of communication, in
the strong converse sense, even if arbitrary entangled states and back communication are for free."
-/

namespace QReverseShannon

/-- **Strong converse for entanglement-assisted classical communication.** For every channel `N`
(isometric extension `U`) and every `δ > 0` there is `δ' > 0` such that for all large `n`, every
protocol that sends a uniformly random message from a set of size `M ≥ 2^{n(C_E(N) + δ)}` through `n`
uses of `N`, assisted by an arbitrary shared pure state and arbitrary quantum back communication
between the channel uses, decodes correctly with average probability at most `2^{−nδ'}`. -/
theorem strong_converse_ea {A B E : Type} [Fintype A] [DecidableEq A] [Nonempty A] [Fintype B]
    [DecidableEq B] [Fintype E] [DecidableEq E] (U : Matrix (B × E) A ℂ) (hU : IsIsometry U)
    (δ : ℝ) (hδ : 0 < δ) :
    ∃ δ' > (0 : ℝ), ∃ n₀ : ℕ, ∀ n ≥ n₀, ∀ M : ℕ, (2 : ℝ) ^ ((n : ℝ) * (CE U + δ)) ≤ M →
      ∀ (SA SB : Type) [Fintype SA] [DecidableEq SA] [Fintype SB] [DecidableEq SB]
        (ω : SA × SB → ℂ), IsUnitVec ω →
      ∀ (GB : ℕ → Type) [∀ t, Fintype (GB t)] [∀ t, DecidableEq (GB t)]
        (P : Proto (Fin M) Unit Unit (Fin M) SA SB (fun _ => A) (fun _ => B) GB),
        P.r = n → P.IsIsometric →
        successProb P (fun _ => chanOf U) (fun _ => id) (ketbra ω) ≤ (2 : ℝ) ^ (-(n : ℝ) * δ') := by sorry

end QReverseShannon
