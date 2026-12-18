-- Prove2me | Theorems.hex_0e.hex_d7.Thm_SelectiveDisclosure_example_section_4
-- name    : SelectiveDisclosure.example_section_4
-- status  : Proved
-- author  : @Iris Ye
-- created : 2026-12-17T21:39:27.057713+00:00
-- url     : https://prove2.me/theorems/0ed779b3-de58-5307-936e-6028952fdf9e
-- title:
--   Example (Section 4, PEBE vs wPBE) — with A = {0, 2, 3}, π₀(θ₁) < 1/3 and two equally likely types, every PEBE pays strictly less than V̄(π₀) = 6π₀(θ₁)
-- statement:
--   Let $\Theta=\{\theta_0,\theta_1\}$, $A=\{0,2,3\}$, $u^s(a)=a$, and $u^r$ any receiver payoff whose optimal actions are $0$ on $[0,1/3]$, $2$ on $[1/3,2/3]$, $3$ on $[2/3,1]$ (probability of $\theta_1$). Let $0<\pi_0(\theta_1)<1/3$ and $p(0)=p(1)=1/2$. Then $\overline V(\pi_0)=6\pi_0(\theta_1)$, and in every PEBE the sender's payoff is strictly below $\overline V(\pi_0)$.
--
--   Differences from the source:
--   - reading: a mixed sender strategy is "a distribution of their pure strategies" (p. 6) → SenderStrategy: behavioural strategies, a countably supported distribution (PMF) at each sender information set; reason: the sender has perfect recall (Kuhn); the proofs of Lemma 1 (p. 26) and Theorem 2 (p. 28) pick "any pure strategy that is used by type t with positive probability", which presupposes atoms, and Bayes rule on the path (p. 7) is defined only for countably supported play
--   - encoding: a CPS ν(·|·) on all subsets of the (uncountable) set of terminal nodes, each ν(·|Ω₀) "a probability distribution on Ω₀" (footnote 8; Appendix A, Definition 3) → IsCPS: each conditional ν(·|B), B ⊆ Ω nonempty, is a countably supported distribution (PMF) on the feasible plays, with the chain rule; the receiver's final move is not part of the play; reason: the paper leaves the measure theory open; Lemma 2's proof aggregates node-by-node conditions over an information set, which is valid for countably supported conditionals; the receiver moves last and every result uses only beliefs at the receiver's and the sender's decision nodes
--   - reading: a successor node (x, a, s) for every signal s ∈ S, and every type t ∈ ℕ (Appendix A; footnote 8: "Ω is the set of feasible terminal nodes") → Play.Feasible: a play exists only if p(t) > 0, at most t additional experiments were run, every realized outcome has positive probability in the play's state, and the disclosed indices lie in {1, …, k−1}; reason: Lemma 2.2 needs it: with zero-probability successors, a history whose outcomes are impossible in every state (one in θ₀, another in θ₁) lets condition 3 put any belief on its nodes, so a receiver could believe a state outside supp(π̂_h); Lemma 2.3's proof ("for every x ∈ h, t(x) = n") uses that types outside supp(p) are absent
--   - encoding: "the sender's payoff" in a PEBE → senderPayoff: the ex ante expectation of uˢ(a) over θ ∼ π₀, t ∼ p, nature's outcomes, the sender's randomization and the receiver's mixed action; reason: the payoff used in Appendix C and Appendices D-G; the receiver may mix at ties (no tie-breaking rule is built in)
--   - encoding: A finite → [Fintype A] [Nonempty A]; reason: the receiver has an action; A*(π) is then nonempty and ū, u̲ (real sSup/sInf of a finite set) are the printed max/min
--   - encoding: the sender best-replies "given their belief" at the initial node → senderPayoff E p σs α ≥ senderPayoff E p σs' α for every sender strategy σs'; reason: at the initial node the sender's belief over (θ, t) is π₀ × p (IsInduced.root), so best reply there is ex ante optimality
--   - reading: "it is optimal for the receiver to choose action 0 when π ∈ [0, 1/3], …" → every E : Environment (Fin 2) (Fin 3) with E.Astar π = {a | π 1 ∈ region3 a} on the simplex; reason: the example depends on uʳ only through A*; us = ![0, 2, 3] encodes uˢ(a) = a
--   - encoding: prior probability of θ₁ strictly between 0 and 1/3; "t ∈ {0, 1}", 1/2 to t = 1 → E.π0 1 < 1/3 (0 < E.π0 1 is the full support of the prior); p(0) = p(1) = 1/2; reason: the same instances
--   - generalization: the sender's payoff is strictly below V̄(π₀) in every PEBE → also E.Vbar = 6 · E.π0 1; reason: the value of the concave closure on [0, 1/3] drawn in Figure 3; the printed claim is the second conjunct
-- source:
--   Dai, Fudenberg and Pei, Bayesian Persuasion with Selective Disclosure, arXiv:2601.05914v1, Example, pp. 15-16 (PDF 16-17)

import Mathlib
import Definitions.hex_84.hex_8e.Def_SelectiveDisclosure_IsPEBE
import Definitions.hex_08.hex_b1.Def_SelectiveDisclosure_Belief
import Definitions.hex_90.hex_be.Def_SelectiveDisclosure_ExampleRegions

namespace SelectiveDisclosure

/-- **Example (Section 4, PEBE vs wPBE)** (arXiv:2601.05914v1, pp. 15-16, PDF 16-17). `Θ = {θ₀, θ₁}`
(`Fin 2`), `A = {0, 2, 3}` (`Fin 3`) with `uˢ(a) = a`, any receiver payoff whose optimal actions are
`0` on `[0, 1/3]`, `2` on `[1/3, 2/3]`, `3` on `[2/3, 1]` (probability of `θ₁`), prior probability
of `θ₁` strictly between `0` and `1/3`, and `t ∈ {0, 1}` each with probability `1/2`. Then
`V̄(π₀) = 6 π₀(θ₁)` and the sender's payoff is strictly below `V̄(π₀)` in every PEBE. -/
theorem example_section_4 (E : Environment (Fin 2) (Fin 3)) (hus : E.us = ![0, 2, 3])
    (hbr : ∀ π ∈ stdSimplex ℝ (Fin 2), ∀ a, a ∈ E.Astar π ↔ π 1 ∈ region3 a)
    (hprior : E.π0 1 < 1 / 3) (p : PMF ℕ) (hp0 : (p 0).toReal = 1 / 2)
    (hp1 : (p 1).toReal = 1 / 2) :
    E.Vbar = 6 * E.π0 1 ∧
    ∀ (σs : SenderStrategy (Fin 2)) (α : ReceiverStrategy (Fin 2) (Fin 3))
      (ν : ConditionalLaw (Play (Fin 2))),
      IsPEBE E p σs α ν → senderPayoff E p σs α < E.Vbar := by sorry

end SelectiveDisclosure
