-- Prove2me | Theorems.hex_2f.hex_ec.Thm_RobustTechReg_lemma_14_v2
-- name    : RobustTechReg.lemma_14_v2
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-18T19:08:33.007741+00:00
-- url     : https://prove2.me/theorems/2fec9ee6-f452-5cf4-8940-f7a6b44eadb5
-- title:
--   Lemma 14 — before $L$, the limit stays below $L$ with positive conditional probability (corrected: a level strictly between $\ell$ and $L$)
-- statement:
--   **Lemma 14.** In the case $\bar\ell<L$ with positive probability (Online Appendix I.2), for every $\mathcal G$-stopping level $\ell<L$ such that the technology space $\mathcal L$ has a level strictly between $\ell$ and $L$ (at every $\omega$),
--
--   $$P(\bar\ell<L\mid\mathcal G_\ell)>0\quad\text{almost surely.}$$
--
--   When $\mathcal L$ is continuous (an interval) the extra condition is the same as $\ell<L$, and the statement is the printed one. When $\mathcal L$ is discrete it says that $\ell$ is not the level immediately below $L$.
--
--   The lemma is the step that extends the proof of Theorem 2 from $\bar\ell<L$ almost surely to $\bar\ell<L$ with positive probability: at any interim history the hard limit can still fall strictly before $L$.
--
--   Differences from the source:
--   - reading: the probability space Ω is abstract but "sufficiently rich" (Appendix A.1) → Setting.rich: a uniform random variable independent of θ and of the principal's information G_L; reason: the constructions of agent learning processes in the proofs (e.g. Lemmas 3–5, Theorem 2) need extra randomness; an independent uniform variable generates every such extension
--   - encoding: the right-continuous posterior martingale µ_l = E[θ|F_l] evaluated at a stopping level ℓ → belief = E[θ | F_ℓ] for the stopped σ-algebra F_ℓ; reason: optional sampling for the right-continuous posterior martingale; the two agree a.s.
--   - reading: expectations E[U(µ_ℓ,ℓ) − φ_ℓ] of extended-real payoffs (not defined in the paper) → E[X⁺] − E[X⁻] if E[X⁻] < ∞, and −∞ otherwise; reason: a level prohibited by a +∞ tax with positive probability gives the agent −∞
--   - encoding: ℓ*(φ,F,U), the largest solution of (O), exists (Online Appendix VI.1) → a choice of the a.s.-unique largest solution; payoff 0 (no development) if none exists; reason: the fallback is never used when the existence claim of Online Appendix VI.1 holds
--   - reading: "increasing convex g" (Assumption 1) → strictly increasing convex g; reason: "increasing" read as strictly increasing; the constructed preferences of the proofs (U = εV, piecewise-linear g) are strictly increasing, and l*_{g∘V}(1) = L needs it
--   - reading: the agent first decides whether to participate (§2.5) → the payoff E[V(µ_ℓ*, ℓ*(φ,F,U))] at the largest solution of (O), as displayed in (L), (D) and the dominance criterion; reason: the displayed objectives contain no participation stage; it enters only the revenue extension (Proposition 6)
--   - reading: conditions (i)–(ii) on the state laws P_θ of the principal's signal → imposed when 0 < µ_{0−} < 1, with (ii) for levels l' > l of L in place of l + ε and log Λ < −M written Λ < e^{−M}; reason: P_θ = P(·|θ) is determined by P only when both states have positive probability; for a discrete L the later levels play the role of l + ε
--   - reading: Lemma 14 in Online Appendix I.2, "Proof of Theorem 2 when ℓ̄ < L w.p.p." → hypothesis P(ℓ̄ < L) > 0; reason: the case of the subsection in which the lemma is stated; without it the lemma fails when the principal learns nothing about θ and ℓ̄ = L a.s.
--   - correction: every stopping level ℓ < L → stopping levels ℓ for which some level of the technology space lies strictly between ℓ and L; reason: this is a correction of the printed statement for discrete technology spaces (the paper allows a discrete or a continuous L, §2.1). The proof deviates to the level ℓ + ε < L after adverse news there, which needs a level strictly between ℓ and L. Counterexample to the printed statement: L = {0, 1}, ℓ = 0, an informative binary signal at level 0 and a further signal at level 1 with unbounded likelihood ratios; then ℓ̄ = 1 after the good signal, so P(ℓ̄ < L | G_0) = 0 with probability 1/2, while P(ℓ̄ < L) = 1/2 > 0. For a continuous L nothing is excluded
--
--   **Formalization Note.** This statement supersedes `RobustTechReg.lemma_14`, which was disproved on the two-level technology space $\mathcal L=\{0,1\}$. The added hypothesis is `hgap`; the hypothesis $\ell<L$ is kept although `hgap` implies it. The statement is open.
-- source:
--   Koh, Sanguanmoo, Robust Technology Regulation, arXiv:2408.17398v2, Online Appendix, Lemma 14, p. 2

import Mathlib
import Definitions.hex_5f.hex_db.Def_RobustTechReg_Setting
import Definitions.hex_ca.hex_18.Def_RobustTechReg_outcome

set_option autoImplicit false

open MeasureTheory ProbabilityTheory Filter Topology

namespace RobustTechReg

/-- **Lemma 14** (arXiv:2408.17398v2, Online Appendix Lemma 14, p. OA-2), corrected for discrete
technology spaces. In the case `ℓ̄ < L` with
positive probability (Online Appendix I.2): for every `G`-stopping level `ℓ < L`,
`P(ℓ̄ < L | G_ℓ) > 0` almost surely.

**Formalization Note** The case hypothesis `P(ℓ̄ < L) > 0` is the heading of Online Appendix I.2,
where the lemma is stated.

**Correction.** `hgap`: the technology space has a level strictly between `ℓ` and `L`. For a
continuous `L` (an interval) this is the same as `ℓ < L`, so the statement is the printed one; for
a discrete `L` it excludes the level just below `L`. The proof (p. OA-2/3) deviates to `ℓ + ε < L`
after adverse news at `ℓ + ε`; without such an intermediate level the lemma is false
(`L = {0, 1}`, `ℓ = 0`: an informative signal at level `0` after which stopping at `1` is optimal
gives `P(ℓ̄ < L | G_0) = 0` with positive probability, although adverse news at level `1` has
positive conditional probability). Supersedes `RobustTechReg.lemma_14`. -/
theorem lemma_14_v2 {Ω : Type*} [MeasurableSpace Ω] {M : Model Ω} {L : TechSpace} (S : Setting M L) (ℓbar : Ω → L.Lvl) (hℓbar : IsLBar S ℓbar)
    (hcase : 0 < M.P {ω | ((ℓbar ω : L.Lvl) : ℝ) < L.top}) (ℓ : Ω → L.Lvl)
    (hℓ : IsStopLevel S.G ℓ) (hlt : ∀ ω, ((ℓ ω : L.Lvl) : ℝ) < L.top)
    (hgap : ∀ ω, ∃ l' : L.Lvl, ℓ ω < l' ∧ ((l' : L.Lvl) : ℝ) < L.top) :
    ∀ᵐ ω ∂M.P, 0 < (M.P[({ω' | ((ℓbar ω' : L.Lvl) : ℝ) < L.top} : Set Ω).indicator (fun _ => (1 : ℝ)) |
      stopSigma S.G ℓ]) ω := by sorry

end RobustTechReg
