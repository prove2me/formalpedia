-- Prove2me | Theorems.hex_2a.hex_12.Thm_PowerOfDUniversality_Diffusion_proposition_5_1_jsq_coupled
-- name    : PowerOfDUniversality.Diffusion.proposition_5_1_jsq_coupled
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-01T08:49:36.124992+00:00
-- url     : https://prove2.me/theorems/2a124200-271a-50b6-844f-cff3b685df09
-- title:
--   Proof of Proposition 5.1: the JSQ system S-coupled with JSQ$(d)$ is a Halfin–Whitt JSQ sequence
-- statement:
--   Let $(Q^{(j)}(0),E^{(j)},M^{(j)})_{j\ge1}$ be a Halfin–Whitt sequence of JSQ$(d)$ systems: system $j$ has $N_j\to\infty$ servers, $d_j$ sampled servers, arrival rate $\lambda_j$ with $(N_j-\lambda_j)/\sqrt{N_j}\to\beta$, initial states with $Q_{k+1}(0)=0$, and diffusion-scaled initial values converging jointly in law to $\nu$. Replace the sampled set of every arrival mark by the full set $\{1,\dots,N_j\}$, and keep the departure marks.
--
--   1. The modified marks $M'^{(j)}$ are again i.i.d., independent of the clock and of the initial state, with the mark law of the JSQ$(N_j)$ system. Hence $(Q^{(j)}(0),E^{(j)},M'^{(j)})$ is a Halfin–Whitt sequence of ordinary **JSQ** systems ($d=N_j$) with the same parameters $\beta,b,k,\nu$.
--   2. For all large $j$, the diffusion-scaled occupancy process of this JSQ system coincides path by path with that of the JSQ rule (every arrival to ordered position $1$) run on the original primitives. This is the JSQ system **S-coupled** with the given JSQ$(d)$ system.
--
--   This lets the hypothesis of Proposition 5.1 — the JSQ diffusion limit along every Halfin–Whitt sequence — be applied to the JSQ system S-coupled with JSQ$(d(N))$. That system is the reference process in Claims (i)–(iii) of the proof.
--
--   **Formalization Note** The modified marks are a deterministic coordinatewise function of the original ones; the statement includes the equality of the joint law of (initial state, clock, marks) with the product law required by `IsJSQdSystem`.
-- source:
--   Mukherjee, Borst, van Leeuwaarden & Whiting, Universality of Power-of-d Load Balancing in Many-Server Systems, arXiv:1612.00723v2, p. 12 (S-coupling) and p. 32 (proof of Proposition 5.1: comparison with the ordinary JSQ policy, whose diffusion limit is [8, Theorem 2])

import Mathlib
import Definitions.hex_3d.hex_50.Def_PowerOfDUniversality_Diffusion_Schemes
import Definitions.hex_bc.hex_d1.Def_PowerOfDUniversality_Diffusion_HalfinWhitt

open MeasureTheory Filter Topology
open scoped ENNReal NNReal

namespace PowerOfDUniversality.Diffusion

/-- **The S-coupled JSQ system is a JSQ system** (used in the proof of Proposition 5.1,
Mukherjee, Borst, van Leeuwaarden & Whiting, arXiv:1612.00723v2, pp. 12 and 32). Given a
Halfin–Whitt sequence of JSQ(d) systems with server counts `Ns j`, replacing the sampled set of
every arrival mark by the full set `{1, …, Ns j}` produces marks `M'` under which the systems form a
Halfin–Whitt sequence of ordinary JSQ systems (`d = Ns`, the same parameters, clock and initial
states), and its diffusion-scaled occupancy process is, for all large `j`, the process of the rule
`jsqPosition` S-coupled with the original JSQ(d) system. -/
theorem proposition_5_1_jsq_coupled (β : ℝ) (b : ℕ∞) (k : ℕ) (ν : Measure (Fin k → ℝ))
    (Ns d : ℕ → ℕ) (lam : ℕ → ℝ) {Ω : ℕ → Type} [∀ j, MeasurableSpace (Ω j)]
    (P : ∀ j, Measure (Ω j)) (Q₀ : ∀ j, Ω j → ℕ → ℕ) (E : ∀ j, Ω j → ℕ → ℝ)
    (M : ∀ j, Ω j → ℕ → Mark) (hseq : IsHWSequence β b k ν Ns d lam P Q₀ E M) :
    ∃ M' : ∀ j, Ω j → ℕ → Mark, IsHWSequence β b k ν Ns Ns lam P Q₀ E M' ∧
      ∀ᶠ j in atTop, ∀ ω t, diffusionProcess b (Ns j) (Q₀ j ω) (E j ω) (M' j ω) t =
        diffusionProcessRule b (Ns j) jsqPosition (Q₀ j ω) (E j ω) (M j ω) t := by
  sorry

end PowerOfDUniversality.Diffusion
