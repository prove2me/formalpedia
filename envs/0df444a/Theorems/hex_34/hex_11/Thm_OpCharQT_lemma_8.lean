-- Prove2me | Theorems.hex_34.hex_11.Thm_OpCharQT_lemma_8
-- name    : OpCharQT.lemma_8
-- status  : Open
-- author  : @Iris Ye
-- created : 2026-12-07T09:18:58.135783+00:00
-- url     : https://prove2.me/theorems/3411df9d-5fd9-5d4b-80de-e1c955cf62cd
-- title:
--   Lemma 8: $\bar S$ is a compact topological semigroup (corrected: App. IX B regularity of $G$)
-- statement:
--   Throughout, $(V_A, W)$ are finite-dimensional real spaces, $W=V_B^*$ being the space of Bob's unnormalized states; a bipartite state $\rho$ is recorded as $\hat\rho:V_A\to W$, $e\mapsto\rho(e\otimes\cdot)$, and Erwin's effects as $\hat\phi^{(r)}_\mu:W\to V_A$. The **standing hypotheses** are: $G$ is a GPT (Sec. I A) with the two regularity conditions of App. IX B ($D(2)$ closed, $1\otimes 1$ in the relative interior of $P(2)$); the instance lies in $G$ (Alice's and Bob's effects $e_s,f_t$ are effects of $G$, Erwin's effects form measurements, $\rho\in S(2)$); $G$ contains the GPT closure of the experiment's data; $\theta\in(0,\pi/4]$; and Condition 1 holds in the form of Eq. (8).
--
--   Under the standing hypotheses and with $\hat\rho$ invertible (Lemma 7), the closure $\bar S$ of the semigroup $S=\{\tilde\Lambda^{(\vec 0_N)}_{\vec\mu}\mid N\ge1\}$ in $\mathrm{End}(W)$ is compact and closed under composition; composition being continuous, $\bar S$ is a compact topological semigroup.
--
--   Compactness is what allows the structure theory of compact semigroups (Theorem 9) to produce the compact group $G_P$.
--
--   Differences from the source:
--   - correction: S(2) is compact for every GPT (App. IX B lemma), used by the proof → hypothesis G.AppBRegular: D(2) is closed and 1 ⊗ 1 lies in the relative interior of P(2); reason: the App. IX B proof assumes both "by definition", but Sec. I A gives neither at n = 2; without them S(2) need not be compact (see the App. IX B lemma item for counterexamples); excluded: GPTs with a non-closed D(2) or a unit on the relative boundary of P(2)
--   - reading: the theory is (contains) the GPT closure of the experiment's states and effects, Algorithm 1 of [13] without symmetrization → hypothesis I.closure.Sub G, the closure being the least family of closed convex cones that contains the data and is closed under tensor products, partial contractions, entanglement swapping and dual swapping; reason: Algorithm 1 of [13] (arXiv:2405.13819v4, p. 4) checks exactly these closure properties of given cones; a construction that turns data into a GPT containing it (closed effect cones, Sec. I A) is the least family passing the checks
--   - reading: Condition 1 (correlation matrices conditioned on the outcomes) → Condition 1 in the unconditional form Eq. (8), Λ^(ζ)_µ ρ̂(A_ν)(B_α) = p(µ|ζ)(C^(ζ)_µ)_να; reason: the conditioned correlation is undefined when p(µ|ζ) = 0; Eq. (8) is the form all proofs use
--   - reading: ρ̂ assumed invertible "without loss of generality" from Sec. III D on → hypothesis that ρ̂ is bijective; reason: standing assumption of the paper after Lemma 7; the reduction itself is the Lemma 7 item
--   - generalization: a GPT on one space V, both parties using P(1) ⊆ V and D(1) (Sec. I A) → separate local spaces and cones for Alice (effects in V_A) and Bob (states in W = V_B*, effects in W*); reason: Lemma 7 already restricts Alice and Bob to different spaces; the one-space GPT is the case W = V*, Bob's cones being the images of Alice's
--   - encoding: effect and state cones P(n), D(n) for every n → only the levels n = 1, 2, with bipartite states as maps ρ̂ : V_A → W and bipartite effects as maps ϕ̂ : W → V_A, paired by tr(ρ̂ϕ̂); reason: every object of the paper is bipartite (Sec. I A 1); (V_A ⊗ V_B)* ≅ Hom(V_A, V_B*) and V_B ⊗ V_A ≅ Hom(V_B*, V_A) canonically
--   - reading: "compact topological semigroup" → compact and closed under composition; reason: composition of linear maps on a finite-dimensional space is jointly continuous
-- source:
--   Dmello, Xu, Renou, Gross, An operational characterization of finite-dimensional quantum theory, arXiv:2610.03694v2, Lemma 8, p. 7

import Mathlib
import Definitions.hex_2e.hex_f1.Def_OpCharQT_Basic
import Definitions.hex_99.hex_30.Def_OpCharQT_GPT
import Definitions.hex_58.hex_2d.Def_OpCharQT_Experiment
import Definitions.hex_bd.hex_ae.Def_OpCharQT_Semigroup

set_option autoImplicit false

namespace OpCharQT

/-- Lemma 8 (arXiv:2610.03694v2, p. 7). For an instance of the experiment in a GPT `G` that
contains the GPT closure of the experiment's data, satisfies Condition 1, and with `ρ̂`
invertible (Lemma 7), the closure `S̄` of `S` in `End(W)` is compact and closed under
composition, i.e. a compact topological semigroup. -/
theorem lemma_8 {VA W : Type*} [NormedAddCommGroup VA] [NormedSpace ℝ VA] [FiniteDimensional ℝ VA]
    [NormedAddCommGroup W] [NormedSpace ℝ W] [FiniteDimensional ℝ W]
    (G : Theory VA W) (hG : G.IsGPT) (hreg : G.AppBRegular)
    (I : Instance VA W) (hI : I.InGPT G) (hcl : I.closure.Sub G)
    (hθ : 0 < I.θ ∧ I.θ ≤ Real.pi / 4) (hC : I.Condition1)
    (hinv : Function.Bijective I.ρ) :
    IsCompact I.Sbar ∧ ∀ x ∈ I.Sbar, ∀ y ∈ I.Sbar, x * y ∈ I.Sbar := by sorry

end OpCharQT
