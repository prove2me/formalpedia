-- Prove2me | Theorems.hex_37.hex_d4.Thm_OpCharQT_corollary_20
-- name    : OpCharQT.corollary_20
-- status  : Open
-- author  : @Iris Ye
-- created : 2026-12-07T09:18:58.711573+00:00
-- url     : https://prove2.me/theorems/37d422e3-ba9f-56fc-8be8-442c3828faad
-- title:
--   Corollary 20: the CHSH value of the effective GPT is exactly $2\sqrt2$ (corrected: App. IX B regularity of $G$)
-- statement:
--   Throughout, $(V_A, W)$ are finite-dimensional real spaces, $W=V_B^*$ being the space of Bob's unnormalized states; a bipartite state $\rho$ is recorded as $\hat\rho:V_A\to W$, $e\mapsto\rho(e\otimes\cdot)$, and Erwin's effects as $\hat\phi^{(r)}_\mu:W\to V_A$. The **standing hypotheses** are: $G$ is a GPT (Sec. I A) with the two regularity conditions of App. IX B ($D(2)$ closed, $1\otimes 1$ in the relative interior of $P(2)$); the instance lies in $G$ (Alice's and Bob's effects $e_s,f_t$ are effects of $G$, Erwin's effects form measurements, $\rho\in S(2)$); $G$ contains the GPT closure of the experiment's data; $\theta\in(0,\pi/4]$; and Condition 1 holds in the form of Eq. (8).
--
--   Under the hypotheses of Theorem 19 (Lemma 7 restriction to any complement $U$, any idempotent $P$ of a minimal right ideal of $\bar S$, Haar measure $m$ of $\ker\vartheta$), every state $\omega\in S(2)$ of the effective GPT and all its effects $e_0,e_1\in E_A(1)$, $f_0,f_1\in E_B(1)$ satisfy
--   $$\big|\omega(A_0\otimes B_0+A_0\otimes B_1+A_1\otimes B_0-A_1\otimes B_1)\big|\le2\sqrt2,\qquad A_i=2e_i-\mathbb 1,\ B_j=2f_j-\mathbb 1,$$
--   and some choice attains $2\sqrt2$. Hence the CHSH value of the effective GPT equals $2\sqrt2$.
--
--   Together with Theorem 18 this certifies Tsirelson's value without measuring it.
--
--   Differences from the source:
--   - reading: "The CHSH value … is bounded above by 2√2, and hence (by Thm. 18) equal to 2√2" → |CHSH| ≤ 2√2 for all states of S(2) and ±1-valued observables, and = 2√2 for some choice; reason: the CHSH value is the supremum of |CHSH| (Eq. (12) of [13]); equality with attainment is the content of "equal to 2√2"
--   - reading: "Given any instance" with ρ̂ invertible "without loss of generality" (Lemma 7) → every instance; the effective GPT is built after the Lemma 7 restriction to an arbitrary complement U of ker ρ̂ and to img ρ̂, with the inverse of the restricted ρ̂; reason: this is how the paper reaches the invertible case; the statement holds for every choice of U
--   - reading: one idempotent P of a minimal right ideal is fixed ("the final result will not depend on which one has been chosen") → the statement holds for every idempotent P of every minimal right ideal of S̄; reason: the paper's remark that the result does not depend on the choice
--   - encoding: m the (normalized) Haar measure on ker ϑ → any probability measure on End(W) that is concentrated on ker ϑ and invariant under left multiplication by every element of ker ϑ; reason: these properties characterize the unique normalized Haar measure of the compact group ker ϑ (identity P)
--   - reading: Condition 1 (correlation matrices conditioned on the outcomes) → Condition 1 in the unconditional form Eq. (8), Λ^(ζ)_µ ρ̂(A_ν)(B_α) = p(µ|ζ)(C^(ζ)_µ)_να; reason: the conditioned correlation is undefined when p(µ|ζ) = 0; Eq. (8) is the form all proofs use
--   - reading: the theory is (contains) the GPT closure of the experiment's states and effects, Algorithm 1 of [13] without symmetrization → hypothesis I.closure.Sub G, the closure being the least family of closed convex cones that contains the data and is closed under tensor products, partial contractions, entanglement swapping and dual swapping; reason: Algorithm 1 of [13] (arXiv:2405.13819v4, p. 4) checks exactly these closure properties of given cones; a construction that turns data into a GPT containing it (closed effect cones, Sec. I A) is the least family passing the checks
--   - correction: S(2) is compact for every GPT (App. IX B lemma), used by the proof → hypothesis G.AppBRegular: D(2) is closed and 1 ⊗ 1 lies in the relative interior of P(2); reason: the App. IX B proof assumes both "by definition", but Sec. I A gives neither at n = 2; without them S(2) need not be compact (see the App. IX B lemma item for counterexamples); excluded: GPTs with a non-closed D(2) or a unit on the relative boundary of P(2)
--   - generalization: a GPT on one space V, both parties using P(1) ⊆ V and D(1) (Sec. I A) → separate local spaces and cones for Alice (effects in V_A) and Bob (states in W = V_B*, effects in W*); reason: Lemma 7 already restricts Alice and Bob to different spaces; the one-space GPT is the case W = V*, Bob's cones being the images of Alice's
--   - encoding: effect and state cones P(n), D(n) for every n → only the levels n = 1, 2, with bipartite states as maps ρ̂ : V_A → W and bipartite effects as maps ϕ̂ : W → V_A, paired by tr(ρ̂ϕ̂); reason: every object of the paper is bipartite (Sec. I A 1); (V_A ⊗ V_B)* ≅ Hom(V_A, V_B*) and V_B ⊗ V_A ≅ Hom(V_B*, V_A) canonically
-- source:
--   Dmello, Xu, Renou, Gross, An operational characterization of finite-dimensional quantum theory, arXiv:2610.03694v2, Corollary 20, p. 12

import Mathlib
import Definitions.hex_2e.hex_f1.Def_OpCharQT_Basic
import Definitions.hex_99.hex_30.Def_OpCharQT_GPT
import Definitions.hex_58.hex_2d.Def_OpCharQT_Experiment
import Definitions.hex_bd.hex_ae.Def_OpCharQT_Semigroup

set_option autoImplicit false

namespace OpCharQT

/-- Corollary 20 (arXiv:2610.03694v2, p. 12). Under the hypotheses of Theorem 19, the CHSH value
of the effective GPT is at most `2√2` and is attained, hence equals `2√2`. -/
theorem corollary_20 {VA W : Type*} [NormedAddCommGroup VA] [NormedSpace ℝ VA] [FiniteDimensional ℝ VA]
    [NormedAddCommGroup W] [NormedSpace ℝ W] [FiniteDimensional ℝ W]
    (G : Theory VA W) (hG : G.IsGPT) (hreg : G.AppBRegular)
    (I : Instance VA W) (hI : I.InGPT G) (hcl : I.closure.Sub G)
    (hθ : 0 < I.θ ∧ I.θ ≤ Real.pi / 4) (hC : I.Condition1)
    (U : Submodule ℝ VA) (hU : IsCompl U (LinearMap.ker (I.ρ : VA →ₗ[ℝ] W)))
    (ρinv : I.rangeρ →L[ℝ] U)
    (hρinv : (I.restrict U hU).ρ.comp ρinv = ContinuousLinearMap.id ℝ I.rangeρ ∧
      ρinv.comp (I.restrict U hU).ρ = ContinuousLinearMap.id ℝ U)
    (P : I.rangeρ →L[ℝ] I.rangeρ) (hP : IsMinIdempotent (I.restrict U hU).Sbar P)
    (m : MeasureTheory.Measure (I.rangeρ →L[ℝ] I.rangeρ))
    (hm : Instance.IsHaarProb ((I.restrict U hU).kerTheta P) m) :
    (∀ ω ∈ ((I.restrict U hU).effectiveGPT ρinv m).S2,
      ∀ e₀ ∈ ((I.restrict U hU).effectiveGPT ρinv m).EA,
      ∀ e₁ ∈ ((I.restrict U hU).effectiveGPT ρinv m).EA,
      ∀ f₀ ∈ ((I.restrict U hU).effectiveGPT ρinv m).EB,
      ∀ f₁ ∈ ((I.restrict U hU).effectiveGPT ρinv m).EB,
        |((I.restrict U hU).effectiveGPT ρinv m).chsh ω e₀ e₁ f₀ f₁| ≤ 2 * Real.sqrt 2) ∧
    ∃ ω ∈ ((I.restrict U hU).effectiveGPT ρinv m).S2,
      ∃ e₀ ∈ ((I.restrict U hU).effectiveGPT ρinv m).EA,
      ∃ e₁ ∈ ((I.restrict U hU).effectiveGPT ρinv m).EA,
      ∃ f₀ ∈ ((I.restrict U hU).effectiveGPT ρinv m).EB,
      ∃ f₁ ∈ ((I.restrict U hU).effectiveGPT ρinv m).EB,
        |((I.restrict U hU).effectiveGPT ρinv m).chsh ω e₀ e₁ f₀ f₁| = 2 * Real.sqrt 2 := by sorry

end OpCharQT
