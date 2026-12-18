-- Prove2me | Theorems.hex_35.hex_a7.Thm_OpCharQT_lemma_11
-- name    : OpCharQT.lemma_11
-- status  : Proved
-- author  : @Iris Ye
-- created : 2026-12-07T09:18:44.936296+00:00
-- url     : https://prove2.me/theorems/35a7dcec-968f-5ce5-a674-56a2a6dddf8f
-- title:
--   Lemma 11: $\vartheta$ extends to a continuous homomorphism $\bar S\to\mathbb Z_2^2$ (corrected: App. IX B regularity of $G$)
-- statement:
--   Throughout, $(V_A, W)$ are finite-dimensional real spaces, $W=V_B^*$ being the space of Bob's unnormalized states; a bipartite state $\rho$ is recorded as $\hat\rho:V_A\to W$, $e\mapsto\rho(e\otimes\cdot)$, and Erwin's effects as $\hat\phi^{(r)}_\mu:W\to V_A$. The **standing hypotheses** are: $G$ is a GPT (Sec. I A) with the two regularity conditions of App. IX B ($D(2)$ closed, $1\otimes 1$ in the relative interior of $P(2)$); the instance lies in $G$ (Alice's and Bob's effects $e_s,f_t$ are effects of $G$, Erwin's effects form measurements, $\rho\in S(2)$); $G$ contains the GPT closure of the experiment's data; $\theta\in(0,\pi/4]$; and Condition 1 holds in the form of Eq. (8).
--
--   Assume moreover that $\hat\rho$ is invertible. Then $\vartheta$ extends from $S$ to $\bar S$:
--
--   1. every $x\in\bar S$ is a limit point of exactly one of the four classes $\{\tilde\Lambda^{(\vec 0_N)}_{\vec\mu}\mid\vartheta(\vec\mu)=\mu\}$, which defines $\bar\vartheta(x)=\mu$;
--   2. $\bar\vartheta(\tilde\Lambda^{(\vec 0_N)}_{\vec\mu})=\vartheta(\vec\mu)=\bigoplus_i\mu_i$ for every nonempty $\vec\mu$ (so $\vartheta$ is well defined on maps);
--   3. $\bar\vartheta$ is locally constant on $\bar S$ (continuous into the discrete group $\mathbb Z_2^2$);
--   4. $\bar\vartheta(xy)=\bar\vartheta(x)+\bar\vartheta(y)$ for $x,y\in\bar S$;
--   5. for every idempotent $P$ of a minimal right ideal, $\bar\vartheta(P)=0$ and $\bar\vartheta$ restricted to $G_P$ is a group homomorphism.
--
--   The kernel of $\bar\vartheta$ on $G_P$ is the normal subgroup over which the paper averages to obtain $\Pi_\varphi$.
--
--   Differences from the source:
--   - correction: S(2) is compact for every GPT (App. IX B lemma), used by the proof → hypothesis G.AppBRegular: D(2) is closed and 1 ⊗ 1 lies in the relative interior of P(2); reason: the App. IX B proof assumes both "by definition", but Sec. I A gives neither at n = 2; without them S(2) need not be compact (see the App. IX B lemma item for counterexamples); excluded: GPTs with a non-closed D(2) or a unit on the relative boundary of P(2)
--   - reading: the theory is (contains) the GPT closure of the experiment's states and effects, Algorithm 1 of [13] without symmetrization → hypothesis I.closure.Sub G, the closure being the least family of closed convex cones that contains the data and is closed under tensor products, partial contractions, entanglement swapping and dual swapping; reason: Algorithm 1 of [13] (arXiv:2405.13819v4, p. 4) checks exactly these closure properties of given cones; a construction that turns data into a GPT containing it (closed effect cones, Sec. I A) is the least family passing the checks
--   - reading: Condition 1 (correlation matrices conditioned on the outcomes) → Condition 1 in the unconditional form Eq. (8), Λ^(ζ)_µ ρ̂(A_ν)(B_α) = p(µ|ζ)(C^(ζ)_µ)_να; reason: the conditioned correlation is undefined when p(µ|ζ) = 0; Eq. (8) is the form all proofs use
--   - reading: ρ̂ assumed invertible "without loss of generality" from Sec. III D on → hypothesis that ρ̂ is bijective; reason: standing assumption of the paper after Lemma 7; the reduction itself is the Lemma 7 item
--   - generalization: a GPT on one space V, both parties using P(1) ⊆ V and D(1) (Sec. I A) → separate local spaces and cones for Alice (effects in V_A) and Bob (states in W = V_B*, effects in W*); reason: Lemma 7 already restricts Alice and Bob to different spaces; the one-space GPT is the case W = V*, Bob's cones being the images of Alice's
--   - encoding: effect and state cones P(n), D(n) for every n → only the levels n = 1, 2, with bipartite states as maps ρ̂ : V_A → W and bipartite effects as maps ϕ̂ : W → V_A, paired by tr(ρ̂ϕ̂); reason: every object of the paper is bipartite (Sec. I A 1); (V_A ⊗ V_B)* ≅ Hom(V_A, V_B*) and V_B ⊗ V_A ≅ Hom(V_B*, V_A) canonically
--   - reading: "ϑ : S → ℤ₂² can be extended" by assigning "the limiting value of ϑ(µ⃗) to the limit point" → ϑ̄ assigns to x the class of which it is a limit point; uniqueness of that class, agreement with ϑ on S, local constancy and multiplicativity are stated; reason: the extension is well defined only if the class is unique, which the proof's distance-2 separation provides; "by continuity" means continuous into the discrete ℤ₂²
-- source:
--   Dmello, Xu, Renou, Gross, An operational characterization of finite-dimensional quantum theory, arXiv:2610.03694v2, Lemma 11, p. 7

import Mathlib
import Definitions.hex_2e.hex_f1.Def_OpCharQT_Basic
import Definitions.hex_99.hex_30.Def_OpCharQT_GPT
import Definitions.hex_58.hex_2d.Def_OpCharQT_Experiment
import Definitions.hex_bd.hex_ae.Def_OpCharQT_Semigroup

set_option autoImplicit false

namespace OpCharQT

/-- Lemma 11 (arXiv:2610.03694v2, p. 7). Under the standing hypotheses, `ϑ` extends from `S` to
`S̄`: every point of `S̄` is a limit point of exactly one class `{Λ̃^{(0_N)}_{μ⃗} | ϑ(μ⃗) = μ}`;
the resulting `ϑ̄` agrees with `ϑ` on `S`, is locally constant (continuous into the discrete
`ℤ₂²`) and multiplicative on `S̄`; its restriction to each `G_P` is a group homomorphism. -/
theorem lemma_11 {VA W : Type*} [NormedAddCommGroup VA] [NormedSpace ℝ VA] [FiniteDimensional ℝ VA]
    [NormedAddCommGroup W] [NormedSpace ℝ W] [FiniteDimensional ℝ W]
    (G : Theory VA W) (hG : G.IsGPT) (hreg : G.AppBRegular)
    (I : Instance VA W) (hI : I.InGPT G) (hcl : I.closure.Sub G)
    (hθ : 0 < I.θ ∧ I.θ ≤ Real.pi / 4) (hC : I.Condition1)
    (hinv : Function.Bijective I.ρ) :
    (∀ x ∈ I.Sbar, ∃! μ : Z22, x ∈ closure (I.Smu μ)) ∧
    (∀ μs : List Z22, μs ≠ [] → I.thetaBar (I.normChain (Instance.zeros μs)) = vartheta μs) ∧
    (∀ x ∈ I.Sbar, ∀ᶠ y in nhdsWithin x I.Sbar, I.thetaBar y = I.thetaBar x) ∧
    (∀ x ∈ I.Sbar, ∀ y ∈ I.Sbar, I.thetaBar (x * y) = I.thetaBar x + I.thetaBar y) ∧
    ∀ P : W →L[ℝ] W, IsMinIdempotent I.Sbar P →
      I.thetaBar P = 0 ∧
      ∀ g ∈ GP I.Sbar P, ∀ h ∈ GP I.Sbar P, I.thetaBar (g * h) = I.thetaBar g + I.thetaBar h := by sorry

end OpCharQT
