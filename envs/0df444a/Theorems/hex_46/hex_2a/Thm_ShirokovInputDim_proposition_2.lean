-- Prove2me | Theorems.hex_46.hex_2a.Thm_ShirokovInputDim_proposition_2
-- name    : ShirokovInputDim.proposition_2
-- status  : Open
-- author  : @Iris Ye
-- created : 2026-12-08T09:34:53.476308+00:00
-- url     : https://prove2.me/theorems/462afe74-0e61-54ec-b0db-8aa40e2b8244
-- title:
--   Proposition 2 — continuity bound (19) for the output Holevo quantity in the input-subspace dimension, refinements, tightness and diamond-norm variant
-- statement:
--   Let $\Phi,\Psi:A\to B$ be arbitrary channels between separable systems. Let $\{p_i,\rho_i\}$ and $\{q_i,\sigma_i\}$ be countable ensembles with common labels $i$ whose states are supported by a finite-dimensional subspace $H^0_A\subseteq H_A$, and put $d_A=\dim H^0_A$. Put
--   $$\varepsilon=\tfrac12\sum_i\|p_i\rho_i-q_i\sigma_i\|_1+\delta,$$
--   where $\delta$ is either the Bures distance $\beta(\Phi,\Psi)$ or $\|\Phi-\Psi\|_\diamond^{1/2}$, and $g(\varepsilon)=(1+\varepsilon)h_2\big(\tfrac{\varepsilon}{1+\varepsilon}\big)$. For both choices of $\delta$:
--
--   - **(a)** Both output Holevo quantities are finite and
--   $$|\chi_\Phi(\{p_i,\rho_i\})-\chi_\Psi(\{q_i,\sigma_i\})|\le\varepsilon\log d_A+\varepsilon\log2+2g(\varepsilon).\qquad(19)$$
--   - **(b)** If $\Phi=\Psi$, the summand $\varepsilon\log2$ can be removed.
--   - **(c)** If $\Phi(\rho_i)=\Psi(\sigma_i)$ for all $i$, the factor 2 in $2g(\varepsilon)$ can be removed.
--
--   **Tightness.** (19) is tight in each of the cases (d) $\Phi=\Psi$ and (e) $\{p_i,\rho_i\}=\{q_i,\sigma_i\}$: the coefficient 1 of $\varepsilon\log d_A$ cannot be lowered. For every $c<1$ and $\varepsilon_0>0$ there is $d_0$ such that for every $d\ge d_0$ there are data of that case, with $\delta=\beta(\Phi,\Psi)$, $d_A=d$ and $0<\varepsilon\le\varepsilon_0$, whose left-hand side is at least $c\,\varepsilon\log d$.
--
--   Differences from the source:
--   - encoding: separable (finite- or infinite-dimensional) Hilbert spaces H, states S(H), trace norm, completed tensor products, channels (CPTP maps T(H_A) → T(H_B)) → ℓ²(I) for a countable basis-label type I (product labels for tensor products), coefficient arrays, the published nuclear trace class, states and CPTP channels (Dependency50.P33, Frontier18.P01); reason: every separable Hilbert space has a countable orthonormal basis; the same objects and values; footnote 1's infinite-dimensional systems are included, finite ones as well
--   - generalization: systems A, B, C, D, E, … are assumed infinite-dimensional (footnote 1, p. 6: 'Here and in what follows'), except where the statement itself makes a system finite → every countable basis-label type, finite or infinite (finite-dimensional systems admitted); reason: the statement over all countable label types contains every infinite-dimensional instance, so it specializes to the source's statement; the finite-dimensional instances are true as well (a finite system embeds isometrically into an infinite one, and every quantity in the statement is unchanged by such an embedding)
--   - encoding: β(Φ, Ψ) = inf ‖V_Φ − V_Ψ‖ over common Stinespring representations with an environment E (3) → bures Φ Ψ: infimum in [0, ∞] over every countable environment label type E and every pair of Stinespring isometries into ℓ²(B × E), operator norm; used through toReal; reason: the paper's environments are separable; the infimum is over a nonempty set (Stinespring's theorem) and is ≤ 2, so toReal is the printed number
--   - reading: ‖Φ − Ψ‖⋄ = sup over ρ ∈ T(H_AR), ‖ρ‖₁ = 1, of ‖(Φ − Ψ) ⊗ Id_R(ρ)‖₁ with R unspecified → diamondDist: the same supremum over trace-class X on ℓ²(A × A) with ‖X‖₁ = 1, i.e. R a copy of A; reason: the paper does not fix R; R ≅ A is the standard choice and already attains the diamond norm
--   - encoding: ensembles {p_i, ρ_i}, {q_i, σ_i} of states supported by H⁰_A, ε summing over i → two ℕ-labelled countable ensembles on the same labels; the support condition on their average states ρ̄, σ̄ (K^⊥ ⊆ ker), K a finite-dimensional submodule of ℓ²(A), d_A = finrank K; reason: for positive weights supp ρ̄ ⊆ K iff every ρ_i with p_i > 0 is supported by K; zero-weight states affect neither χ nor ε
--   - encoding: |χ_Φ − χ_Ψ| with [0, ∞]-valued Holevo quantities → finiteness of both as conclusions of (a), then bounds on their toReal; reason: the values are finite by the finite input-support bound (p. 8); the printed difference presupposes it
--   - encoding: 'If Φ(ρ_i) ≡ Ψ(σ_i)' → Φ(ρ_i) = Ψ(σ_i) for every label i; reason: the same condition
--   - reading: 'tight' (cases Φ = Ψ and {p_i, ρ_i} = {q_i, σ_i}, ε as in (19) with δ = β, d = d_A; not defined in the paper, which refers to [15]) → optimality of the coefficient 1 of ε log d: for every c < 1 and ε₀ > 0 there is d₀ such that for every d ≥ d₀ there are admissible data (systems, channels, states, chosen existentially) of the case with dimension parameter d and 0 < ε ≤ ε₀ whose left-hand side is ≥ c ε log d; reason: the planned reading of tightness (BRIEF pitfalls); the paper's witnesses (erasure channels, [15]'s examples) are of this form for large d_A
--   - encoding: log of unspecified base → natural logarithm (Real.log), entropies in nats; reason: every term of every bound scales by the same factor under a change of base
-- source:
--   M. E. Shirokov, Continuity bounds for information characteristics of quantum channels depending on input dimension, arXiv:1604.00568v1, Proposition 2, p. 8

import Mathlib
import Definitions.hex_17.hex_43.Def_QAlgorithms_Papers_Independent_Frontier18_P01
import Definitions.hex_3d.hex_d2.Def_QAlgorithms_Papers_Independent_Claimed50_P39
import Definitions.hex_19.hex_fb.Def_QAlgorithms_Papers_Independent_Renew46_P08
import Definitions.hex_13.hex_76.Def_QAlgorithms_Papers_Independent_Intakenext100_P02
import Definitions.hex_29.hex_16.Def_ShirokovInputDim_Systems
import Definitions.hex_d3.hex_a6.Def_ShirokovInputDim_Distances

open scoped ENNReal

namespace ShirokovInputDim

open QAlgorithms.RealRegisters (Hilbert)
open QAlgorithms.Papers.Independent.Frontier18.P01 (Channel CountableStateEnsemble)
open QAlgorithms.Papers.Independent.Claimed50.P39 (g)
open QAlgorithms.Papers.Independent.Renew46.P08 (countableAverage distance0)
open QAlgorithms.Papers.Independent.Intakenext100.P02 (countableOutputHolevo)

/-- Proposition 2 (arXiv:1604.00568v1, p. 8). Let `Φ, Ψ : A → B` be arbitrary channels between
separable systems and let `{pᵢ, ρᵢ}`, `{qᵢ, σᵢ}` be countable ensembles (common labels `i ∈ ℕ`) of
states supported by a finite-dimensional subspace `H⁰_A ⊆ H_A` (support of the average states),
`d_A = dim H⁰_A`. Write `ε = ½ Σᵢ ‖pᵢρᵢ − qᵢσᵢ‖₁ + δ`, where `δ` is either the Bures distance
`β(Φ, Ψ)` or `‖Φ − Ψ‖⋄^{1/2}`, and `g(ε) = (1 + ε) h₂(ε/(1 + ε))`. Then, for both choices of `δ`:
(a) both output Holevo quantities are finite and
    `|χ_Φ({pᵢ, ρᵢ}) − χ_Ψ({qᵢ, σᵢ})| ≤ ε log d_A + ε log 2 + 2g(ε)` (19);
(b) if `Φ = Ψ`, the summand `ε log 2` can be removed;
(c) if `Φ(ρᵢ) = Ψ(σᵢ)` for all `i`, the factor 2 of `2g(ε)` can be removed.
Moreover (19) is tight (the coefficient 1 of `ε log d_A` cannot be lowered) in each of the cases
(d) `Φ = Ψ` and (e) `{pᵢ, ρᵢ} = {qᵢ, σᵢ}`: for every `c < 1` and `ε₀ > 0` there is `d₀` such that
for every `d ≥ d₀` there are admissible data of that case with `d_A = d`, `0 < ε ≤ ε₀` and
`|χ_Φ({pᵢ, ρᵢ}) − χ_Ψ({qᵢ, σᵢ})| ≥ c ε log d` (with `δ = β(Φ, Ψ)`). -/
theorem proposition_2 :
    (∀ {A B : Type} [Countable A] [Countable B] (Φ Ψ : Channel A B)
      (e f : CountableStateEnsemble A) (K : Submodule ℂ (Hilbert A)) [FiniteDimensional ℂ K],
      SupportedIn (countableAverage e) K → SupportedIn (countableAverage f) K →
      ∀ δ ∈ ({(bures Φ Ψ).toReal, Real.sqrt (diamondDist Φ.val Ψ.val).toReal} : Set ℝ),
        let ε := (distance0 e f).toReal + δ
        let d : ℝ := Module.finrank ℂ K
        (countableOutputHolevo Φ.val e < ⊤ ∧ countableOutputHolevo Ψ.val f < ⊤ ∧
          |(countableOutputHolevo Φ.val e).toReal - (countableOutputHolevo Ψ.val f).toReal| ≤
            ε * Real.log d + ε * Real.log 2 + 2 * g ε) ∧
        (Φ = Ψ →
          |(countableOutputHolevo Φ.val e).toReal - (countableOutputHolevo Ψ.val f).toReal| ≤
            ε * Real.log d + 2 * g ε) ∧
        ((∀ n, Φ.val (e.state n).coefficients = Ψ.val (f.state n).coefficients) →
          |(countableOutputHolevo Φ.val e).toReal - (countableOutputHolevo Ψ.val f).toReal| ≤
            ε * Real.log d + ε * Real.log 2 + g ε)) ∧
    (∀ c : ℝ, c < 1 → ∀ ε₀ : ℝ, 0 < ε₀ → ∃ d₀ : ℕ, ∀ d : ℕ, d₀ ≤ d →
      ∃ (A B : Type) (_ : Countable A) (_ : Countable B) (Φ : Channel A B)
        (e f : CountableStateEnsemble A) (K : Submodule ℂ (Hilbert A)),
        Module.finrank ℂ K = d ∧ SupportedIn (countableAverage e) K ∧
        SupportedIn (countableAverage f) K ∧
        0 < (distance0 e f).toReal + (bures Φ Φ).toReal ∧
        (distance0 e f).toReal + (bures Φ Φ).toReal ≤ ε₀ ∧
        c * ((distance0 e f).toReal + (bures Φ Φ).toReal) * Real.log d ≤
          |(countableOutputHolevo Φ.val e).toReal - (countableOutputHolevo Φ.val f).toReal|) ∧
    (∀ c : ℝ, c < 1 → ∀ ε₀ : ℝ, 0 < ε₀ → ∃ d₀ : ℕ, ∀ d : ℕ, d₀ ≤ d →
      ∃ (A B : Type) (_ : Countable A) (_ : Countable B) (Φ Ψ : Channel A B)
        (e : CountableStateEnsemble A) (K : Submodule ℂ (Hilbert A)),
        Module.finrank ℂ K = d ∧ SupportedIn (countableAverage e) K ∧
        0 < (distance0 e e).toReal + (bures Φ Ψ).toReal ∧
        (distance0 e e).toReal + (bures Φ Ψ).toReal ≤ ε₀ ∧
        c * ((distance0 e e).toReal + (bures Φ Ψ).toReal) * Real.log d ≤
          |(countableOutputHolevo Φ.val e).toReal - (countableOutputHolevo Ψ.val e).toReal|) := by sorry

end ShirokovInputDim
