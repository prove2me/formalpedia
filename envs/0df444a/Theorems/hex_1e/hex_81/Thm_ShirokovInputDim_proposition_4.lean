-- Prove2me | Theorems.hex_1e.hex_81.Thm_ShirokovInputDim_proposition_4
-- name    : ShirokovInputDim.proposition_4
-- status  : Open
-- author  : @Iris Ye
-- created : 2026-12-08T09:34:39.867344+00:00
-- url     : https://prove2.me/theorems/1e81e99b-e1fc-5e5f-9112-5bfaefe08569
-- title:
--   Proposition 4 — telescopic continuity bound for $n$ copies in the geometric mean of the input ranks, tightness and diamond-norm variant
-- statement:
--   Fix $n\in\mathbb N$, $n\ge1$. Let $\Phi,\Psi:A\to B$ be arbitrary channels and let $C,D$ be any systems (all separable). Let $\rho$ be a state of $H_A^{\otimes n}\otimes H_{CD}$ whose one-site marginals $\rho_{A_1},\dots,\rho_{A_n}$ have finite ranks at most $r_1,\dots,r_n$. Put $d_A=\big[\prod_{k=1}^nr_k\big]^{1/n}$, and let $\varepsilon$ be either $\beta(\Phi,\Psi)$ or $\|\Phi-\Psi\|_\diamond^{1/2}$.
--
--   - **(a)** Both values are finite and
--   $$|I(B^n:D|C)_{\Phi^{\otimes n}\otimes\mathrm{Id}_{CD}(\rho)}-I(B^n:D|C)_{\Psi^{\otimes n}\otimes\mathrm{Id}_{CD}(\rho)}|\le2n(\varepsilon\log(2d_A)+g(\varepsilon)).$$
--   With $r_k=\operatorname{rank}\rho_{A_k}$ this is the printed bound.
--   - **(b) Tightness.** The bound is tight even for trivial $C$, for the given $n$ and large $d_A$. For every $c<2n$ and $\varepsilon_0>0$ there is $d_0$ such that for every $d\ge d_0$ there are channels $\Phi,\Psi$, a system $D$ and a state $\rho$ of $A^nD$ with the following properties: all its one-site marginals have rank exactly $d$ (so $d_A=d$), $0<\beta(\Phi,\Psi)\le\varepsilon_0$, and the left-hand side is at least $c\,\beta(\Phi,\Psi)\log d$.
--
--   Differences from the source:
--   - encoding: separable (finite- or infinite-dimensional) Hilbert spaces H, states S(H), trace norm, completed tensor products, channels (CPTP maps T(H_A) → T(H_B)) → ℓ²(I) for a countable basis-label type I (product labels for tensor products), coefficient arrays, the published nuclear trace class, states and CPTP channels (Dependency50.P33, Frontier18.P01); reason: every separable Hilbert space has a countable orthonormal basis; the same objects and values; footnote 1's infinite-dimensional systems are included, finite ones as well
--   - generalization: systems A, B, C, D, E, … are assumed infinite-dimensional (footnote 1, p. 6: 'Here and in what follows'), except where the statement itself makes a system finite → every countable basis-label type, finite or infinite (finite-dimensional systems admitted); reason: the statement over all countable label types contains every infinite-dimensional instance, so it specializes to the source's statement; the finite-dimensional instances are true as well (a finite system embeds isometrically into an infinite one, and every quantity in the statement is unchanged by such an embedding)
--   - encoding: β(Φ, Ψ) = inf ‖V_Φ − V_Ψ‖ over common Stinespring representations with an environment E (3) → bures Φ Ψ: infimum in [0, ∞] over every countable environment label type E and every pair of Stinespring isometries into ℓ²(B × E), operator norm; used through toReal; reason: the paper's environments are separable; the infimum is over a nonempty set (Stinespring's theorem) and is ≤ 2, so toReal is the printed number
--   - reading: ‖Φ − Ψ‖⋄ = sup over ρ ∈ T(H_AR), ‖ρ‖₁ = 1, of ‖(Φ − Ψ) ⊗ Id_R(ρ)‖₁ with R unspecified → diamondDist: the same supremum over trace-class X on ℓ²(A × A) with ‖X‖₁ = 1, i.e. R a copy of A; reason: the paper does not fix R; R ≅ A is the standard choice and already attains the diamond norm
--   - encoding: n ∈ ℕ; ρ ∈ S(H_A^{⊗n} ⊗ H_CD); Φ^{⊗n} ⊗ Id_CD → 1 ≤ n; registers (Fin n → A) × (D × C); Φ^{⊗n} = tensorPow (iterated published channelTensorAction, acting on entangled inputs) followed by tensorApply; reason: d_A^{1/n} needs n ≥ 1; a labelling of the factors; the same map
--   - encoding: d_A = [∏ rank ρ_{A_k}]^{1/n} for finite-rank ρ_{A_k} → for all r : Fin n → ℕ with RankAtMost ρ_{A_k} (r k): the bound with d_A = (∏ r_k)^{1/n} (real rpow); reason: the bound increases in each r_k, so the statement for all upper bounds is equivalent to the one at the exact ranks
--   - encoding: |ΔI| for [0, ∞]-valued conditional mutual informations → finiteness of both as conclusions, then the bound on their toReal; reason: finite by the finite rank of the ρ_{A_k} (p. 12); the printed difference presupposes it
--   - reading: 'tight' (for each n ≥ 1, trivial C, ε = β, d_A = d with all one-site ranks exactly d; not defined in the paper, which refers to [15]) → optimality of the coefficient 2n of ε log d: for every c < 2n and ε₀ > 0 there is d₀ such that for every d ≥ d₀ there are admissible data (systems, channels, states, chosen existentially) of the case with dimension parameter d and 0 < ε ≤ ε₀ whose left-hand side is ≥ c ε log d; reason: the planned reading of tightness (BRIEF pitfalls); the paper's witnesses (erasure channels, [15]'s examples) are of this form for large d_A
--   - encoding: log of unspecified base → natural logarithm (Real.log), entropies in nats; reason: every term of every bound scales by the same factor under a change of base
-- source:
--   M. E. Shirokov, Continuity bounds for information characteristics of quantum channels depending on input dimension, arXiv:1604.00568v1, Proposition 4, p. 11

import Mathlib
import Definitions.hex_cb.hex_b4.Def_QAlgorithms_Papers_Independent_Dependency50_P33
import Definitions.hex_17.hex_43.Def_QAlgorithms_Papers_Independent_Frontier18_P01
import Definitions.hex_3d.hex_d2.Def_QAlgorithms_Papers_Independent_Claimed50_P39
import Definitions.hex_19.hex_fb.Def_QAlgorithms_Papers_Independent_Renew46_P08
import Definitions.hex_29.hex_16.Def_ShirokovInputDim_Systems
import Definitions.hex_d3.hex_a6.Def_ShirokovInputDim_Distances

open scoped ENNReal

namespace ShirokovInputDim

open QAlgorithms.Papers.Independent.Dependency50.P33 (State tensorApply)
open QAlgorithms.Papers.Independent.Frontier18.P01 (Channel RankAtMost)
open QAlgorithms.Papers.Independent.Claimed50.P39 (g)
open QAlgorithms.Papers.Independent.Renew46.P08 (qcmi)

/-- Proposition 4 (arXiv:1604.00568v1, p. 11). Fix `n ∈ ℕ`, `n ≥ 1`. Let `Φ, Ψ : A → B` be
arbitrary channels and `C, D` any systems (all separable). Let `ρ` be a state of
`H_A^{⊗n} ⊗ H_{CD}` (registers `(Fin n → A) × (D × C)`) whose one-site marginals
`ρ_{A_1}, …, ρ_{A_n}` have finite ranks `≤ r_1, …, r_n`, and let
`d_A = [∏ₖ r_k]^{1/n}`, `ε = β(Φ, Ψ)` or `ε = ‖Φ − Ψ‖⋄^{1/2}`. Then
(a) both values are finite and
    `|I(Bⁿ:D|C)_{Φ^{⊗n}⊗Id_{CD}(ρ)} − I(Bⁿ:D|C)_{Ψ^{⊗n}⊗Id_{CD}(ρ)}| ≤ 2n(ε log(2d_A) + g(ε))`;
    at `r_k = rank ρ_{A_k}` this is the printed bound.
(b) The bound is tight even for trivial `C`, for the given `n` and large `d_A`: for every
    `c < 2n` and `ε₀ > 0` there is `d₀` such that for every `d ≥ d₀` there are channels
    `Φ, Ψ : A → B`, a system `D` and a state `ρ` of `A^n D` whose one-site marginals all have
    rank exactly `d` (so `d_A = d`), with `0 < β(Φ, Ψ) ≤ ε₀` and left-hand side
    `≥ c β(Φ, Ψ) log d`. -/
theorem proposition_4 (n : ℕ) (hn : 1 ≤ n) :
    (∀ {A B C D : Type} [Countable A] [Countable B] [Countable C] [Countable D]
      (Φ Ψ : Channel A B) (ρ : State ((Fin n → A) × (D × C))) (r : Fin n → ℕ),
      (∀ k, RankAtMost (siteMarginal k ρ.coefficients) (r k)) →
      ∀ ε ∈ ({(bures Φ Ψ).toReal, Real.sqrt (diamondDist Φ.val Ψ.val).toReal} : Set ℝ),
        let dA : ℝ := (∏ k, (r k : ℝ)) ^ ((1 : ℝ) / n)
        qcmi (tensorApply (tensorPow Φ.val n) ρ.coefficients) < ⊤ ∧
        qcmi (tensorApply (tensorPow Ψ.val n) ρ.coefficients) < ⊤ ∧
        |(qcmi (tensorApply (tensorPow Φ.val n) ρ.coefficients)).toReal -
            (qcmi (tensorApply (tensorPow Ψ.val n) ρ.coefficients)).toReal| ≤
          2 * n * (ε * Real.log (2 * dA) + g ε)) ∧
    (∀ c : ℝ, c < 2 * n → ∀ ε₀ : ℝ, 0 < ε₀ → ∃ d₀ : ℕ, ∀ d : ℕ, d₀ ≤ d →
      ∃ (A B D : Type) (_ : Countable A) (_ : Countable B) (_ : Countable D)
        (Φ Ψ : Channel A B) (ρ : State ((Fin n → A) × (D × Unit))),
        (∀ k, HasRank (siteMarginal k ρ.coefficients) d) ∧
        0 < (bures Φ Ψ).toReal ∧ (bures Φ Ψ).toReal ≤ ε₀ ∧
        c * (bures Φ Ψ).toReal * Real.log d ≤
          |(qcmi (tensorApply (tensorPow Φ.val n) ρ.coefficients)).toReal -
              (qcmi (tensorApply (tensorPow Ψ.val n) ρ.coefficients)).toReal|) := by sorry

end ShirokovInputDim
