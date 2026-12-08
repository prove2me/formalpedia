-- Prove2me | Theorems.hex_19.hex_00.Thm_SutterCapApprox_proposition_3_15
-- name    : SutterCapApprox.proposition_3_15
-- status  : Open
-- author  : @Iris Ye
-- created : 2026-12-08T09:37:32.052069+00:00
-- url     : https://prove2.me/theorems/19000427-30ab-5537-a0f8-13284dd8e82c
-- title:
--   Proposition 3.15 (corrected: form (28) only for nondegenerate budgets): continuous $G_\nu$ is well defined, convex, $C^1$ with $\nabla G_\nu=\int_R\rho_xp^\lambda_\nu$, $\frac1\nu$-Lipschitz
-- statement:
--   In Section 3's setting — $R\subseteq\mathbb R_{\ge0}$ compact, $x\mapsto\rho_x$ measurable with density-matrix values and $\gamma>0$ (Assumption 3.6), a cost $s\in L^\infty(R)$ with Assumption 3.2 and a budget $S$ met by some density ($\langle p,s\rangle=S$, $p\in D(R)$; no input constraint is $s=0$, $S=0$) — and for every $\nu>0$: the function $G_\nu(\lambda)$ of (27) is well defined (its maximum is attained, by a density $p^\lambda_\nu$ unique up to null sets, which has the form $p^\lambda_\nu(x)=2^{\mu_1+\frac1\nu(\operatorname{tr}\rho_x\lambda-H(\rho_x))+\mu_2s(x)}$ of (28) when there is no constraint or $S$ lies strictly between $\langle p_1,s\rangle$ and $\langle p_2,s\rangle$ for two densities) and continuously differentiable at any $\lambda\in H^M$. Moreover, it is convex and its gradient $\nabla G_\nu(\lambda)=\int_R\rho_xp^\lambda_\nu(x)\,dx$ is Lipschitz continuous with constant $L_\nu=1/\nu$ with respect to the Frobenius norm.
--
--   Differences from the source:
--   - correction: the maximizer of (27) has the form (28), 2^{μ₁ + (tr ρ_xλ − H(ρ_x))/ν + μ₂ s(x)}, for every budget → the form (28) is asserted when s = 0, S = 0 or S lies strictly between ⟨p₁, s⟩ and ⟨p₂, s⟩ for two densities; existence, a.e. uniqueness, convexity, differentiability and the Lipschitz bound are stated for every feasible budget; reason: false at a boundary budget: R = [0,2], s = 0 on [0,1], s(x) = x − 1 on [1,2], S = 0: every feasible density vanishes a.e. on (1,2], so the maximizer (the Gibbs density on [0,1]) is not of the form (28), which is positive everywhere for finite μ₁, μ₂. Excluded cases: the form (28) at budgets on the boundary of {⟨p, s⟩ : p ∈ D(R)}
--   - encoding: G, G_ν of (27) as suprema over densities with ⟨p, s⟩ = S → hypothesis that such a density exists; reason: only excludes budgets for which the printed objects are undefined (it also implies Leb(R) > 0)
--   - reading: 'well defined' → a maximizer of (27) exists, any two agree a.e. on R (and it has the form (28) a.e. in the nondegenerate case); reason: the paper's (28) (p. 12) is the optimizer Proposition 3.15 refers to; densities are L¹ classes
--   - encoding: continuously differentiable at λ ∈ H^M with gradient ∫_R ρ_x p^λ_ν → Frobenius gradient of G_ν at λ and Frobenius continuity of the gradient map; reason: differentiability on the real space H^M with ⟨·,·⟩_F
--   - encoding: G_ν(λ) = max over p ∈ D(R) with ⟨p, s⟩ = S (27) → supremum over those densities with p log p integrable on R; reason: a density with ∫ p log p = +∞ has h(p) = −∞ and never attains the maximum; Lean's integral of a non-integrable function is 0
--   - encoding: s ∈ L∞(R) and Assumption 3.2 (operator K of type 𝒦 with s ≥ tr ρ_x K; s lower semicontinuous with compact sublevel sets) → s measurable, bounded on R and lower semicontinuous on R; reason: in finite dimension 3.2(i) holds with K = (inf_R s)·1 for bounded s; on compact R, sublevel sets of a lower semicontinuous s are compact
--   - encoding: Assumption 3.6 (standing from p. 12) → hypothesis 0 < γ; reason: standing assumption of the section
--   - encoding: a cq channel x ↦ ρ_x on R → entrywise measurable ρ with density-matrix values on R; reason: needed for the integrals
--   - encoding: dim H = M → hypothesis 1 ≤ M; reason: the paper's Hilbert space is nonzero
-- source:
--   D. Sutter, T. Sutter, P. Mohajerin Esfahani and R. Renner, Efficient Approximation of Quantum Channel Capacities, arXiv:1407.8202v1, Proposition 3.15, p. 14

import Definitions.hex_2d.hex_da.Def_SuperaddPerm_QuantumBasics
import Definitions.hex_f7.hex_1f.Def_ShadowTomography_QuantumLB_vnEntropy
import Definitions.hex_99.hex_7b.Def_SutterCapApprox_Basic
import Definitions.hex_90.hex_16.Def_SutterCapApprox_Discrete
import Definitions.hex_8c.hex_9b.Def_SutterCapApprox_Algorithms
import Definitions.hex_73.hex_02.Def_SutterCapApprox_Continuous
open Matrix MeasureTheory
open ShadowTomography.QuantumLB (vnEntropy)

set_option autoImplicit false

namespace SutterCapApprox

/-- Proposition 3.15 (Lipschitz constant of `∇G_ν`), arXiv:1407.8202v1, p. 14. The function
`G_ν(λ)` of (27) is well defined (its maximum is attained, by a density unique up to null sets)
and continuously differentiable at any `λ ∈ H^M`. Moreover, it is convex and its gradient
`∇G_ν(λ) = ∫_R ρ_x p^λ_ν(x) dx` is Lipschitz continuous with constant `L_ν = 1/ν` with respect to
the Frobenius norm. Setting: a compact `R ⊆ ℝ_{≥0}`, a cost `s` (bounded, Assumption 3.2) and a
budget `S` met by some density. The maximizer has the form (28) whenever there is no input
constraint (`s = 0`, `S = 0`) or `S` lies strictly between the values `⟨p, s⟩` of two densities. -/
theorem proposition_3_15 {M : ℕ} (hM : 1 ≤ M) (R : Set ℝ) (hRc : IsCompact R)
    (hR0 : R ⊆ Set.Ici 0)
    (ρ : ℝ → Matrix (Fin M) (Fin M) ℂ) (hρ : ∀ x ∈ R, SuperaddPerm.IsDensity (ρ x))
    (hρm : ∀ i j, Measurable fun x => ρ x i j)
    (hγ : 0 < gammaR ρ R)
    (s : ℝ → ℝ) (hsm : Measurable s) (hsb : ∃ C : ℝ, ∀ x ∈ R, |s x| ≤ C)
    (hs32 : LowerSemicontinuousOn s R) (S : ℝ) (hfeas : (feasC R s S).Nonempty)
    (ν : ℝ) (hν : 0 < ν) :
    (∀ lam : Matrix (Fin M) (Fin M) ℂ, lam.IsHermitian →
      (∃ p, IsSmoothMaximizerC ρ R s S ν lam p) ∧
      (∀ p q, IsSmoothMaximizerC ρ R s S ν lam p → IsSmoothMaximizerC ρ R s S ν lam q →
        p =ᵐ[volume.restrict R] q) ∧
      ((((∀ x ∈ R, s x = 0) ∧ S = 0) ∨
          ∃ p1 p2 : ℝ → ℝ, IsDensityOn R p1 ∧ IsDensityOn R p2 ∧
            ∫ x in R, s x * p1 x < S ∧ S < ∫ x in R, s x * p2 x) →
        ∀ p, IsSmoothMaximizerC ρ R s S ν lam p → ∃ μ1 μ2 : ℝ, ∀ᵐ x ∂(volume.restrict R),
          p x = (2 : ℝ) ^ (μ1 + ((ρ x * lam).trace.re - vnEntropy (ρ x)) / ν + μ2 * s x))) ∧
    ConvexOn ℝ {A : Matrix (Fin M) (Fin M) ℂ | A.IsHermitian} (GnuC ρ R s S ν) ∧
    (∀ lam : Matrix (Fin M) (Fin M) ℂ, lam.IsHermitian →
      HasFrobGradientAt (GnuC ρ R s S ν) (gradGnuC ρ R s S ν lam) lam ∧
      FrobContinuousAt (gradGnuC ρ R s S ν) lam) ∧
    (∀ lam lam' : Matrix (Fin M) (Fin M) ℂ, lam.IsHermitian → lam'.IsHermitian →
      frobNorm (gradGnuC ρ R s S ν lam - gradGnuC ρ R s S ν lam') ≤
        (1 / ν) * frobNorm (lam - lam')) := by sorry

end SutterCapApprox
