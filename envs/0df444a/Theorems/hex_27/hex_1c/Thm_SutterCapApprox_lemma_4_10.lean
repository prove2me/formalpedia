-- Prove2me | Theorems.hex_27.hex_1c.Thm_SutterCapApprox_lemma_4_10
-- name    : SutterCapApprox.lemma_4_10
-- status  : Open
-- author  : @Iris Ye
-- created : 2026-12-08T09:38:54.522891+00:00
-- url     : https://prove2.me/theorems/271cc29f-75dc-59af-8aed-93631b5b07b1
-- title:
--   Lemma 4.10: uniform-sampling gradient estimate, $\mathbb P[\|\nabla G_\nu-\nabla\tilde G_\nu\|_{op}\ge\delta]\le M\exp(-\delta^2nK_{N,M})$
-- statement:
--   Let $N\ge2$, $M\ge1$, $\Phi$ a channel with Assumption 4.2, $\lambda\in\Lambda$, $\nu>0$, $n\ge1$ and $X_1,\dots,X_n$ i.i.d. uniform on $R$. For every $0\le\delta\le2^{-\sqrt NL_{N,M}/\nu-1}$,
--   $$\mathbb P\big[\|\nabla G_\nu(\lambda)-\nabla\tilde G_\nu(\lambda)\|_{op}\ge\delta\big]\le M\exp(-\delta^2nK_{N,M})=:\eta\qquad\text{for }K_{N,M}:=\frac1{576}2^{-4\sqrt NL_{N,M}/\nu},$$
--   with $\nabla G_\nu$ the gradient (37) and $\nabla\tilde G_\nu$ the estimator (47).
--
--   Differences from the source:
--   - reading: i.i.d. random variables X_i uniformly distributed on R (stated with (47), p. 21) → X_i measurable, mutually independent, each with law uniform on R, on a probability space (Ω, P); reason: the probability space is left implicit in the paper
--   - reading: λ, ν, n implicit → every λ ∈ Λ, ν > 0, n ≥ 1, under Assumption 4.2; reason: Section 4's setting of Lemma 4.6 and (47)
--   - encoding: transposes ρ_x^⊤ (entrywise derivatives in (37) and Appendix G) → no transposes (gradients for Re tr A†B); reason: operator norms and the Loewner order are invariant under transposing both sides
--   - encoding: P[event] ≤ M exp(…) → P {ω | …} ≤ ENNReal.ofReal (M exp(…)); reason: probability of the event (outer measure if not measurable, which only strengthens the bound)
--   - encoding: a family {Φ}_{N,M} of channels B(H_A) → B(H_B), N = dim H_A, M = dim H_B → one linear CPTP map Φ : M_N(ℂ) → M_M(ℂ) (WildeQIT.EntBreaking.IsQuantumChannel) for every N ≥ 2, M ≥ 1; reason: the claim is made for each member of the family; N ≥ 2 is needed for the encoder of Remark 4.1
--   - encoding: γ_M = min_{ρ ∈ D(H_A)} min spec Φ(ρ) → real infimum over density matrices; reason: the set of density matrices is compact and the map continuous, so the infimum is the minimum
--   - encoding: R ⊂ ℝ^{2N−2} with coordinates (θ₁, …, θ_{N−1}, φ₁, …, φ_{N−1}) → ℝ^{N−1} × ℝ^{N−1} (θ, φ), 0-based indices, product Lebesgue measure; reason: same space, measure and ℓ¹ norm
-- source:
--   D. Sutter, T. Sutter, P. Mohajerin Esfahani and R. Renner, Efficient Approximation of Quantum Channel Capacities, arXiv:1407.8202v1, Lemma 4.10, p. 21

import Definitions.hex_2d.hex_da.Def_SuperaddPerm_QuantumBasics
import Definitions.hex_f7.hex_1f.Def_ShadowTomography_QuantumLB_vnEntropy
import Definitions.hex_f5.hex_95.Def_WildeQIT_EntBreaking_IsQuantumChannel
import Definitions.hex_99.hex_7b.Def_SutterCapApprox_Basic
import Definitions.hex_73.hex_02.Def_SutterCapApprox_Continuous
import Definitions.hex_95.hex_ae.Def_SutterCapApprox_HolevoEncoder
open Matrix MeasureTheory ProbabilityTheory
open ShadowTomography.QuantumLB (vnEntropy)

set_option autoImplicit false

namespace SutterCapApprox

/-- Lemma 4.10, arXiv:1407.8202v1, p. 21. For every `0 ≤ δ ≤ 2^{−√N L_{N,M}/ν − 1}`,
`P[‖∇G_ν(λ) − ∇̃G_ν(λ)‖_op ≥ δ] ≤ M exp(−δ² n K_{N,M}) =: η` for
`K_{N,M} := (1/576) 2^{−4√N L_{N,M}/ν}`, where `∇G_ν` is (37), `∇̃G_ν` the estimator (47) and
`X₁, …, X_n` are i.i.d. uniform on `R` (Assumption 4.2, `λ ∈ Λ`). -/
theorem lemma_4_10 {N M : ℕ} (hN : 2 ≤ N) (hM : 1 ≤ M)
    (Φ : Matrix (Fin N) (Fin N) ℂ →ₗ[ℂ] Matrix (Fin M) (Fin M) ℂ)
    (hΦ : WildeQIT.EntBreaking.IsQuantumChannel Φ) (hγ : 0 < gammaM Φ)
    (lam : Matrix (Fin M) (Fin M) ℂ) (hlam : lam ∈ LamBall M (lamRadius M (gammaM Φ)))
    (ν : ℝ) (hν : 0 < ν)
    {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (n : ℕ) (hn : 1 ≤ n) (X : Fin n → Ω → EncParam N) (hXm : ∀ i, Measurable (X i))
    (hind : iIndepFun X P) (hunif : ∀ i, pdf.IsUniform (X i) (encR N) P)
    (δ : ℝ) (hδ0 : 0 ≤ δ)
    (hδ1 : δ ≤ (2 : ℝ) ^ (-(Real.sqrt N * lipNM N M (gammaM Φ)) / ν - 1)) :
    P {ω | δ ≤ SuperaddPerm.opNorm (gradG4 Φ ν lam - estUnif Φ ν lam (fun i => X i ω))}
      ≤ ENNReal.ofReal ((M : ℝ) *
          Real.exp (-(δ ^ 2 * n * KNM N (lipNM N M (gammaM Φ)) ν))) := by sorry

end SutterCapApprox
