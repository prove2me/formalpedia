-- Prove2me | Theorems.hex_3f.hex_a9.Thm_QDriftConc_proposition_3_6
-- name    : QDriftConc.proposition_3_6
-- status  : Open
-- author  : @Iris Ye
-- created : 2026-12-08T09:02:02.286182+00:00
-- url     : https://prove2.me/theorems/3fa99474-772c-5c3a-9f38-83a5458a42eb
-- title:
--   Proposition 3.6 (corrected: mean-independent steps; independent steps for the fixed-input bound) — concentration of a random walk on the unitary group, with and without fixed input
-- statement:
--   Let $V_1,\dots,V_N$ be random unitaries on $\mathbb C^d$ with $\mathbb E[V_k\mid V_{k-1},\dots,V_1]=\mathbb EV_k$ almost surely, and $v,R\ge0$ with
--   $$\sum_{k=1}^N\mathbb E_{k-1}\big\|(V_k-\mathbb EV_k)(V_k-\mathbb EV_k)^\dagger\big\|\le v,\qquad\|V_k-\mathbb EV_k\|\le R\quad\text{almost surely},$$
--   where $\mathbb E_{k-1}=\mathbb E[\,\cdot\mid V_{k-1},\dots,V_1]$. Let $V=V_N\cdots V_1$ and $\mathcal V(\rho)=V\rho V^\dagger$. Then
--   1. $\Pr\big(\|V-\mathbb E[V]\|\ge\epsilon\big)\le2d\exp\big(\frac{-\epsilon^2/2}{v+R\epsilon/3}\big)$ for every $\epsilon>0$;
--   2. if the $V_k$ are moreover **mutually independent**, then for every state $\rho$ and $\epsilon>0$: $\Pr\big(\tfrac12\|\mathbb E[\mathcal V(\rho)]-\mathcal V(\rho)\|_1>\epsilon\big)\le2\exp\big(\frac{-\epsilon^2/2}{v+R\epsilon/3}\big)$.
--
--   Differences from the source:
--   - correction: V_1, …, V_N adapted (causal) → clause 1: adapted with E[V_k | V_{k−1}, …, V_1] = EV_k a.s. (mean-independence); clause 2: V_1, …, V_N mutually independent; reason: counterexample to the printed form (under either reading of EV_k in (C11), unconditional or E_{k−1}): d = 2, V_1 = exp(±iθX) with probability ½ each and V_k = V_1 for k = 2, …, N (every step copies the first sign), Nθ = π/4; then ‖V_k − EV_k‖ = sin θ = R and (C11) holds with v = N sin²θ, but V = exp(±iπX/4) gives ‖V − EV‖ = 0.707 and ½‖E[VρV†] − VρV†‖₁ = ½ (ρ = |0⟩⟨0|) surely, while at N = 20 the two bounds are 0.008 and 0.07 (checked numerically). Clause 1 is the paper's martingale B_k = (EV_N⋯EV_{k+1})V_k⋯V_1 (p. 19), which needs exactly E[V_k | past] = EV_k, followed by Corollary 3.4 (both conditional variances are ≤ Σ_k E_{k−1}‖V_k − EV_k‖²); clause 2 has no written proof (p. 23 points to the vector Freedman inequality) and is kept in the setting of every application in the paper (independent steps)
--   - reading: (C11) bounds the variance sum by σ² while the conclusion uses v → one constant v; reason: σ² = v is the only consistent reading
--   - encoding: max over states ρ of the probability → for every density matrix ρ; reason: equivalent
--   - encoding: the bound at v + Rϵ/3 = 0 (v = R = 0) → Lean's x/0 = 0 makes the right side 2d (resp. 2); reason: the printed expression is undefined there; then each V_k is a.s. constant
--   - encoding: random unitary V with average channel E𝒱(X) = E[VXV†] and mean EV → a measurable V : Ω → ℂ^{d×d}, unitary at every ω, on a probability space; EV entrywise integral; E_{k−1} the entrywise conditional expectation given σ(V_1, …, V_{k−1}); reason: a random variable with any law
-- source:
--   Chen, Huang, Kueng, Tropp, Concentration for random product formulas, arXiv:2008.11751v4, Proposition 3.6 (p. 23)

import Mathlib
import Definitions.hex_d4.hex_8a.Def_QDriftCompiler_Channels
import Definitions.hex_6e.hex_12.Def_QDriftConc_Basic

open scoped Matrix ComplexOrder ENNReal
open MeasureTheory QDriftCompiler

namespace QDriftConc

/-- **Proposition 3.6** (p. 23; corrected: each step is mean-independent of the past, and
independent for the fixed-input bound). Let `V_1, …, V_N` be random unitaries on `ℂ^d` with
`E[V_k | V_{k−1}, …, V_1] = EV_k` almost surely, `Σ_k E_{k−1}‖(V_k − EV_k)(V_k − EV_k)†‖ ≤ v`
and `‖V_k − EV_k‖ ≤ R` almost surely (`v, R ≥ 0`, `E_{k−1} = E[· | V_{k−1}, …, V_1]`). Then,
with `V = V_N ⋯ V_1`,
(i) `Pr(‖V − E[V]‖ ≥ ϵ) ≤ 2d exp(−(ϵ²/2)/(v + Rϵ/3))` for `ϵ > 0`, and
(ii) if the `V_k` are moreover mutually independent, for every state `ρ` and `ϵ > 0`,
`Pr(½‖E[VρV†] − VρV†‖₁ > ϵ) ≤ 2 exp(−(ϵ²/2)/(v + Rϵ/3))`. -/
theorem proposition_3_6 {d N : ℕ} {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    [IsProbabilityMeasure μ] (V : Fin N → Ω → Op d) (hVm : ∀ k, Measurable (V k))
    (hV : ∀ k ω, IsUnitary (V k ω))
    (hmean : ∀ k, condExpPast μ V k =ᵐ[μ] fun _ => expectMat μ (V k))
    (v R : ℝ) (hv0 : 0 ≤ v) (hR0 : 0 ≤ R)
    (hv : ∀ᵐ ω ∂μ, ∑ k, (μ[fun ω' => opNorm ((V k ω' - expectMat μ (V k)) *
        (V k ω' - expectMat μ (V k))ᴴ) | pastSigma V k]) ω ≤ v)
    (hR : ∀ k, ∀ᵐ ω ∂μ, opNorm (V k ω - expectMat μ (V k)) ≤ R) :
    (∀ ε : ℝ, 0 < ε →
      (μ {ω | ε ≤ opNorm ((prodRev fun k => V k ω) -
          expectMat μ (fun ω' => prodRev fun k => V k ω'))}).toReal ≤
        2 * d * Real.exp (-(ε ^ 2 / 2) / (v + R * ε / 3))) ∧
    (ProbabilityTheory.iIndepFun V μ →
      ∀ ρ : Op d, IsDensity ρ → ∀ ε : ℝ, 0 < ε →
      (μ {ω | ε < QAlgorithms.traceNorm
          (expectMat μ (fun ω' => (prodRev fun k => V k ω') * ρ * (prodRev fun k => V k ω')ᴴ) -
            (prodRev fun k => V k ω) * ρ * (prodRev fun k => V k ω)ᴴ) / 2}).toReal ≤
        2 * Real.exp (-(ε ^ 2 / 2) / (v + R * ε / 3))) := by sorry

end QDriftConc
