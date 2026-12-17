-- Prove2me | Theorems.hex_3c.hex_fc.Thm_FillingPositions_corollary_3
-- name    : FillingPositions.corollary_3
-- status  : Open
-- author  : @Shuze Chen
-- created : 2026-12-16T20:27:50.122487+00:00
-- url     : https://prove2.me/theorems/3cfc993e-c4d0-5857-82ec-ff36f2fe396d
-- title:
--   Corollary 3 — KKT characterization without capacity constraints (g ≡ ∞)
-- statement:
--   Suppose $1/F$ is convex, $V$ is concave on $\mathbb R^N_+$ and differentiable at every point of $\mathbb R^N_+$, $D>0$, and there are no capacity constraints ($g(x_k)=\infty$ for all $k$). Let $a$ be a common lottery whose accepted masses $s=s(a)$ form a feasible allocation vector ($s\ge0$, $\sum_k s_k/F(x_k)\le D$). Then $a$ is an optimal mechanism if and only if there is $\lambda\ge0$ with $\lambda\big(\sum_k s_k/F(x_k)-D\big)=0$ and, for all $k$: (i) if $s_k>0$ then $V_k(s)=\lambda/F(x_k)$; (ii) if $s_k=0$ then $V_k(s)\le\lambda/F(x_k)$.
--
--   Differences from the source:
--   - reading: λ(Σ_k s_k/F(x_k) − D) = 0 with λ unbound and 'for all k' printed twice → there exists λ ≥ 0 such that λ(Σ_k s_k/F(x_k) − D) = 0 and for all k (i), (ii); reason: as in Proposition 8, of which this is the corollary
--   - encoding: g(x_k) = ∞ for all k → feasibility and optimality without the Position-Feasibility constraint (IsFeasibleUncapped, IsOptimalUncapped, budgetSetUncapped); reason: an infinite capacity is no constraint; same instances
--   - reading: V concave and differentiable, V_k(s) → ConcaveOn ℝ^N_+ and DifferentiableAt every point of ℝ^N_+; V_k(s) = fderiv ℝ V s (Pi.single k 1); reason: differentiability on the closed orthant is not defined in print
--   - encoding: types and positions on the grid {0, 1/(N−1), …, 1}, lotteries in Δ(X ∪ {∅}) → indices Fin N with 2 ≤ N, a i k = a(x_k; θ_i), sub-probability vectors (nonnegative, total ≤ 1); reason: Lean convention; every instance of the model is covered
-- source:
--   Honarvar, Krysta and Tang, Filling Positions Without Transfers, arXiv:2602.10428v1, Corollary 3, p. 48

import Mathlib
import Definitions.hex_da.hex_4f.Def_FillingPositions_Model
import Definitions.hex_80.hex_23.Def_FillingPositions_Analysis
import Definitions.hex_11.hex_12.Def_FillingPositions_GridConvexity

namespace FillingPositions

/-- **Corollary 3** (Honarvar, Krysta and Tang, Filling Positions Without Transfers, arXiv:2602.10428v1, Corollary 3, p. 48). Suppose `1/F` is convex, `V` is concave and
differentiable, and `g(x_k) = ∞` for all `k`. A common lottery `a` with feasible allocation
vector `s(a)` is an optimal mechanism if and only if there is `λ ≥ 0` with
`λ(Σ_k s_k/F(x_k) − D) = 0` and, for all `k`, (i) if `s_k > 0` then `V_k(s) = λ/F(x_k)`;
(ii) if `s_k = 0` then `V_k(s) ≤ λ/F(x_k)`.

**Formalization Note.**
* The printed statement leaves `λ` unbound and repeats "for all `k`"; it is read as "there
  exists `λ ≥ 0` such that … and for all `k` …", as in Proposition 8.
* `g(x_k) = ∞` for every `k` means there is no Position-Feasibility constraint: feasibility and
  optimality are `IsFeasibleUncapped` / `IsOptimalUncapped`, and a feasible allocation vector is
  a point of `budgetSetUncapped` (`s ≥ 0`, `Σ_k s_k/F(x_k) ≤ D`).
* "`V` concave and differentiable" on `ℝ^N_+`: `ConcaveOn ℝ ℝ^N_+ V` and `DifferentiableAt` at
  every point of `ℝ^N_+`; `V_k(s) = fderiv ℝ V s (Pi.single k 1)`. -/
theorem corollary_3 {N : ℕ} (hN : 2 ≤ N) (f : Fin N → ℝ) (hf : IsFullSupportPMF f)
    (hconv : ConvexOnGrid (gridPt N) (fun i => 1 / cdf f i))
    (V : (Fin N → ℝ) → ℝ) (hVc : ConcaveOn ℝ (nonnegOrthant N) V)
    (hVd : ∀ s ∈ nonnegOrthant N, DifferentiableAt ℝ V s) (D : ℝ) (hD : 0 < D)
    (a : Mechanism N) (ha : IsCommonLottery a) (s : Fin N → ℝ) (hsa : acceptedMass f D a = s)
    (hs : s ∈ budgetSetUncapped f D) :
    IsOptimalUncapped V f D a ↔
      ∃ lam : ℝ, 0 ≤ lam ∧ lam * (∑ k, s k / cdf f k - D) = 0 ∧
        ∀ k : Fin N,
          (0 < s k → partialDeriv V s k = lam / cdf f k) ∧
          (s k = 0 → partialDeriv V s k ≤ lam / cdf f k) := by sorry

end FillingPositions
