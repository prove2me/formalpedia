-- Prove2me | Theorems.hex_41.hex_b2.Thm_FillingPositions_decomposition_identity
-- name    : FillingPositions.decomposition_identity
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-16T20:27:29.464185+00:00
-- url     : https://prove2.me/theorems/41b2db24-d7e9-5a58-921c-bea5fcc101b7
-- title:
--   Decomposition identity (3)=(4) (corrected: λ_{N−1,j} := 0) — the allocation decomposition as a weighted sum of IC expressions
-- statement:
--   Let $f$ be a full-support pmf on $\Theta$ with CDF $F$. For every allocation array $a$,
--   $$\sum_{k=0}^{N-1}a(x_k;\theta_0)-\sum_{k=0}^{N-1}\sum_{j=0}^{k}a(x_k;\theta_j)\frac{f(\theta_j)}{F(\theta_k)}=\sum_{i=0}^{N-2}\lambda_{i,i+1}(\mathrm{IC}_{i,i+1})+\sum_{i=1}^{N-2}\sum_{j=0}^{i-1}\lambda_{i,j}(\mathrm{IC}_{i,j}),$$
--   where $(\mathrm{IC}_{i,j})=\sum_{k\ge i}(k-i)(a(x_k;\theta_i)-a(x_k;\theta_j))$, $\lambda_{i,i+1}=f(\theta_{i+1})/F(\theta_{i+1})$ and $\lambda_{i,j}=f(\theta_j)\big(\tfrac1{F(\theta_{i-1})}-\tfrac2{F(\theta_i)}+\tfrac1{F(\theta_{i+1})}\big)$ for $j<i$.
--
--   Differences from the source:
--   - generalization: the identity for the feasible allocation a of the proof of Theorem 1 → the identity for every real array a (no IC, feasibility, nonnegativity or ex-post IR hypothesis); reason: it is an exact algebraic identity whose coefficients agree term by term (checked in exact arithmetic for N ≤ 6); it specializes to every feasible a
--   - correction: λ_{i,j} := f(θ_j)(1/F(θ_{i−1}) − 2/F(θ_i) + 1/F(θ_{i+1})) for i ∈ {1, …, N−1}, j < i, which needs the nonexistent F(θ_N) at i = N−1 → λ_{N−1,j} := 0 (downward multipliers only for 1 ≤ i ≤ N−2); reason: boundary convention: (IC_{N−1,j}) = Σ_{k ≥ N−1} (k − (N−1))(…) is identically 0 (p. 29, fn 25), so the term vanishes for any multiplier; no case is excluded
--   - encoding: Σ_{i=0}^{N} Σ_{j=0}^{N} λ_{i,j}(IC_{i,j}) with λ_{i,j} := 0 otherwise → a double sum over i, j ∈ Fin N of icMultiplier f i j * scaledIC a i j; reason: Lean convention; indices outside {0, …, N−1} do not exist and carry multiplier 0
-- source:
--   Honarvar, Krysta and Tang, Filling Positions Without Transfers, arXiv:2602.10428v1, Appendix A.2, p. 29, equations (3) and (4)

import Mathlib
import Definitions.hex_da.hex_4f.Def_FillingPositions_Model
import Definitions.hex_80.hex_23.Def_FillingPositions_Analysis

namespace FillingPositions

/-- **Decomposition identity (3)=(4)** (Honarvar, Krysta and Tang, Filling Positions Without Transfers, arXiv:2602.10428v1, Appendix A.2, p. 29). For every allocation `a`,
the left-hand side of (3),
`Σ_k a(x_k; θ_0) − Σ_k Σ_{j ≤ k} a(x_k; θ_j) f(θ_j) / F(θ_k)`,
equals `Σ_i Σ_j λ_{i,j} · (IC_{i,j})`
`= Σ_{i=0}^{N−2} λ_{i,i+1} (IC_{i,i+1}) + Σ_{i=1}^{N−2} Σ_{j<i} λ_{i,j} (IC_{i,j})`,
where `(IC_{i,j}) = Σ_{k ≥ i} (k − i)(a(x_k; θ_i) − a(x_k; θ_j))` and the `λ_{i,j}` are the
multipliers of p. 29.

**Formalization Note.** The identity is exact and algebraic: it is stated for every real array
`a` (no IC, feasibility, nonnegativity or Ex-Post IR hypothesis is needed; the paper applies it
to a feasible `a`). The printed downward multiplier `λ_{N−1,j}` needs `F(θ_N)`, which does not
exist; `(IC_{N−1,j})` is identically `0`, so `icMultiplier` sets `λ_{N−1,j} := 0` (boundary
repair). `F > 0` follows from the full support of `f`. -/
theorem decomposition_identity {N : ℕ} (hN : 2 ≤ N) (f : Fin N → ℝ) (hf : IsFullSupportPMF f)
    (a : Mechanism N) :
    ∑ k, a ⟨0, by omega⟩ k - ∑ k : Fin N, ∑ j ∈ Finset.Iic k, a j k * f j / cdf f k =
      ∑ i : Fin N, ∑ j : Fin N, icMultiplier f i j * scaledIC a i j := by sorry

end FillingPositions
