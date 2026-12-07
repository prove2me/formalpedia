-- Prove2me | Theorems.hex_1e.hex_07.Thm_FoxmanQFT_theorem_4_16
-- name    : FoxmanQFT.theorem_4_16
-- status  : Open
-- author  : @Iris Ye
-- created : 2026-12-07T09:20:07.013769+00:00
-- url     : https://prove2.me/theorems/1e074cac-5214-59be-91c3-5dfc891ccfb3
-- title:
--   Theorem 4.16 — counting diagrams by propagating number
-- statement:
--   Let $A\in\{P_n(d),P_{n-1/2}(d),B_n(d),B_{r,s}(d)\}$ with $d$ in the semisimple range of Theorems 4.12–4.15, and label its irreps by Young diagrams as in those theorems ($|\rho|$ the number of boxes, $|(\lambda,\mu)|=|\lambda|+|\mu|$). For $0\le k\le n$,
--   $$\big|\{D\in\mathcal D(A):\mathrm{pn}(D)=k\}\big|=\sum_{\rho\in\widehat A:\,|\rho|=k}d_\rho^2,\qquad\text{(4.11)}$$
--   $d_\rho$ the dimension of $\rho$; for $P_{n-1/2}(d)$ the propagating number omits the block of $n,n'$. Together with Theorem 4.17 this says that the diagrams of propagating number $k$ and the irreps with $k$ boxes span spaces of the same dimension.
--
--   Differences from the source:
--   - reading: irreps labelled by the Young diagrams of Theorems 4.12–4.15 → irreps of a subalgebra adapted basis (GTSystem) whose labels satisfy the branching rules of Theorem 5.2 and the pins `PartitionPin`/`BrauerPin`/`WalledPin`; reason: branching determines every label except at the first levels with two one-dimensional irreps restricting to the same irrep; the pins fix those by the generator values of the paper (Example 3.2, (D.47), Δ = ±1 in (D.2))
--   - encoding: P_{n−1/2}(d) with the propagating number omitting the block of n, n′ (p. 23) → level 2n − 1 of the chain (5.23) inside n columns (= halfSet n) and pnHalf D = pn D − 1; reason: the block of n, n′ is always propagating
--   - encoding: B_{r,s}(d), n = r + s → r ≤ s; reason: the paper's own WLOG for the chain (5.24), p. 35
--   - encoding: d in the semisimple range → 2n < d + 2 (P_n, P_{n−1/2}, n ≥ 1), n < d (B_n), r + s < d + 2 (B_{r,s}); reason: d ∉ {0,…,2n−2}, {0,…,n}, {0,…,n−2} for natural d
-- source:
--   Foxman, Nehoran, Ding, Efficient Quantum Fourier Transforms For Semisimple Algebras, arXiv:2605.05337v2, Theorem 4.16, p. 26

import Definitions.hex_7d.hex_46.Def_FoxmanQFT_PaperBasis

namespace FoxmanQFT

open SemisimpleQFT

/-- Theorem 4.16 (arXiv:2605.05337v2, p. 26, Eq. (4.11)): for every
`A ∈ {P_n(d), P_{n-1/2}(d), B_n(d), B_{r,s}(d)}` (with `d` in the semisimple range of
Theorems 4.12–4.15) and `0 ≤ k ≤ n`, the number of diagrams of `A` with propagating number `k`
equals `Σ_{ρ ∈ Â, |ρ| = k} d_ρ²`, where the irreps carry the Young-diagram labels of
Theorems 4.12–4.15 and `d_ρ` is the dimension of `ρ`. For `P_{n-1/2}(d)` the propagating number
omits the block of `n, n'`; for `B_{r,s}(d)`, `n = r + s`, `r ≤ s` and `|(λ, μ)| = |λ| + |μ|`. The
labelled irreps are those of a subalgebra adapted system of Fourier bases along the chain of
Section 5.3 with the labelling conditions `PartitionPin`, `BrauerPin`, `WalledPin`. -/
theorem theorem_4_16 :
    (∀ (n d k : ℕ), 2 * n < d + 2 → k ≤ n →
      ∀ G : ChainGT (2 * n) (partitionLevel n) d (partitionBratteli n), PartitionPin G →
        Nat.card {D : partitionLevel n (2 * n) // pn D.1 = k} =
          ∑ v : (partitionBratteli n).Vtx (2 * n),
            if v.1.size = k then G.top.dim v ^ 2 else 0) ∧
    (∀ (n d k : ℕ), 0 < n → 2 * n < d + 2 → k ≤ n →
      ∀ G : ChainGT (2 * n - 1) (partitionLevel n) d (partitionBratteli n), PartitionPin G →
        Nat.card {D : partitionLevel n (2 * n - 1) // pnHalf D.1 = k} =
          ∑ v : (partitionBratteli n).Vtx (2 * n - 1),
            if v.1.size = k then G.top.dim v ^ 2 else 0) ∧
    (∀ (n d k : ℕ), n < d → k ≤ n →
      ∀ G : ChainGT n (brauerLevel n) d (brauerBratteli n), BrauerPin G →
        Nat.card {D : brauerLevel n n // pn D.1 = k} =
          ∑ v : (brauerBratteli n).Vtx n, if v.1.size = k then G.top.dim v ^ 2 else 0) ∧
    (∀ (r s d k : ℕ), r ≤ s → r + s < d + 2 → k ≤ r + s →
      ∀ G : ChainGT (r + s) (walledLevel r (r + s)) d (walledBratteli r (r + s)), WalledPin G →
        Nat.card {D : walledLevel r (r + s) (r + s) // pn D.1 = k} =
          ∑ v : (walledBratteli r (r + s)).Vtx (r + s),
            if pairSize v.1 = k then G.top.dim v ^ 2 else 0) := by sorry

end FoxmanQFT
