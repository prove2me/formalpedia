-- Prove2me | Theorems.hex_3b.hex_31.Thm_BipartiteQS_Classical_corollary_2_22
-- name    : BipartiteQS.Classical.corollary_2_22
-- status  : Proved
-- author  : @Iris Ye
-- created : 2026-12-08T13:02:34.015369+00:00
-- url     : https://prove2.me/theorems/3b31096d-7e29-5a81-8a0f-64c6b830841c
-- title:
--   Corollary 2.22 — (|G|/|G_µ|)(|G|/|G_ν|) = Σ_λ h^λ_{µν} |G|/|G_λ| for G = S_k and Young subgroups G_λ
-- statement:
--   For all $d,k$ and partitions $\mu,\nu\vdash(k,d)$ (nonincreasing, at most $d$ rows, sum $k$),
--   $$\frac{|G|}{|G_\mu|}\cdot\frac{|G|}{|G_\nu|}=\sum_\lambda h^\lambda_{\mu\nu}\,\frac{|G|}{|G_\lambda|},$$
--   where $G=S_k$, $G_\lambda=S_{\lambda_1}\times S_{\lambda_2}\times\cdots$, and $\lambda$ runs over the partitions of $k$ with at most $d^2$ rows.
--
--   Differences from the source:
--   - reading: G_λ ≡ S_{λ1} × ⋯ × S_{λd} → the product of S_{λ_l} over all (up to d²) rows of λ; reason: λ is a diagram over the pair alphabet of size d² (p. 58), so it can have more than d rows; the printed index d is the generic last row, and zero rows contribute the trivial group S_0
--   - encoding: G_λ, a Young subgroup of S_k → the product group Π_l S_{λ_l} (Π_l Perm(Fin λ_l)); reason: only the orders |G|/|G_λ| enter, and the Young subgroup is isomorphic to the product
--   - encoding: Σ over all λ with |λ| = k → Σ over partitions of k with at most d² rows; reason: h^λ_{µν} = 0 whenever λ has more than d² nonzero rows (the frequency of a string over A × A has d² entries)
--   - encoding: partitions → nonincreasing zero-padded vectors in ℕ, the identity read in ℚ; reason: Lean convention, same instances
-- source:
--   Christandl, The Structure of Bipartite Quantum States (2006), arXiv:quant-ph/0604183v1, Corollary 2.22, p. 59

import Definitions.hex_3b.hex_cc.Def_BipartiteQS_Classical_HCoeff

set_option autoImplicit false

namespace BipartiteQS.Classical

/-- Corollary 2.22, arXiv:quant-ph/0604183v1, p. 59: for partitions `μ, ν ⊢ (k, d)`,
`(|G|/|G_μ|) · (|G|/|G_ν|) = Σ_λ h^λ_{μν} |G|/|G_λ|`, where `G = S_k`,
`G_λ = S_{λ₁} × S_{λ₂} × ⋯`, and `λ` runs over the partitions of `k` (those with more than `d²`
rows have `h^λ_{μν} = 0`). -/
theorem corollary_2_22 {d k : ℕ} (μ ν : Fin d → ℕ) (hμ : Antitone μ) (hν : Antitone ν)
    (hμk : ∑ i, μ i = k) (hνk : ∑ j, ν j = k) :
    cosetCount k μ * cosetCount k ν =
      ∑ lam ∈ partitionsOf k (d * d), (hCoeff lam μ ν : ℚ) * cosetCount k lam := by sorry

end BipartiteQS.Classical
