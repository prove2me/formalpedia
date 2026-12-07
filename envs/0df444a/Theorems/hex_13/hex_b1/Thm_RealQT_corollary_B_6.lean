-- Prove2me | Theorems.hex_13.hex_b1.Thm_RealQT_corollary_B_6
-- name    : RealQT.corollary_B_6
-- status  : Proved
-- author  : @Iris Ye
-- created : 2026-12-07T09:24:41.66674+00:00
-- url     : https://prove2.me/theorems/13b111dd-97da-5fb5-8181-170eb3d68db5
-- title:
--   Corollary B.6 — splitting $(\bar I^{(n)},\bar J^{(n)})$ (corrected: $1\le k\le n-1$)
-- statement:
--   For all $m,k\ge1$ (so $n=m+k$ and $1\le k\le n-1$),
--
--   $$
--   \bar I^{(m+k)}=\tfrac12\big(\bar I^{(m)}\otimes_K\bar I^{(k)}-\bar J^{(m)}\otimes_K\bar J^{(k)}\big),\qquad
--   \bar J^{(m+k)}=\tfrac12\big(\bar J^{(m)}\otimes_K\bar I^{(k)}+\bar I^{(m)}\otimes_K\bar J^{(k)}\big),
--   $$
--
--   the Kronecker product of an $m$-fold and a $k$-fold matrix being read as an $(m+k)$-fold matrix (first the $m$ factors, then the $k$).
--
--   This splits the global representation into representations of complementary groups of subsystems.
--
--   Differences from the source:
--   - correction: every $k\in\mathbb N_0$ with $k\le n$ → $1\le k\le n-1$ (written $n=m+k$, $m,k\ge1$); reason: $\bar I^{(0)},\bar J^{(0)}$ are undefined (Definition B.2 starts at $n=1$), so the cases $k=0$ and $k=n$ have no meaning
--   - encoding: $\bar I^{(n-k)}\otimes_K\bar I^{(k)}$ as a $2^n\times2^n$ matrix → Kronecker product reindexed by the explicit identification $\{0,1\}^m\times\{0,1\}^k\cong\{0,1\}^{m+k}$; reason: the source's identification of tensor factors
-- source:
--   Hoffreumon & Woods, Quantum theory based on real numbers cannot be experimentally falsified, arXiv:2603.19208v1, p. 45 (PDF p. 45), Corollary B.6, eqs. (69a)–(69b)

import Mathlib
import Definitions.hex_fb.hex_a3.Def_RealQT_Ibar

open scoped Kronecker Matrix ComplexOrder

namespace RealQT

/-- **Corollary B.6** (eqs. (69a)–(69b), p. 45), with `m = n − k` and `1 ≤ k ≤ n − 1`:
`Ī⁽ᵐ⁺ᵏ⁾ = ½(Ī⁽ᵐ⁾ ⊗ Ī⁽ᵏ⁾ − J̄⁽ᵐ⁾ ⊗ J̄⁽ᵏ⁾)` and `J̄⁽ᵐ⁺ᵏ⁾ = ½(J̄⁽ᵐ⁾ ⊗ Ī⁽ᵏ⁾ + Ī⁽ᵐ⁾ ⊗ J̄⁽ᵏ⁾)`, the
Kronecker products of the `m`-fold and `k`-fold matrices read as `(m+k)`-fold matrices. -/
theorem corollary_B_6 (m k : ℕ) (hm : 1 ≤ m) (hk : 1 ≤ k) :
    Ibar (m + k) = Matrix.reindex (phaseAppend m k) (phaseAppend m k)
      ((1 / 2 : ℝ) • (Ibar m ⊗ₖ Ibar k - Jbar m ⊗ₖ Jbar k)) ∧
    Jbar (m + k) = Matrix.reindex (phaseAppend m k) (phaseAppend m k)
      ((1 / 2 : ℝ) • (Jbar m ⊗ₖ Ibar k + Ibar m ⊗ₖ Jbar k)) := by sorry

end RealQT
