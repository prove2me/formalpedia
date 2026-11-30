-- Prove2me | Theorems.hex_2e.hex_50.Thm_RamanujanLiftTower136_Tower_signed_operator_bound
-- name    : RamanujanLiftTower136.Tower.signed_operator_bound
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-29T15:34:31.039224+00:00
-- url     : https://prove2.me/theorems/2e506a23-0445-5985-9d61-88a802ecdba3
-- title:
--   Prop 6.2: Ramanujan bound on the lift gives $|\langle h,B_{n,p}h\rangle|\le2\sqrt p\,\|h\|^2$
-- statement:
--   This is the final step of the proof of Proposition 6.2: the Ramanujan bound at level $n+1$ gives the bound $\|B_{n,p}\|\le2\sqrt p$ for the signed adjacency operator.
--
--   **Setting.** Let $V$ be a finite vertex set, $f_1,\dots,f_d:V\to V$ neighbor maps, and $\beta(t,j)\in\{0,1\}$ lift bits. The lifted adjacency on $V\times\{0,1\}$ is
--   $$(\hat AH)(t,b)=\sum_jH\big(f_j(t),\,b\oplus\beta(t,j)\big),$$
--   and the signed operator is
--   $$(Bh)(t)=\sum_j(-1)^{\beta(t,j)}h(f_j(t)).$$
--
--   **Statement.**
--
--   1. Every fiber-antisymmetric function $H(t,b)=(-1)^bh(t)$ is orthogonal to the constants, that is, $\sum_{(t,b)}H(t,b)=0$.
--
--   2. Suppose the lifted operator satisfies the Rayleigh bound $|\langle H,\hat AH\rangle|\le\sigma\|H\|^2$ on mean-zero real functions $H$. Then for every real $h$ on $V$,
--   $$|\langle h,Bh\rangle|\le\sigma\|h\|^2 .$$
--
--   With $\sigma=2\sqrt p$, this is how Proposition 5.1 at level $n+1$ yields $\|B_{n,p}\|\le2\sqrt p$ in (6.5). Note that $B_{n,p}$ is symmetric, so its operator norm is the maximum of $|\langle h,Bh\rangle|/\|h\|^2$.
--
--   **Formalization Note** Inner products are the counting inner products on real-valued functions.
-- source:
--   Strongly explicit Ramanujan 2-lift towers via Hilbert modular forms (mission paper), Section 6, proof of Proposition 6.2: 'Every fiber-antisymmetric function is orthogonal to the global constant function, so Proposition 5.1 at level n + 1 gives the bound on B_{n,p}' (equation (6.5))

import Mathlib

theorem RamanujanLiftTower136.Tower.signed_operator_bound :
    ∀ {V : Type} [Fintype V] {d : ℕ} (f : Fin d → V → V) (β : V → Fin d → Bool) (σ : ℝ),
      (∀ H : V × Bool → ℝ, ∑ x, H x = 0 →
        |∑ x, H x * ∑ j, H (f j x.1, xor x.2 (β x.1 j))| ≤ σ * ∑ x, H x ^ 2) →
      (∀ h : V → ℝ, ∑ x : V × Bool, (if x.2 then (-1 : ℝ) else 1) * h x.1 = 0) ∧
      (∀ h : V → ℝ,
        |∑ t, h t * ∑ j, (if β t j then (-1 : ℝ) else 1) * h (f j t)| ≤ σ * ∑ t, h t ^ 2) := by sorry
