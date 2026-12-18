-- Prove2me | Theorems.hex_2c.hex_be.Thm_ChoresWMMS_claim_12
-- name    : ChoresWMMS.claim_12
-- status  : Proved
-- author  : @Iris Ye
-- created : 2026-12-17T21:52:48.945061+00:00
-- url     : https://prove2.me/theorems/2cbeb5d6-d4d6-507a-a372-057ac00fecd2
-- title:
--   Claim 12 — value rounding plus compensation costs at most a factor 2
-- statement:
--   Let $I_3$ be a valid instance, $B^i$ any WMMS-defining partitions, and $q$ compensation data: positive integers $q^{i,j}_t$ with $v_i(B^i_j)-v'_i(B^i_j)=\sum_t w_1/2^{q^{i,j}_t}$, where $v'_i(e)=w_1/2^{\lceil\log_{1/2}(v_i(e)/w_1)\rceil}$ (and $0$ for a zero cost) and $w_1$ is the largest weight. Let $I_4$ use the rounded costs $v'$ on the original items plus the compensating items. For every $\alpha\ge1$, allocation $A$ of $I_4$ and agent $i$: if $v'_i(A_i)\le\alpha\,\mathrm{WMMS}_i(I_4)$ then $v_i(A_i\setminus M^4)\le 2\alpha\,\mathrm{WMMS}_i(I_3)$.
--
--   Differences from the source:
--   - generalization: I_3 satisfies properties (1)-(3); w_1 the first weight → any valid instance for which compensation data exist; w_1 the largest weight; reason: properties (1)-(3) only guarantee that compensation data exist; the paper's I_3 is a special case
--   - encoding: 'there are l positive integers q_1..q_l' with the stated sum → the integers are a parameter qs with hypothesis IsRoundingCompensation; reason: every choice of the integers is covered
--   - reading: q = ⌈log_{1/2}(v_i(e)/w_1)⌉, undefined at v_i(e) = 0 → a zero cost is rounded to 0; reason: rounding down to the nearest power-of-1/2 multiple of w_1 cannot exceed 0; 0 is the only value that keeps 1/2 v_i(e) ≤ v'_i(e) ≤ v_i(e)
--   - encoding: agents a_1..a_n and items e_1..e_m; an allocation is an n-partition of M → a nonempty finite agent type N and a finite item type M; an allocation is a map A : M → N with bundles A_j = A⁻¹(j); reason: the same complete partitions with empty bundles allowed; the paper's N is nonempty
-- source:
--   arXiv:2510.06581v2, Claim 12 (proof of Theorem 1), p. 28

import Definitions.hex_e1.hex_81.Def_ChoresWMMS_Canonical

namespace ChoresWMMS

open Finset

/-- Claim 12 (arXiv:2510.06581v2, p. 28): in `I₄ = roundValues I₃ qs` (costs rounded down to
powers of `1/2` times `w_1`, compensating items `qs` for arbitrary WMMS-defining partitions `B`),
`v'_i(A_i) ≤ α WMMS_i(I₄)` implies `v_i(A_i \ M⁴) ≤ 2α WMMS_i(I₃)`. -/
theorem claim_12 {N M : Type} [Fintype N] [DecidableEq N] [Nonempty N] [Fintype M]
    [DecidableEq M] (I : Instance N M) (hI : I.Valid) (B : N → M → N)
    (hB : ∀ i, IsWMMSDefining I i (B i)) (qs : N → N → List ℕ)
    (hqs : IsRoundingCompensation I B qs) (α : ℝ) (hα : 1 ≤ α)
    (A : RoundedItems N M qs → N) (i : N)
    (h : (roundValues I qs).cost i (bundle A i) ≤ α * WMMS (roundValues I qs) i) :
    I.cost i (univ.filter fun e => A (Sum.inl e) = i) ≤ 2 * α * WMMS I i := by sorry

end ChoresWMMS
