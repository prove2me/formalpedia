-- Prove2me | Theorems.hex_26.hex_4e.Thm_ChoresWMMS_rounding_wmms_preserved
-- name    : ChoresWMMS.rounding_wmms_preserved
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-18T10:40:24.213992+00:00
-- url     : https://prove2.me/theorems/264ecaf5-74b2-54d9-8ccc-8ab31769b633
-- title:
--   Theorem 1, step $I_3\to I_4$: total cost and WMMS are preserved
-- statement:
--   This is the preservation statement of step $I_3\to I_4$ in the proof of Theorem 1 (Appendix A.1, p. 28).
--
--   Let $I_3=(N,M,w,v)$ be an instance with positive weights and non-negative costs. For each agent $a_i$ fix a WMMS-defining partition $B^i=(B^i_1,\dots,B^i_n)$. Form $I_4$ as follows.
--
--   1. Round each cost down to a power-of-$\tfrac12$ multiple of $w_1$, giving $v'_i(e)\le v_i(e)$.
--   2. For each pair $(i,j)$, add compensating items $e^{i,j}_1,\dots,e^{i,j}_l$ of costs $w_1/2^{q_t}$ to agent $a_i$ and $0$ to every other agent, where
--   $$\sum_{t=1}^l \frac{w_1}{2^{q_t}}=v_i(B^i_j)-v'_i(B^i_j).$$
--
--   Suppose agent $a_i$ satisfies property (2) in $I_3$:
--
--   $$\mathrm{WMMS}_i(I_3)=w_i\,\frac{v_i(M)}{\sum_{l}w_l}.$$
--
--   Then
--
--   $$
--   v'_i(M\cup M^4)=v_i(M)\qquad\text{and}\qquad \mathrm{WMMS}_i(I_4)=\mathrm{WMMS}_i(I_3).
--   $$
--
--   These are the two facts "the total value of agent $a_i$ in $I_4$ is the same as in $I_3$" and "the WMMS values are also preserved" stated in the paper. Together they show that $I_4$ still satisfies properties (2)–(3). The compensated partition alone gives only $\mathrm{WMMS}_i(I_4)\le\mathrm{WMMS}_i(I_3)$; property (2) of $I_3$ supplies the reverse inequality.
--
--   **Formalization Note.** $I_4$ is `roundValues I qs` and `IsRoundingCompensation I B qs` records the compensation identity. Here $w_1$ is the largest weight `wmax I`, as in the instance definition.
-- source:
--   arXiv:2510.06581v2 (Constant Weighted Maximin Share Approximations for Chores), Appendix A.1, p. 28, step I3 -> I4: 'the total value of agent a_i in I4 is the same as in I3, i.e., v'_i(M u M4) = v_i(M). Moreover, the WMMS values are also preserved, i.e., WMMS_i(I4) = WMMS_i(I3)'

import Definitions.hex_e1.hex_81.Def_ChoresWMMS_Canonical

namespace ChoresWMMS

open Finset

theorem rounding_wmms_preserved {N M : Type} [Fintype N] [DecidableEq N] [Nonempty N] [Fintype M]
    [DecidableEq M] (I : Instance N M) (hI : I.Valid) (B : N → M → N)
    (hB : ∀ i, IsWMMSDefining I i (B i)) (qs : N → N → List ℕ)
    (hqs : IsRoundingCompensation I B qs) (i : N)
    (h2 : WMMS I i = I.w i * I.cost i univ / ∑ l, I.w l) :
    (roundValues I qs).cost i univ = I.cost i univ ∧
    WMMS (roundValues I qs) i = WMMS I i := by sorry

end ChoresWMMS
