-- Prove2me | Theorems.hex_1e.hex_aa.Thm_MixedPB_mes_step_payment_le_rate_mul_gain
-- name    : MixedPB.mes_step_payment_le_rate_mul_gain
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-18T12:02:13.052817+00:00
-- url     : https://prove2.me/theorems/1eaa378a-c9aa-5fec-9bb3-ab1f706ea69f
-- title:
--   MES step: payment at most price times satisfaction gain
-- statement:
--   **In each MES step, voters pay at most the price per unit of satisfaction.**
--
--   Fix an instance with voters $N=\{1,\dots,n\}$, projects $P$, approval sets $A_i$, and satisfaction weights $\mu$. The satisfaction of voter $i$ with a set $S$ is $u_i(S)=\sum_{q\in S\cap A_i}\mu(q)$.
--
--   Let $s=(W,b)$ be an MES state, and suppose MES selects project $p$ at its (minimal) price $\rho$. Let $s'=(W\cup\{p\},b')$ be the next state, in which every supporter $i\in N_p$ pays $\min(b(i),\rho\,\mu(p))$. Then for every voter $i$,
--
--   $$
--   b(i)-b'(i)\ \le\ \rho\,\bigl(u_i(W\cup\{p\})-u_i(W)\bigr).
--   $$
--
--   Summed over the steps of a run, this gives the accounting identity behind the proofs of Theorems 1, 2, 3 and 5: if every project selected so far had price at most $\rho^*$, then each voter's total MES spending is at most $\rho^*$ times the satisfaction she received.
--
--   **Formalization Note** Uses `MESSelects`, `mesNext`, and `voterSatisfaction` from `Definitions.Def_MixedPB_MES`.
-- source:
--   arXiv:2606.23320v2, Section 2 (MES) and Section 4, proof of Theorem 1 (spending by voters in N' per unit satisfaction)

import Definitions.hex_37.hex_f9.Def_MixedPB_MES

set_option autoImplicit false

namespace MixedPB

/-- In one MES step selecting `p` at price `ρ`, every voter pays at most `ρ` per unit of
satisfaction gained: the drop in her remaining budget is at most `ρ` times the increase of her
satisfaction. -/
theorem mes_step_payment_le_rate_mul_gain {n : ℕ} {P : Type*} [Fintype P] [DecidableEq P]
    (I : Instance n P) (μ : P → ℝ) (s : MESState n P) (p : P) (ρ : ℝ)
    (hsel : MESSelects I μ s p ρ) (i : Fin n) :
    s.remaining i - (mesNext I μ s p ρ).remaining i ≤
      ρ * (voterSatisfaction I μ i (mesNext I μ s p ρ).chosen - voterSatisfaction I μ i s.chosen) := by sorry

end MixedPB
