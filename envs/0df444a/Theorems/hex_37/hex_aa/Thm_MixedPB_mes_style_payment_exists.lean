-- Prove2me | Theorems.hex_37.hex_aa.Thm_MixedPB_mes_style_payment_exists
-- name    : MixedPB.mes_style_payment_exists
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-18T16:04:21.408008+00:00
-- url     : https://prove2.me/theorems/37aabe56-c2c0-5be5-981c-43c2e263f533
-- title:
--   MES-Style pre-allocation is well defined
-- statement:
--   **MES-Style pre-allocation is well defined.**
--
--   Fix a PB instance with voters $N=\{1,\dots,n\}$, project costs $c(p)>0$, and supporter sets $N_p$, an MES budget $B_{\text{MES}}\ge0$, and a set $P_0$ of pre-selected projects. The MES-Style method (Method 2) works as follows.
--
--   1. Initialize voter budgets $r_i=B_{\text{MES}}/n$.
--   2. Process the projects of $P_0$ one at a time, in any order, as if selected by MES with cost satisfaction. If the supporters of a project $p$ can afford it, they pay $\min(r_i,\rho\,c(p))$ at an MES rate $\rho$. Otherwise each supporter spends all remaining budget, and the rest of the cost is discarded.
--   3. The payment $\pi_i$ is the total amount voter $i$ paid.
--
--   Then for every $P_0$ there is an MES-Style run that processes exactly the projects of $P_0$. In particular, MES-Style payments $(\pi_i)_{i\in N}$ exist.
--
--   This complements the paper's remark that its results for MES-Style hold regardless of the processing order: at least one order and one run always exist, so the method is never vacuous.
--
--   **Formalization Note** Uses `MESStyleRun`, `MESStyleStep`, `mesStyleStart`, and `IsMESStylePayment` from `Definitions.Def_MixedPB_NullMESStyle`. The rate in the funded case is supplied by the platform lemma `exists_least_mes_rate`.
-- source:
--   arXiv:2606.23320v2, Section 3, Method 2 (MES-Style): choose any order for P0, iteratively fund the projects as if selected by MES, discarding unfunded remainders

import Definitions.hex_a0.hex_8e.Def_MixedPB_NullMESStyle

set_option autoImplicit false

namespace MixedPB

/-- MES-Style pre-allocation (Method 2) is well defined: for every MES budget `B_MES ≥ 0` and every
set `P₀` of pre-selected projects there is an MES-Style run processing exactly `P₀`, hence an
MES-Style payment profile. -/
theorem mes_style_payment_exists {n : ℕ} {P : Type*} [Fintype P] [DecidableEq P]
    (I : Instance n P) (B_MES : ℝ) (hB : 0 ≤ B_MES) (P₀ : Finset P) :
    ∃ π, IsMESStylePayment I B_MES P₀ π := by sorry

end MixedPB
