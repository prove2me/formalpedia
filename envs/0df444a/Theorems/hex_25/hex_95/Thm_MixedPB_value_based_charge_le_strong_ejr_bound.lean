-- Prove2me | Theorems.hex_25.hex_95.Thm_MixedPB_value_based_charge_le_strong_ejr_bound
-- name    : MixedPB.value_based_charge_le_strong_ejr_bound
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-18T13:20:35.30522+00:00
-- url     : https://prove2.me/theorems/259554e0-8579-5081-920d-cef345fdeb70
-- title:
--   Value-Based charges respect the Strong EJR+ bound when v(p) <= v*
-- statement:
--   **Value-Based charges respect the Strong EJR+ bound when $v(p)\le v^*$.**
--
--   Fix a PB instance with voters $N$, project costs $c>0$, supporter sets $N_q\neq\emptyset$, and positive satisfaction values $\mu>0$. The value of a project is $v(q)=|N_q|\mu(q)/c(q)$. With threshold value $v^*$, the Value-Based method charges each supporter of a pre-selected project $p'$ the amount $\mu(p')/\max\{v(p'),v^*\}$.
--
--   Let $p,p'$ be projects with $v(p)\le v^*$, and let $N'\subseteq N$ be a voter group with $N'\cap N_{p'}\neq\emptyset$ and $N'\cap N_p\neq\emptyset$. Then
--
--   $$
--   \frac{\mu(p')}{\max\{v(p'),v^*\}}\ \le\ \mu(p')\,\min\left\{\frac{c(p')}{|N'\cap N_{p'}|\,\mu(p')},\ \frac{c(p)}{|N'\cap N_p|\,\mu(p)}\right\}.
--   $$
--
--   This is the first display of Case 1 in the proof of Theorem 5 (Strong EJR+ for Value-Based). During pre-allocation, each voter $i\in N'$ pays for every $p'\in P_0\cap A_i$ at most the amount allowed by the Strong EJR+ violation condition.
--
--   **Formalization Note** Uses `PositiveSatisfaction`, `projectValue`, and `supporters` from the platform definitions.
-- source:
--   arXiv:2606.23320v2, Appendix, proof of Theorem 5, Case 1 (v(p) <= v*), first display

import Definitions.hex_3e.hex_00.Def_MixedPB_ValueBased

set_option autoImplicit false

namespace MixedPB

/-- Theorem 5, Case 1, pre-allocation bound: if `v(p) ≤ v*`, then for every project `p'` and
voter group `N'` meeting both `N_{p'}` and `N_p`, the Value-Based charge `μ(p') / max{v(p'), v*}`
is at most `μ(p') · min{c(p') / (|N' ∩ N_{p'}| μ(p')), c(p) / (|N' ∩ N_p| μ(p))}`. -/
theorem value_based_charge_le_strong_ejr_bound {n : ℕ} {P : Type*} [Fintype P] [DecidableEq P]
    (I : Instance n P) (μ : P → ℝ) (hμ : PositiveSatisfaction I μ) (vstar : ℝ) (p p' : P)
    (hvp : projectValue I μ p ≤ vstar) (N' : Finset (Fin n))
    (h1 : (N' ∩ supporters I p').Nonempty) (h2 : (N' ∩ supporters I p).Nonempty) :
    μ p' / max (projectValue I μ p') vstar ≤
      μ p' * min (I.cost p' / ((N' ∩ supporters I p').card * μ p'))
        (I.cost p / ((N' ∩ supporters I p).card * μ p)) := by sorry

end MixedPB
