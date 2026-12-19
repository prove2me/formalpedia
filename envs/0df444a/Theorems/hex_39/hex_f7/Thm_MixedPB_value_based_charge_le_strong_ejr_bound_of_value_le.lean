-- Prove2me | Theorems.hex_39.hex_f7.Thm_MixedPB_value_based_charge_le_strong_ejr_bound_of_value_le
-- name    : MixedPB.value_based_charge_le_strong_ejr_bound_of_value_le
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-18T14:04:45.971754+00:00
-- url     : https://prove2.me/theorems/39f73abb-ab8d-533f-81aa-b0c522e9c52f
-- title:
--   Value-Based charges respect the Strong EJR+ bound when v(p) <= max(v(p'), v*)
-- statement:
--   **Value-Based charges respect the Strong EJR+ bound whenever $v(p)\le\max\{v(p'),v^*\}$.**
--
--   Fix a PB instance with voters $N$, project costs $c>0$, supporter sets $N_q\neq\emptyset$, and positive satisfaction values $\mu>0$. The value of a project is $v(q)=|N_q|\mu(q)/c(q)$. With threshold value $v^*$, the Value-Based method charges each supporter of a pre-selected project $p'$ the amount $\mu(p')/\max\{v(p'),v^*\}$.
--
--   Let $p,p'$ be projects with $v(p)\le\max\{v(p'),v^*\}$, and let $N'\subseteq N$ be a voter group with $N'\cap N_{p'}\neq\emptyset$ and $N'\cap N_p\neq\emptyset$. Then
--
--   $$
--   \frac{\mu(p')}{\max\{v(p'),v^*\}}\ \le\ \mu(p')\,\min\left\{\frac{c(p')}{|N'\cap N_{p'}|\,\mu(p')},\ \frac{c(p)}{|N'\cap N_p|\,\mu(p)}\right\}.
--   $$
--
--   This bound is used in both cases of the proof of Theorem 5 (Strong EJR+ for Value-Based). In Case 1, $v(p)\le v^*$; in Case 2, claim (3), every $p'\in P_0'$ has $v(p')\ge v(p)$. It generalizes [value_based_charge_le_strong_ejr_bound](p2m:theorem/259554e0-8579-5081-920d-cef345fdeb70). During pre-allocation, each voter $i\in N'$ pays for every $p'\in P_0\cap A_i$ at most the amount allowed by the Strong EJR+ violation condition.
--
--   **Formalization Note** Uses `PositiveSatisfaction`, `projectValue`, and `supporters` from the platform definitions.
-- source:
--   arXiv:2606.23320v2, Appendix, proof of Theorem 5, Case 1 (first display) and Case 2, claim (3)

import Definitions.hex_3e.hex_00.Def_MixedPB_ValueBased

set_option autoImplicit false

namespace MixedPB

/-- Theorem 5, pre-allocation bound (both cases): if `v(p) ≤ max{v(p'), v*}` (e.g. `v(p) ≤ v*` in
Case 1, or `v(p) ≤ v(p')` in Case 2), then for every project `p'` and
voter group `N'` meeting both `N_{p'}` and `N_p`, the Value-Based charge `μ(p') / max{v(p'), v*}`
is at most `μ(p') · min{c(p') / (|N' ∩ N_{p'}| μ(p')), c(p) / (|N' ∩ N_p| μ(p))}`. -/
theorem value_based_charge_le_strong_ejr_bound_of_value_le {n : ℕ} {P : Type*} [Fintype P] [DecidableEq P]
    (I : Instance n P) (μ : P → ℝ) (hμ : PositiveSatisfaction I μ) (vstar : ℝ) (p p' : P)
    (hvp : projectValue I μ p ≤ max (projectValue I μ p') vstar) (N' : Finset (Fin n))
    (h1 : (N' ∩ supporters I p').Nonempty) (h2 : (N' ∩ supporters I p).Nonempty) :
    μ p' / max (projectValue I μ p') vstar ≤
      μ p' * min (I.cost p' / ((N' ∩ supporters I p').card * μ p'))
        (I.cost p / ((N' ∩ supporters I p).card * μ p)) := by sorry

end MixedPB
