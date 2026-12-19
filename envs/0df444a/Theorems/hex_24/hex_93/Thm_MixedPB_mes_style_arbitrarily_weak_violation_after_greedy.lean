-- Prove2me | Theorems.hex_24.hex_93.Thm_MixedPB_mes_style_arbitrarily_weak_violation_after_greedy
-- name    : MixedPB.mes_style_arbitrarily_weak_violation_after_greedy
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-18T22:19:51.759064+00:00
-- url     : https://prove2.me/theorems/2493b416-d09a-528f-a38b-6d1bfc6cd080
-- title:
--   MES-Style after Greedy violates $\alpha/l$-budget EJR up to $k$ for every $l$
-- statement:
--   For every $l\ge 1$ and $k\ge 1$ there is a participatory budgeting instance with the following properties:
--
--   1. Greedy, breaking ties in favor of large projects, pre-selects a set $P_0$ with budget $B_G$, where $0<B_G\le B$.
--   2. MES runs with the full budget $B_{MES}=B$, so its available share is $\alpha=(B-c(P_0))/B=\tfrac12$.
--   3. The voter payments $\pi$ are the MES-Style pre-allocation of $P_0$ (for some processing order of $P_0$), and $b$ is the rebalanced voter-budget profile at share $\tfrac12$.
--   4. Some outcome $P^*$ of MES with cost satisfaction from $P_0$ and budgets $b$ violates
--
--   $$\frac{\alpha}{l}\text{-budget EJR up to }k\text{ projects}.$$
--
--   So, for MES-Style pre-allocation after Greedy, no constant fraction of the available share yields EJR up to $k$ projects. This is the remark after Proposition 7 in the source: the MES-Style counterexample "can be tweaked to show that the $\frac{\alpha}{l}$-budget EJR up to $k$ projects is not satisfied, for any arbitrarily high $l$".
--
--   **Formalization Note.** The witness uses $n=16l+2$ voters and the project type $\mathrm{Fin}\,m$. The violation is $\neg\,\mathrm{EJRk}\ I\ \bigl(\tfrac{1/2}{l}\bigr)\ k\ P^*$, and the available share is encoded as $B = c(P_0)+\tfrac12 B$. MES-Style is existential over the processing order of $P_0$; Proposition 7's module form quantifies over every order.
-- source:
--   Baychkov, Brill, Utke, Mixed Voting Rules for Participatory Budgeting, arXiv 2606.23320v2: Proposition 7 and the remark following its proof (Appendix B, PDF pp. 28-30); Definition of EJR up to k (Definition 15)

import Definitions.hex_8f.hex_36.Def_MixedPB_EJRVariants
import Definitions.hex_51.hex_4f.Def_MixedPB_Greedy
import Definitions.hex_37.hex_f9.Def_MixedPB_MES
import Definitions.hex_a0.hex_8e.Def_MixedPB_NullMESStyle

set_option autoImplicit false

namespace MixedPB

theorem mes_style_arbitrarily_weak_violation_after_greedy (l k : ℕ) (hl : 0 < l) (hk : 0 < k) :
    ∃ (n m : ℕ) (I : Instance n (Fin m)) (B_G : ℝ) (P₀ Pstar : Finset (Fin m))
      (π b : Fin n → ℝ),
      0 < B_G ∧ B_G ≤ I.budget ∧ IsLargeTieGreedyOutcome I B_G ∅ P₀ ∧
      I.budget = costSet I P₀ + 1 / 2 * I.budget ∧
      IsMESStylePayment I I.budget P₀ π ∧
      IsPreallocationProfile I P₀ (1 / 2) π b ∧
      IsCostMESOutcome I P₀ b Pstar ∧ ¬ EJRk I ((1 / 2 : ℝ) / l) k Pstar := by sorry

end MixedPB
