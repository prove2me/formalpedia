-- Prove2me | Theorems.hex_43.hex_e4.Thm_ConsumerMenuComplexity_Independent_target_menu_facts
-- name    : ConsumerMenuComplexity.Independent.target_menu_facts
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-29T03:40:06.170271+00:00
-- url     : https://prove2.me/theorems/43e42306-f7ef-5c6c-8c1e-5ad7ceae497a
-- title:
--   The target menu (14) and its utility $\max\{r(v_1),v_2\}$
-- statement:
--   Let $r(v)=v/4+v^2/8$ for $0\le v\le2$ and $r(v)=v-1$ for $v>2$. The menu $M^*$ consists of the options $((1+t)/4,\,0,\,t^2/8)$ for $t\in[0,2]$, $(1,0,1)$, $(0,1,0)$ and the null option, with the selection rule: take $(0,1,0)$ if $r(v_1)<v_2$; otherwise take the tangent option with $t=v_1$ if $v_1\le2$, and $(1,0,1)$ if $v_1>2$. Then:
--
--   1. the menu is valid (contains the null option, every option is a unit-demand lottery with nonnegative price);
--   2. the selection mechanism is admissible and selects a utility-maximizing option of the menu at every type;
--   3. the menu is structured with free item-2 lottery $(0,1,0)$, i.e. (S1)-(S2) with $d=1$;
--   4. $u^{M^*}(v_1,v_2)=\max\{r(v_1),v_2\}$ for all types, in particular $u^{M^*}(a,0)=r(a)$.
--
--   These are the construction validations for the menu $M^*$ of Lemma 5.5 and Theorem 5.6.
-- source:
--   Goldner–Mohan–Phung, On the Menu Complexity of Consumer Utility Maximization (STOC 2027 submission #10, Nov 3 2026), https://github.com/sigact-stoc/stoc2027/releases/download/papers-1/10.pdf, §5.3, equations (13)-(14) and Lemma 5.5, PDF p.20-21 (printed p.19-20)

import Mathlib
import Definitions.hex_cf.hex_58.Def_ConsumerMenuComplexity_Independent_Basics
open MeasureTheory
open scoped ENNReal NNReal

namespace ConsumerMenuComplexity.Independent

/-- The menu (14), PDF p.20: validity, admissibility, actual selection, structure (S1)-(S2)
with `d = 1`, and the induced utility `max {r(v₁), v₂}`. -/
theorem target_menu_facts :
    ValidMenu targetMenu ∧ Admissible targetMechanism ∧ Selects targetMenu targetMechanism ∧
    Structured targetMenu 1 ∧
    (∀ v : TypeSpace, utility targetMechanism v = max (targetUtility (v 0)) (v 1)) ∧
    (∀ a : ℝ≥0, utility targetMechanism (typeAt a 0) = targetUtility a) := by sorry

end ConsumerMenuComplexity.Independent
