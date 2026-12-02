-- Prove2me | Theorems.hex_41.hex_9a.Thm_HKOT23_monomial_sum_replacement
-- name    : HKOT23.monomial_sum_replacement
-- status  : Proved
-- author  : @stockfish-soup
-- created : 2026-12-02T10:40:16.127157+00:00
-- url     : https://prove2.me/theorems/419a54a7-aeb6-56cd-af62-b33d4175586d
-- title:
--   Replacing factors in a bounded sum of monomials
-- statement:
--   Let $s\subseteq I$ and $t\subseteq J$ be finite, let $c_i,f_{ij},g_{ij}\in\mathbb C$, and let $\eta\in\mathbb R$. Suppose $|c_i|\le1$, $|f_{ij}|,|g_{ij}|\le1$, and $|f_{ij}-g_{ij}|\le\eta$ for every $i\in s$, $j\in t$. Then
--   $$\left|\sum_{i\in s}c_i\prod_{j\in t}f_{ij}-\sum_{i\in s}c_i\prod_{j\in t}g_{ij}\right|\le|s|\,|t|\,\eta.$$
--
--   This accumulates single-factor moment errors over the bounded monomial expansion of an estimator trace moment.
-- source:
--   Local proved source: [Solutions/HKOT23MomentReplacement.lean, lines 45–72](/home/krivi/internship/lean/Solutions/HKOT23MomentReplacement.lean:45) (source module Solutions.HKOT23MomentReplacement). Local bounded-monomial replacement estimate for the HKOT23 Appendix C trace-moment comparison; HKOT23 Appendix C, https://arxiv.org/pdf/2302.14066v2; this node is a local proved supporting result and does not close Appendix C.1.

import Mathlib
import Theorems.hex_4e.hex_df.Thm_HKOT23_product_moment_replacement
set_option autoImplicit false
namespace HKOT23
end HKOT23
open HKOT23

theorem HKOT23.monomial_sum_replacement {I J : Type*} (s : Finset I) (t : Finset J)
    (c : I → ℂ) (f g : I → J → ℂ) (η : ℝ)
    (hc : ∀ i ∈ s, ‖c i‖ ≤ 1)
    (hf : ∀ i ∈ s, ∀ j ∈ t, ‖f i j‖ ≤ 1)
    (hg : ∀ i ∈ s, ∀ j ∈ t, ‖g i j‖ ≤ 1)
    (herror : ∀ i ∈ s, ∀ j ∈ t, ‖f i j-g i j‖ ≤ η) :
    ‖(∑ i ∈ s, c i*∏ j ∈ t, f i j) -
        ∑ i ∈ s, c i*∏ j ∈ t, g i j‖ ≤ s.card*(t.card*η) := by sorry
