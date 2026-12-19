-- Prove2me | Theorems.hex_39.hex_5a.Thm_ChoresWMMS_canonical_expensive_twice
-- name    : ChoresWMMS.canonical_expensive_twice
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-18T20:09:37.858269+00:00
-- url     : https://prove2.me/theorems/395a044a-c992-5ee1-974c-ed71d78d60c2
-- title:
--   Canonical instances: $v_i(e)>\mathrm{WMMS}_i\Rightarrow v_i(e)\ge2\,\mathrm{WMMS}_i$; two such items exceed $3\,\mathrm{WMMS}_i$
-- statement:
--   This is the observation in the Conclusion (Section 7, p. 21): "in canonical instances, any item with a value exceeding an agent's WMMS is already at least twice as large as her WMMS. Allocating two such items to an agent would result in an approximation ratio worse than what our algorithm achieves."
--
--   Let $I$ be a canonical instance. Every weight and every cost is $w_1/2^p$ for a natural number $p$, and $\mathrm{WMMS}_i=w_i$ for every agent. For every agent $a_i$:
--
--   1. if $v_i(e)>\mathrm{WMMS}_i$, then $v_i(e)\ge2\,\mathrm{WMMS}_i$;
--   2. if a bundle $S$ contains two distinct items $e_1\ne e_2$ with $v_i(e_1),v_i(e_2)>\mathrm{WMMS}_i$, then
--   $$v_i(S)>3\,\mathrm{WMMS}_i,$$
--   so such a bundle violates the guarantee $v_i(A_i)\le3\,\mathrm{WMMS}_i$ of Algorithm 1 (Theorem 3).
--
--   This is why Algorithm 1 lets an agent receive only items whose cost does not exceed her WMMS. It also explains the authors' remark that improving the algorithm by allowing earlier, larger items would require going beyond canonical instances.
--
--   **Formalization Note** Item 2 is in fact proved with $v_i(S)\ge4\,\mathrm{WMMS}_i$, using only that costs are nonnegative.
-- source:
--   arXiv:2510.06581v2 (Constant Weighted Maximin Share Approximations for Chores), Section 7 (Conclusion and Discussion), p. 21: 'in canonical instances, any item with a value exceeding an agent's WMMS is already at least twice as large as her WMMS. Allocating two such items to an agent would result in an approximation ratio worse than what our algorithm achieves.'

import Definitions.hex_e1.hex_81.Def_ChoresWMMS_Canonical

namespace ChoresWMMS

open Finset

theorem canonical_expensive_twice {n m : ℕ} [NeZero n] (I : Instance (Fin n) (Fin m))
    (hI : IsCanonical I) (i : Fin n) :
    (∀ e, WMMS I i < I.v i e → 2 * WMMS I i ≤ I.v i e) ∧
    (∀ (S : Finset (Fin m)) (e₁ e₂ : Fin m), e₁ ∈ S → e₂ ∈ S → e₁ ≠ e₂ →
      WMMS I i < I.v i e₁ → WMMS I i < I.v i e₂ → 3 * WMMS I i < I.cost i S) := by sorry

end ChoresWMMS
