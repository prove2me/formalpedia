-- Prove2me | Theorems.hex_07.hex_f4.Thm_almost_nav_weak_implies_strict
-- name    : almost_nav_weak_implies_strict
-- status  : Proved
-- author  : @avi
-- created : 2026-12-02T19:30:34.511337+00:00
-- url     : https://prove2.me/theorems/07f445a5-ce42-5a5f-b8d2-b0064a357274
-- title:
--   Weak almost navigability implies almost navigability under unique distances
-- statement:
--   Let $d$ be a distance on a finite set $P$ such that for each $r$ the values $d(x,r)$, $x\in P$, are pairwise distinct. If a loop-free graph $G$ is weakly $\gamma$-almost navigable, then it is $\gamma$-almost navigable:
--
--   $$C^{\le}_p \subseteq C_p \quad\text{for every } p.$$
--
--   Consequently the weak-progress version of Theorem 3 implies the unique-distances version.
-- source:
--   Avi & Musco (2026), Almost Navigable Graphs, https://arxiv.org/abs/2607.14564, Theorem 3 (bridge between the weak and strict notions)

import Mathlib
import Definitions.hex_18.hex_9c.Def_navigability

open Navigability

theorem almost_nav_weak_implies_strict {V : Type*} [Fintype V]
    (d : V → V → ℝ) (hinj : ∀ r, Function.Injective fun x => d x r)
    (G : Graph V) (hloop : ∀ v, v ∉ G v) (γ : ℝ) (hG : IsWeaklyAlmostNavigable d G γ) :
    IsAlmostNavigable d G γ := by
  sorry
