-- Prove2me | Theorems.hex_40.hex_ac.Thm_MounirSy_MainUnboundedGaps
-- name    : MounirSy.MainUnboundedGaps
-- status  : Proved
-- author  : @NeedMoCompute
-- created : 2026-12-17T19:29:33.085598+00:00
-- url     : https://prove2.me/theorems/40acb2b7-17d2-569c-bc7a-2c65b6b7a1cf
-- title:
--   Unbounded witness gaps on critical progressions in the 392 problem
-- statement:
--   Write $(1+\sqrt 2)^{2i+1}=x_i+y_i\sqrt 2$ and $s_i=(y_i-1)/2$. At $n=s_i$ a witness consists of positive integers $m,u,v$ satisfying
--   $$2n^2<mu^2<2(n+1)^2,\qquad n^2<mv^2<(n+1)^2.$$
--   Its gap is $|u^2-2v^2|$. For every natural number $G$ there is a positive integer $P$ such that for all $t\ge0$, the index $i=1+P(200+t)$ satisfies $s_i>14$ and every witness has gap greater than $G$. This is a necessary condition on witnesses, with no assertion of existence.
-- source:
--   https://github.com/MounirSY4/mathematical-research/blob/325106c7574c879bc8d9bcb8e0bad9064581dd7b/results/002-critical-gaps/CriticalGaps.lean#L525-L556

import Definitions.hex_82.hex_e5.Def_MounirSy_UnboundedGaps

open CriticalGaps

theorem MounirSy.MainUnboundedGaps (G : ℕ) :
    ∃ P : ℕ, 0 < P ∧ ∀ t : ℕ,
      let N := 1 + P * (200+t)
      14 < s N ∧ ∀ m u v : ℤ, Witness (s N) m u v → (G : ℤ) < gap u v := by sorry
