-- Prove2me | Theorems.hex_23.hex_51.Thm_AgnosticTNS_Aux_A8_same_depth_subtrees_disjoint
-- name    : AgnosticTNS.Aux.A8.same_depth_subtrees_disjoint
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-29T16:43:34.53926+00:00
-- url     : https://prove2.me/theorems/2351d513-2df2-587b-b96c-6d390125e0dc
-- title:
--   Rooted subtrees at equal depth are disjoint (Remark A.8)
-- statement:
--   This is the combinatorial fact behind Remark A.8 of Caro–McHugh–Strelchuk (parallelisation of the TTN learner, Algorithm 6).
--
--   Let $T$ be a tree on the vertex set $[n]$, rooted at a vertex $\ell$, and for a vertex $u$ let
--   $$
--   T_u=\{w\in[n] : \operatorname{dist}(\ell,w)=\operatorname{dist}(\ell,u)+\operatorname{dist}(u,w)\}
--   $$
--   be the rooted subtree of $u$, i.e. the set of vertices whose path to the root passes through $u$. If $u\neq v$ are vertices at the same depth, $\operatorname{dist}(\ell,u)=\operatorname{dist}(\ell,v)$, then
--   $$
--   T_u\cap T_v=\varnothing .
--   $$
--
--   Consequently the operations of Algorithm 6 attached to distinct vertices of the same depth act on disjoint sets of qudits and commute, so these parts of the algorithm can be run in parallel.
-- source:
--   Caro–McHugh–Strelchuk, Efficient Agnostic Learning of Tensor Network States (STOC 2027 submission #1106), Appendix A.2, Remark A.8, p.76

import Mathlib

namespace AgnosticTNS.Aux.A8

theorem same_depth_subtrees_disjoint {n : ℕ} (T : SimpleGraph (Fin n)) (hT : T.IsTree) (ℓ u v : Fin n)
    (hdepth : T.dist ℓ u = T.dist ℓ v) (huv : u ≠ v) :
    Disjoint (Finset.univ.filter fun w => T.dist ℓ w = T.dist ℓ u + T.dist u w)
      (Finset.univ.filter fun w => T.dist ℓ w = T.dist ℓ v + T.dist v w) := by sorry

end AgnosticTNS.Aux.A8
