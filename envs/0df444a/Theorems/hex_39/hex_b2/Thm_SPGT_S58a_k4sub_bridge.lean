-- Prove2me | Theorems.hex_39.hex_b2.Thm_SPGT_S58a_k4sub_bridge
-- name    : SPGT.S58a.k4sub_bridge
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-29T11:14:55.539703+00:00
-- url     : https://prove2.me/theorems/39b2d53d-703f-56f1-9e6c-359a9aa665cb
-- title:
--   A nondegenerate $K_4$-subdivision inside $J$ gives a nondegenerate appearance of $K_4$
-- statement:
--   Let $L(H)$ be an appearance of a graph $J$ in a graph $G$. Here $H$ is a bipartite subdivision of $J$, the branch of $H$ corresponding to the edge $uv$ of $J$ has $\ell(uv)=|R_{uv}|$ edges, and its edges form the induced path $R_{uv}$ of $G$.
--
--   Suppose $J$ contains a subdivision of $K_4$: branch vertices $\varphi(0),\dots,\varphi(3)$ joined by internally disjoint paths $T_{ij}$ of $J$. Suppose also that this subdivision is nondegenerate for the branch lengths $\ell$: there is no cycle $\varphi(a)\varphi(b)\varphi(c)\varphi(d)$ through all four branch vertices whose four paths $T_{ab},T_{bc},T_{cd},T_{da}$ all have weighted length
--
--   $$\sum_{xy\in E(T)}\ell(xy)=1.$$
--
--   Then $K_4$ has a nondegenerate appearance in $G$.
--
--   The subgraph $H'$ of $H$ formed by the branches along the paths $T_{ij}$ is a bipartite subdivision of $K_4$. Its line graph $L(H')$ is an induced subgraph of $L(H)$, hence of $G$, and it is degenerate exactly when some 4-cycle of $H'$ passes through all four branch vertices. This is the step in the proof of CRST 5.3 that passes from a subgraph $H'$ of $H$ to an appearance of $K_4$.
-- source:
--   Chudnovsky, Robertson, Seymour, Thomas, The strong perfect graph theorem, Annals of Math. 164 (2006) 51-229, Section 5, statement 5.3 and its proof (pp. 74-75); definition of degenerate appearance (p. 72).

import Mathlib
import Definitions.hex_e6.hex_54.Def_SPGT_Core
import Definitions.hex_e3.hex_f0.Def_SPGT_LineGraph
import Definitions.hex_92.hex_70.Def_SPGT_S58a

namespace SPGT.S58a

theorem k4sub_bridge {W V : Type*} [Fintype W] [DecidableEq W] [Fintype V] [DecidableEq V]
    (J : SimpleGraph W) (G : SimpleGraph V) (R : W → W → List V) (hR : IsAppearance J G R)
    (φ : Fin 4 → W) (T : Fin 4 → Fin 4 → List W) (hK : IsK4Sub J φ T)
    (hnd : ¬ IsDegenK4Sub (fun x y => (R x y).length) T) : AppearsK4Nondegenerate G := by sorry

end SPGT.S58a
