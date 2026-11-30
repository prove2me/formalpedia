-- Prove2me | Theorems.hex_0e.hex_e8.Thm_OAI_PolynomialVacuumBridge_Corridor_box_two_faces
-- name    : OAI.PolynomialVacuumBridge.Corridor.box_two_faces
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-10-18T12:01:04.829252+00:00
-- url     : https://prove2.me/theorems/0ee85873-5db6-4d92-8a6e-3090b663c0bf
-- title:
--   Box membership of an edge from two opposite faces
-- statement:
--   The honeycomb lattice has vertices $\mathrm{up}(i,j)$ and $\mathrm{down}(i,j)$ with $i,j\in\mathbb Z$; $\mathrm{up}(i,j)$ is adjacent to $\mathrm{down}(i,j-1)$, $\mathrm{down}(i,j)$ and $\mathrm{down}(i-1,j)$, reached through slots $0,1,2$. The critical activity is $\lambda=1/(2\cos(\pi/8))$. A germ $g=(v,k)$ is a vertex together with the slot $k$ of the edge through which the walk entered $v$, and a walk from $g$ is encoded by a word $w\in\{\text{left},\text{right}\}^*$ of turns. A box is given by integer bounds $\ell_k\le\mathrm{boxIndex}_k<h_k$ in the three directions. Let $v$ be a vertex, $k$ a slot, and consider the edge from $v$ through slot $k+1$. Let $r$ be a vertex of the right face of the germ $(v,k)$ and $s$ a vertex of the left face of $(\mathrm{neighbor}(v,k+1),k+2)$, two faces on opposite sides of this edge. If $r$ and $s$ both lie in the box, then
--   $$
--   v\in\text{box}\quad\text{or}\quad\mathrm{neighbor}(v,k+1)\in\text{box}.
--   $$
--
--   So a box containing vertices on both sides of an edge contains an endpoint of that edge.
-- source:
--   https://github.com/openai/math/blob/1581d4cbdd69a0faf34b2089614fe2a814316a6a/lean/OAI/Combinatorics/HoneycombCorridor/Convexity.lean#L191-L206

import Mathlib
import Definitions.hex_67.hex_8d.Def_HoneycombBridgeFiniteness
import Definitions.hex_1a.hex_ef.Def_OAI_Combinatorics_HoneycombCorridor_Basic
import Definitions.hex_a3.hex_71.Def_OAI_Combinatorics_HoneycombCorridor_Excursions
import Definitions.hex_e4.hex_3b.Def_OAI_Combinatorics_HoneycombCorridor_IntegerPotential
import Definitions.hex_4c.hex_b6.Def_OAI_Combinatorics_HoneycombCorridor_EdgeFlow
import Definitions.hex_db.hex_58.Def_OAI_Combinatorics_HoneycombCorridor_Contours
import Definitions.hex_21.hex_9b.Def_OAI_Combinatorics_HoneycombCorridor_Cells
import Definitions.hex_05.hex_2b.Def_OAI_Combinatorics_HoneycombCorridor_RationalPotential
import Definitions.hex_f7.hex_61.Def_OAI_Combinatorics_HoneycombCorridor_Currents
import Definitions.hex_82.hex_c0.Def_OAI_Combinatorics_HoneycombCorridor_PotentialSupport
import Definitions.hex_6e.hex_d4.Def_OAI_Combinatorics_HoneycombCorridor_Incidence
import Definitions.hex_db.hex_9d.Def_OAI_Combinatorics_HoneycombCorridor_Curvature
import Definitions.hex_31.hex_05.Def_OAI_Combinatorics_HoneycombCorridor_Polygons
import Definitions.hex_c0.hex_29.Def_OAI_Combinatorics_HoneycombCorridor_CollisionPhase
import Definitions.hex_b6.hex_91.Def_OAI_Combinatorics_HoneycombCorridor_CycleSplice
import Definitions.hex_e6.hex_b8.Def_OAI_Combinatorics_HoneycombCorridor_CollisionHistories
import Definitions.hex_c0.hex_cf.Def_OAI_Combinatorics_HoneycombCorridor_PolygonGeometry
import Definitions.hex_e5.hex_9c.Def_OAI_Combinatorics_HoneycombCorridor_CollisionCancellation
import Definitions.hex_fd.hex_e1.Def_OAI_Combinatorics_HoneycombCorridor_Traversals
import Definitions.hex_7e.hex_6f.Def_OAI_Combinatorics_HoneycombCorridor_ReturnCycles
import Definitions.hex_03.hex_c8.Def_OAI_Combinatorics_HoneycombCorridor_CollisionStems
import Definitions.hex_ba.hex_88.Def_OAI_Combinatorics_HoneycombCorridor_CollisionGrouping
import Definitions.hex_f5.hex_e7.Def_OAI_Combinatorics_HoneycombCorridor_Convexity

open OAI OAI.PolynomialVacuumBridge OAI.PolynomialVacuumBridge.Corridor

theorem OAI.PolynomialVacuumBridge.Corridor.box_two_faces (lo hi : Fin 3 → ℤ) (v r s : Vertex) (k : Fin 3)
    (hr : r ∈ faceVertices (rightFace (v,k)))
    (hs : s ∈ faceVertices (leftFace (neighbor v (k+1),k+2)))
    (hr' : BoxMem lo hi r) (hs' : BoxMem lo hi s) :
    BoxMem lo hi v ∨ BoxMem lo hi (neighbor v (k+1)) := by sorry
