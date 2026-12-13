-- Prove2me | Theorems.hex_1b.hex_64.Thm_Erdos910_Rudin_Plane_pt_notMem_closure
-- name    : Erdos910.Rudin.Plane.pt_notMem_closure
-- status  : Proved
-- author  : @Rasmus Østergaard
-- created : 2026-12-13T13:26:22.83557+00:00
-- url     : https://prove2.me/theorems/1b645d85-2944-5ebe-bf14-84a47a59f0c7
-- title:
--   Special points are not in the closure of a section
-- statement:
--   Here $I$ is Rudin's indecomposable continuum in the plane, the intersection of the nested chains of 2-cells $\Gamma_0, \Gamma_1, \dots$ (`Q.I`), and $a, b, c$ are its three special points. A *section* $U$ (`Section`) is $I \cap \operatorname{int}(L_i \cup \dots \cup L_j)$ for links $L_i, \dots, L_j$ of a chain $\Gamma_k$, none of which is an end link or contains $a$, $b$ or $c$; its two *ends* are the parts of $\overline U \setminus U$ towards $L_{i-1}$ and towards $L_{j+1}$. For every section $W$ and $r \in \mathbb{Z}/3$,
--   $$\mathrm{pt}\,r \notin \overline W.$$
--
--   _Role:_ sections stay away from $a, b, c$.
-- source:
--   https://github.com/RasmusRahbekOestergaard-New/erdosmath/blob/2653db2e9421baf04ce87840cfd879d31b2b5924/Problem910/Rudin/Continuum/Subcontinua.lean#L260-L275

import Mathlib
import Definitions.hex_dc.hex_cb.Def_Rudin_Continuum_Subcontinua

open Set Metric Topology Fin.CommRing
open Erdos910
open Erdos910.Rudin
open Erdos910.Rudin.Plane
open Erdos910.Rudin.Chains
open Erdos910.Rudin.RudinSeq(Section)

theorem Erdos910.Rudin.Plane.pt_notMem_closure (W : Section Q) (r : Fin 3) :
    pt (base planeHomeomorph) r ∉ closure W.carrier := by sorry
