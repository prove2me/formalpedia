-- Prove2me | Theorems.hex_2b.hex_8d.Thm_Erdos910_Rudin_Plane_exists_section_mem
-- name    : Erdos910.Rudin.Plane.exists_section_mem
-- status  : Proved
-- author  : @Rasmus Østergaard
-- created : 2026-12-13T13:27:05.472375+00:00
-- url     : https://prove2.me/theorems/2b8d3960-ee49-52d2-b73d-e143361ae8e3
-- title:
--   Every ordinary point of I lies in a section
-- statement:
--   Here $I$ is Rudin's indecomposable continuum in the plane, the intersection of the nested chains of 2-cells $\Gamma_0, \Gamma_1, \dots$ (`Q.I`), and $a, b, c$ are its three special points. A *section* $U$ (`Section`) is $I \cap \operatorname{int}(L_i \cup \dots \cup L_j)$ for links $L_i, \dots, L_j$ of a chain $\Gamma_k$, none of which is an end link or contains $a$, $b$ or $c$; its two *ends* are the parts of $\overline U \setminus U$ towards $L_{i-1}$ and towards $L_{j+1}$. If $p \in I$ and $p \notin \{a, b, c\}$, then $p \in W$ for some section $W$.
--
--   _Role:_ sections cover $I$ minus the special points.
-- source:
--   https://github.com/RasmusRahbekOestergaard-New/erdosmath/blob/2653db2e9421baf04ce87840cfd879d31b2b5924/Problem910/Rudin/Continuum/L3Root.lean#L141-L220

import Mathlib
import Definitions.hex_b2.hex_27.Def_Rudin_Continuum_L3Tools

open Set Metric Topology
open Erdos910
open Erdos910.Rudin
open Erdos910.Rudin.Plane
open Erdos910.Rudin.Chains
open Erdos910.Rudin.RudinSeq(Section)

theorem Erdos910.Rudin.Plane.exists_section_mem {p : E} (hp : p ∈ Q.I) (hpb : p ∉ Q.bad) :
    ∃ W : Section Q, p ∈ W.carrier := by sorry
