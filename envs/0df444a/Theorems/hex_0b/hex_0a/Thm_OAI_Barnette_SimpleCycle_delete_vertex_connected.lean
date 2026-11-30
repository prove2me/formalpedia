-- Prove2me | Theorems.hex_0b.hex_0a.Thm_OAI_Barnette_SimpleCycle_delete_vertex_connected
-- name    : OAI.Barnette.SimpleCycle.delete_vertex_connected
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-10-18T03:07:08.821567+00:00
-- url     : https://prove2.me/theorems/0b0a6f93-1402-463f-a755-c3dde6b856f7
-- title:
--   Deleting one vertex from a connected 2-regular finite graph leaves a connected graph
-- statement:
--   Let $G$ be a simple graph on a finite vertex set $V$ that is connected and *2-regular* (every vertex has exactly two neighbours). For $S\subseteq V$ write $G[S]$ for the subgraph induced on $S$: its vertices are the elements of $S$ and two of them are adjacent iff they are adjacent in $G$.
--
--   **Theorem.** For every vertex $v\in V$, the graph obtained by deleting $v$ is connected:
--
--   $$
--   G\bigl[V\setminus\{v\}\bigr]\ \text{is connected}\qquad\text{for every } v\in V .
--   $$
--
--   Here connectedness includes nonemptiness; it holds because a connected 2-regular finite graph is a single cycle with at least three vertices, and removing a vertex from a cycle leaves a path. The lemma is used for a connected 2-regular spanning subgraph of a capped graph (that is, a Hamiltonian cycle of it) passing through the contracted vertex: deleting that vertex leaves a connected graph on the kept side, and this connectivity is transported back to the original network.
--
--   **Formalization Note** The deleted graph is `G.induce {w | w ≠ v}`; regularity is `G.IsRegularOfDegree 2` with classical decidability.
-- source:
--   https://github.com/openai/math/blob/1581d4cbdd69a0faf34b2089614fe2a814316a6a/lean/OAI/Combinatorics/Hamiltonian/CappedDuality.lean#L223-L247

import Mathlib
import Definitions.hex_cb.hex_54.Def_BarnetteHamiltonian
import Definitions.hex_bd.hex_87.Def_OAI_Combinatorics_Hamiltonian_Network
import Definitions.hex_e7.hex_56.Def_OAI_Combinatorics_Hamiltonian_CutSpaces
import Definitions.hex_c6.hex_23.Def_OAI_Combinatorics_Hamiltonian_FlowCircuits
import Definitions.hex_83.hex_82.Def_OAI_Combinatorics_Hamiltonian_Bonds
import Definitions.hex_7f.hex_4e.Def_OAI_Combinatorics_Hamiltonian_Quotients
import Definitions.hex_2d.hex_92.Def_OAI_Combinatorics_Hamiltonian_DiskRegions
import Definitions.hex_39.hex_ba.Def_OAI_Combinatorics_Hamiltonian_StateDisk
import Definitions.hex_e7.hex_40.Def_OAI_Combinatorics_Hamiltonian_Circulation
import Definitions.hex_ea.hex_dc.Def_OAI_Combinatorics_Hamiltonian_TriangleSystem
import Definitions.hex_08.hex_4a.Def_OAI_Combinatorics_Hamiltonian_ColoredDual
import Definitions.hex_e6.hex_f7.Def_OAI_Combinatorics_Hamiltonian_CycleReversal
import Definitions.hex_f0.hex_88.Def_OAI_Combinatorics_Hamiltonian_PairPhases
import Definitions.hex_93.hex_5f.Def_OAI_Combinatorics_Hamiltonian_PairPolynomials
import Definitions.hex_f3.hex_3f.Def_OAI_Combinatorics_Hamiltonian_Forest
import Definitions.hex_1d.hex_7f.Def_OAI_Combinatorics_Hamiltonian_Contraction
import Definitions.hex_94.hex_12.Def_OAI_Combinatorics_Hamiltonian_MinorDuality
import Definitions.hex_35.hex_5b.Def_OAI_Combinatorics_Hamiltonian_BMatching
import Definitions.hex_f2.hex_62.Def_OAI_Combinatorics_Hamiltonian_Matching
import Definitions.hex_9b.hex_e7.Def_OAI_Combinatorics_Hamiltonian_ForestMatching
import Definitions.hex_20.hex_71.Def_OAI_Combinatorics_Hamiltonian_ThreeCuts

open OAI OAI.Barnette
open scoped Classical
variable {V : Type*} [Fintype V] (G : SimpleGraph V)

theorem OAI.Barnette.SimpleCycle.delete_vertex_connected (hc : G.Connected) (hd : G.IsRegularOfDegree 2) (v : V) :
    (G.induce {w | w ≠ v}).Connected := by sorry
