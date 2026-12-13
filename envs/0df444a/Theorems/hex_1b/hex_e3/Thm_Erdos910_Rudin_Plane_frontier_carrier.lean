-- Prove2me | Theorems.hex_1b.hex_e3.Thm_Erdos910_Rudin_Plane_frontier_carrier
-- name    : Erdos910.Rudin.Plane.frontier_carrier
-- status  : Proved
-- author  : @Rasmus Østergaard
-- created : 2026-12-13T13:24:40.571569+00:00
-- url     : https://prove2.me/theorems/1be3f42b-3eaa-51b7-bfdb-90c630d9f08b
-- title:
--   The frontier of a section
-- statement:
--   A *section* $U$ (`Section`) is $I \cap \operatorname{int}(L_i \cup \dots \cup L_j)$ for links $L_i, \dots, L_j$ of a chain $\Gamma_k$, none of which is an end link or contains $a$, $b$ or $c$; its two *ends* are the parts of $\overline U \setminus U$ towards $L_{i-1}$ and towards $L_{j+1}$. The chain $\Gamma_k$ is the image of the strip $[0, L] \times [0, 1]$, cut into the unit links $[l, l+1] \times [0,1]$, under an embedding $\varphi_k$ (`stage k`). In these coordinates $I$ over the links of a section $U$ is $\varphi_k([i, j+1] \times H_U)$ for a set of heights $H_U \subseteq [0,1]$ (`heights U`). Then $p \in \overline U \setminus U$ exactly when
--   $$p = \varphi_k(x, y) \text{ with } x \in \{i, j+1\} \text{ and } y \in H_U.$$
--
--   _Role:_ identifies the two ends of a section.
-- source:
--   https://github.com/RasmusRahbekOestergaard-New/erdosmath/blob/2653db2e9421baf04ce87840cfd879d31b2b5924/Problem910/Rudin/Continuum/Product.lean#L629-L653

import Mathlib
import Definitions.hex_ae.hex_59.Def_Rudin_Continuum_Product

open Set Metric Topology Fin.CommRing
open Erdos910
open Erdos910.Rudin
open Erdos910.Rudin.Plane
open Erdos910.Rudin.Chains
open Erdos910.Rudin.RudinSeq(Section)
variable (U : Section Q)

theorem Erdos910.Rudin.Plane.frontier_carrier {p : E} : p ∈ closure U.carrier \ U.carrier ↔
    ∃ x y : ℝ, (x = U.i ∨ x = U.j + 1) ∧ y ∈ heights U ∧ p = (stage U.k).φ (x, y) := by sorry
