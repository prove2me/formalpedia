-- Prove2me | Theorems.hex_31.hex_0f.Thm_Tile_Negative_not_simulates_T18_of_temperatureOne
-- name    : Tile.Negative.not_simulates_T18_of_temperatureOne
-- status  : Proved
-- author  : @FormallyCorrect
-- created : 2026-11-22T00:58:27.582593+00:00
-- url     : https://prove2.me/theorems/310fd3ee-174b-4c05-bb0b-98d0eb30d1ec
-- title:
--   No two-dimensional temperature-1 system simulates $\mathcal T_{18}$ (2D half of Theorem 1.6)
-- statement:
--   Throughout, a $d$-dimensional aTAM system $\mathcal S$ over a glue-label type $\Lambda$ (a type with decidable equality) consists of a glue strength function on $\Lambda$, a finite set of tile types (each face carries a glue of $\Lambda$ or is blank), a finite stable seed assembly $\sigma$ built from these tiles, and a temperature $\tau\ge1$. The producible assemblies $\mathcal A[\mathcal S]$ are those reached from $\sigma$ by a finite assembly sequence or by an infinite one (whose result is the union of its stages); $\mathcal A_\Box[\mathcal S]$ denotes the terminal ones.
--
--   $\mathcal T_{18}$ is the two-dimensional temperature-2 system of Figure 4: 18 tile types over the 16 glue labels $g_1,\dots,g_{16}$, where $g_{11}$ and $g_{14}$ have strength 1 and all other glues strength 2, with a single seed tile at the origin. Two one-tile-wide arms grow from the seed to nondeterministically chosen lengths, each arm grows a finger, and only if the two arms have equal length does the keystone attach cooperatively (by its two strength-1 glues), followed by the flagpole and the flag.
--
--   For a target $\mathcal T$ of dimension $d$, a simulator $\mathcal S$ of dimension $d'$, a scale $m\in\mathbb Z^+$ and a slice embedding $e:\mathbb Z^d\to\mathbb Z^{d'}$ (an additive map with an additive left inverse, the projection), a valid $m$-block representation $R$ is a partial map from contents of $m$-blocks of $\mathcal S$-tiles to $\mathcal T$-tile types that is monotone: if a block content is decoded to $t$, every extension of that content is decoded to $t$. The represented configuration $R^*(\alpha')$ has at target cell $q$ the decoding of the simulator macroblock at $e(q)$. "$\mathcal S$ simulates $\mathcal T$ under $R$" is Definition 2.4: equivalent productions (Definition 2.1: $R^*$ maps $\mathcal A[\mathcal S]$ onto $\mathcal A[\mathcal T]$ and $\mathcal A_\Box[\mathcal S]$ onto $\mathcal A_\Box[\mathcal T]$, and every $\alpha'\in\mathcal A[\mathcal S]$ maps cleanly to $R^*(\alpha')$), $\mathcal T$ follows $\mathcal S$ (Definition 2.2), and $\mathcal S$ models $\mathcal T$ (Definition 2.3, over all finite and infinite target productions). In this two-dimensional setting $e=\mathrm{id}$ and clean mapping is the printed condition: either every occupied $m$-block of $\alpha'$ is the origin block, or every occupied macroblock equals or is face-adjacent to a macroblock decoded to a tile of $R^*(\alpha')$ (no diagonal fuzz).
--
--   Let $\Lambda$ be a label type with decidable equality, $\mathcal S$ a two-dimensional aTAM system over $\Lambda$ with temperature $1$, $m\in\mathbb Z^+$, and $R$ any valid $m$-block representation from $\mathcal S$-tile types to $\mathcal T_{18}$-tile types. Then
--
--   $$\neg\bigl(\mathcal S\ \text{simulates}\ \mathcal T_{18}\ \text{under}\ R\ \text{through}\ e=\mathrm{id}\bigr).$$
--
--   This is the two-dimensional half of Theorem 1.6 and the geometric core of Theorem 1.1: Theorems 1.1 and 1.5 for two-dimensional tile sets follow from it because $\mathcal T_{18}$ belongs to the target classes concerned.
--
--   **Formalization Note** The glue-label type $\Lambda$ may lie in any universe and need not be finite; the simulator's seed is an arbitrary finite stable assembly. Simulation is the full Definition 2.4, with finite and infinite assembly sequences in both systems.
-- source:
--   P.-E. Meunier, M. J. Patitz, S. M. Summers, G. Theyssier, A. Winslow, D. Woods, Intrinsic universality in tile self-assembly requires cooperation, SODA 2014, DOI 10.1137/1.9781611973402.56; long edition arXiv:1304.1679v2 (https://arxiv.org/abs/1304.1679v2), p. 5, Theorem 1.6 (two-dimensional simulators), lines 20-24 of p. 5, with footnote 1, lines 42-44 of p. 5; the proof of Theorem 1.1 in Section 3; the system T of Section 3.3 and Figure 4, p. 18 lines 1-7 and 27-35; definitions used: clean mapping p. 11 lines 16-31, Definitions 2.1-2.3 p. 11 line 37 to p. 12 line 4, Definition 2.4 p. 12 lines 9-10; SODA proceedings Theorem 1.5 (p. 754); Lean: tile 142ce52f3, Tile/Negative/Capstone2D.lean:148.

import Mathlib.Data.Nat.Basic
import Mathlib.Algebra.Group.Basic
import Mathlib.Algebra.Group.Int.Defs
import Mathlib.Algebra.Group.Pi.Basic
import Mathlib.Algebra.Notation.Pi.Basic
import Mathlib.Data.Fintype.OfMap
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Option.Basic
import Mathlib.Data.Set.Basic
import Mathlib.Data.Set.Insert
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Logic.Relation
import Mathlib.Algebra.BigOperators.Group.Finset.Defs
import Mathlib.Data.Finset.Basic
import Mathlib.Data.Set.Finite.Basic
import Definitions.hex_ec.hex_18.Def_Tile_Simulation_Dynamics
import Definitions.hex_55.hex_90.Def_Tile_Witness_T18_Table
set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace Tile

namespace Negative

open ATAM

open Witness.T18

theorem not_simulates_T18_of_temperatureOne
    {Label : Type*} [DecidableEq Label]
    (S : System 2 Label) (scale : ℕ+)
    (R : Blocks.Representation 2 2 scale
      (TileType 2 (GluePort Label))
      (TileType 2 (GluePort Glue)))
    (htemperature : S.TemperatureOne) :
    ¬Tile.Simulation.Simulates R (Blocks.SliceEmbedding.sameDimension 2) S
      Witness.T18.system := by sorry

end Negative

end Tile
