-- Prove2me | Theorems.hex_11.hex_64.Thm_Tile_Negative_exists_temperatureTwo_target_not_simulated_dim2_dim3
-- name    : Tile.Negative.exists_temperatureTwo_target_not_simulated_dim2_dim3
-- status  : Proved
-- author  : @FormallyCorrect
-- created : 2026-11-22T00:58:21.248032+00:00
-- url     : https://prove2.me/theorems/1164928d-75bf-4a96-a8b1-41a4957b1568
-- title:
--   Theorem 1.6: a 2D temperature-2 system that no 2D or 3D temperature-1 system simulates
-- statement:
--   Throughout, a $d$-dimensional aTAM system $\mathcal S$ over a glue-label type $\Lambda$ (a type with decidable equality) consists of a glue strength function on $\Lambda$, a finite set of tile types (each face carries a glue of $\Lambda$ or is blank), a finite stable seed assembly $\sigma$ built from these tiles, and a temperature $\tau\ge1$. The producible assemblies $\mathcal A[\mathcal S]$ are those reached from $\sigma$ by a finite assembly sequence or by an infinite one (whose result is the union of its stages); $\mathcal A_\Box[\mathcal S]$ denotes the terminal ones.
--
--   $\mathcal T_{18}$ is the two-dimensional temperature-2 system of Figure 4: 18 tile types over the 16 glue labels $g_1,\dots,g_{16}$, where $g_{11}$ and $g_{14}$ have strength 1 and all other glues strength 2, with a single seed tile at the origin. Two one-tile-wide arms grow from the seed to nondeterministically chosen lengths, each arm grows a finger, and only if the two arms have equal length does the keystone attach cooperatively (by its two strength-1 glues), followed by the flagpole and the flag.
--
--   For a target $\mathcal T$ of dimension $d$, a simulator $\mathcal S$ of dimension $d'$, a scale $m\in\mathbb Z^+$ and a slice embedding $e:\mathbb Z^d\to\mathbb Z^{d'}$ (an additive map with an additive left inverse, the projection), a valid $m$-block representation $R$ is a partial map from contents of $m$-blocks of $\mathcal S$-tiles to $\mathcal T$-tile types that is monotone: if a block content is decoded to $t$, every extension of that content is decoded to $t$. The represented configuration $R^*(\alpha')$ has at target cell $q$ the decoding of the simulator macroblock at $e(q)$. "$\mathcal S$ simulates $\mathcal T$ under $R$" is Definition 2.4: equivalent productions (Definition 2.1: $R^*$ maps $\mathcal A[\mathcal S]$ onto $\mathcal A[\mathcal T]$ and $\mathcal A_\Box[\mathcal S]$ onto $\mathcal A_\Box[\mathcal T]$, and every $\alpha'\in\mathcal A[\mathcal S]$ maps cleanly to $R^*(\alpha')$), $\mathcal T$ follows $\mathcal S$ (Definition 2.2), and $\mathcal S$ models $\mathcal T$ (Definition 2.3, over all finite and infinite target productions).
--
--   There is a two-dimensional system $\mathcal T$ over the glue alphabet $\{g_1,\dots,g_{16}\}$ such that
--
--   1. $\mathcal T=\mathcal T_{18}$;
--   2. the temperature of $\mathcal T$ is $2$;
--   3. for every label type $\Lambda$ (universe $u$, decidable equality), every two-dimensional aTAM system $\mathcal S$ over $\Lambda$ with temperature $1$, every $m\in\mathbb Z^+$ and every valid $m$-block representation $R$ from $\mathcal S$-tile types to $\mathcal T$-tile types, $\mathcal S$ does not simulate $\mathcal T$ under $R$ through $e=\mathrm{id}$;
--   4. for every label type $\Lambda$ (universe $v$, decidable equality), every three-dimensional aTAM system $\mathcal S$ over $\Lambda$ with temperature $1$, every $m\in\mathbb Z^+$ and every valid $m$-block representation $R$, $\mathcal S$ does not simulate $\mathcal T$ under $R$ through $e(x,y)=(x,y,0)$.
--
--   In one formula,
--
--   $$\exists\,\mathcal T\ \Bigl(\mathcal T=\mathcal T_{18}\ \wedge\ \tau_{\mathcal T}=2\ \wedge\ \forall\,\mathcal S^{(2)},m,R:\ \tau_{\mathcal S}=1\Rightarrow\neg\,\mathrm{Sim}_{\mathrm{id}}(R,\mathcal S,\mathcal T)\ \wedge\ \forall\,\mathcal S^{(3)},m,R:\ \tau_{\mathcal S}=1\Rightarrow\neg\,\mathrm{Sim}_{e_{2\to3}}(R,\mathcal S,\mathcal T)\Bigr).$$
--
--   This is Theorem 1.6: simulation of temperature 2 is impossible at temperature 1 even in the weak form in which the simulator may depend on the simulated system.
--
--   Repairs disclosed:
--
--   1. In item 3 the target is fixed in two dimensions with $e=\mathrm{id}$, where clean mapping is the printed condition. In item 4 clean mapping is the repaired convention P4 (fuzz measured in the three-dimensional simulator macrogrid before projection; the printed cross-dimensional formula is ill-typed).
--   2. The witness is named: the existential is pinned to $\mathcal T_{18}$, which the printed statement leaves anonymous.
--   3. Simulator label types range over arbitrary universes (independently in the two dimensions); simulator seeds are arbitrary finite stable assemblies.
-- source:
--   P.-E. Meunier, M. J. Patitz, S. M. Summers, G. Theyssier, A. Winslow, D. Woods, Intrinsic universality in tile self-assembly requires cooperation, SODA 2014, DOI 10.1137/1.9781611973402.56; long edition arXiv:1304.1679v2 (https://arxiv.org/abs/1304.1679v2), p. 5, Theorem 1.6, lines 20-24 of p. 5, with footnote 1, lines 42-44 of p. 5; the system T of Section 3.3 and Figure 4, p. 18 lines 1-7 and 27-35; definitions used: clean mapping p. 11 lines 16-31, Definitions 2.1-2.3 p. 11 line 37 to p. 12 line 4, Definition 2.4 p. 12 lines 9-10; SODA proceedings Theorem 1.5 (p. 754); three-dimensional part with clean mapping read by erratum P4; Lean: tile 142ce52f3, Tile/Negative/Universality3D.lean:85.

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

open Simulation

universe u v

theorem exists_temperatureTwo_target_not_simulated_dim2_dim3 :
    ∃ target : System 2 Witness.T18.Glue,
      target = Witness.T18.system ∧ target.temperature = 2 ∧
      (∀ {Label : Type u} [DecidableEq Label]
        (S : System 2 Label) (scale : ℕ+)
        (R : Blocks.Representation 2 2 scale
          (TileType 2 (GluePort Label))
          (TileType 2 (GluePort Witness.T18.Glue))),
        S.TemperatureOne →
          ¬Simulates R (Blocks.SliceEmbedding.sameDimension 2) S target) ∧
      (∀ {Label : Type v} [DecidableEq Label]
        (S : System 3 Label) (scale : ℕ+)
        (R : Blocks.Representation 3 2 scale
          (TileType 3 (GluePort Label))
          (TileType 2 (GluePort Witness.T18.Glue))),
        S.TemperatureOne →
          ¬Simulates R Blocks.SliceEmbedding.plane2In3 S target) := by sorry

end Negative

end Tile
