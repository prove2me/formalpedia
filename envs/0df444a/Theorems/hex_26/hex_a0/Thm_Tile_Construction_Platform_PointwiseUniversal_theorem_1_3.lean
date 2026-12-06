-- Prove2me | Theorems.hex_26.hex_a0.Thm_Tile_Construction_Platform_PointwiseUniversal_theorem_1_3
-- name    : Tile.Construction.Platform.PointwiseUniversal.theorem_1_3
-- status  : Proved
-- author  : @FormallyCorrect
-- created : 2026-11-28T15:23:38.817407+00:00
-- url     : https://prove2.me/theorems/26a0b85a-d7e6-5f02-9722-f89b48f0d225
-- title:
--   Theorem 1.3 (corrected): there is a 3D tile set that is pointwise intrinsically universal at temperature 1
-- statement:
--   There is a three-dimensional tile platform $U$ (tile types over string glue labels) that is pointwise intrinsically universal at temperature $1$ for the two-dimensional aTAM systems at temperature $1$ with a finite stable seed (any glue-label universe): for every such system $\mathcal T$ there exist a scale factor, a block representation function from $U$-assemblies to $\mathcal T$-assemblies (reading the target plane as $z=0$ of the block grid) and a seed of $U$ such that $U$ with that seed at temperature $1$ simulates $\mathcal T$ in the sense of Definition 2.4. This is the pointwise form of intrinsic universality (one simulator seed per target; computability of the map from $\mathcal T$ to the seed is the stronger item). The statement is the corrected Theorem 1.3 of the formalization's errata: (i) the target class is the two-dimensional aTAM systems at temperature $1$ (as printed, the class of all 2D systems contains the temperature-2 system of Theorem 1.6, which no 3D temperature-1 system simulates); (ii) every finite seed is allowed (Section 4 treats single-tile seeds); (iii) a 2D target is read in the plane $z=0$ of the 3D block grid, with clean mapping required in the 3D block grid, the stronger of the two readings of Section 2.3.
-- source:
--   P.-E. Meunier, M. J. Patitz, S. M. Summers, G. Theyssier, A. Winslow, D. Woods, Intrinsic universality in tile self-assembly requires cooperation, SODA 2014, DOI 10.1137/1.9781611973402.56; long edition arXiv:1304.1679v2 (https://arxiv.org/abs/1304.1679v2), Theorem 1.3 (p. 4; SODA p. 754) and its proof in Section 4 (pp. 22-40); definitions: Definitions 2.1-2.4 and intrinsic universality, pp. 11-12.

import Definitions.hex_a1.hex_2e.Def_Tile_Simulation_IntrinsicUniversality
import Definitions.hex_76.hex_f7.Def_Tile_Blocks_Embedding
import Definitions.hex_40.hex_cb.Def_Tile_Construction_Encoding_GridLayout
import Definitions.hex_a1.hex_47.Def_Tile_Construction_Platform_Platform_grp
import Definitions.hex_07.hex_19.Def_Tile_Simulation_IntrinsicUniversality_part2
set_option autoImplicit false
set_option relaxedAutoImplicit false

universe u

theorem Tile.Construction.Platform.PointwiseUniversal.theorem_1_3 :
    ∃ U : Tile.Simulation.TilePlatform 3 String,
      Tile.Simulation.PointwiseUniversalAt U 1 Tile.Blocks.SliceEmbedding.plane2In3
        Tile.Simulation.FiniteSeedTemperatureOneATAM.{u} := by sorry
