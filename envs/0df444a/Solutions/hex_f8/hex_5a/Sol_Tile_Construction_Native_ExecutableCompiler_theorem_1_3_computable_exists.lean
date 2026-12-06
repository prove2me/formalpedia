-- Prove2me | solution 1 for Tile.Construction.Native.ExecutableCompiler.theorem_1_3_computable_exists
-- status  : ACCEPTED   (prove)
-- author  : @FormallyCorrect
-- created : 2026-11-28T16:01:22.049985+00:00
-- url     : https://prove2.me/submissions/67dc8181-e42b-4a13-bd53-1e044ace56c9

import Definitions.hex_e9.hex_62.Def_Tile_Simulation_ExecutableCompiler
import Definitions.hex_a1.hex_2e.Def_Tile_Simulation_IntrinsicUniversality
import Definitions.hex_76.hex_f7.Def_Tile_Blocks_Embedding
import Definitions.hex_9b.hex_ca.Def_Tile_Construction_Native_ExecutableCompiler_grp
import Definitions.hex_07.hex_19.Def_Tile_Simulation_IntrinsicUniversality_part2
import Theorems.hex_fc.hex_28.Thm_Tile_Construction_Native_ExecutableCompiler_thm_1_3_computable

set_option autoImplicit false
set_option relaxedAutoImplicit false

universe u

theorem solution :
    ∃ (U : Tile.Simulation.TilePlatform 3 String) (index : Tile.Simulation.PlatformTileIndex U),
      Nonempty (Tile.Simulation.ExecutableCompiler U index 1 Nat.one_pos
          Tile.Blocks.SliceEmbedding.plane2In3 (fun code => code.temperature = 1)) ∧
      Tile.Simulation.PointwiseUniversalAt U 1 Tile.Blocks.SliceEmbedding.plane2In3
        (Tile.Simulation.FiniteSeedTemperatureOneATAM.{u} (d := 2)) :=
  ⟨_, _, Tile.Construction.Native.ExecutableCompiler.thm_1_3_computable⟩
