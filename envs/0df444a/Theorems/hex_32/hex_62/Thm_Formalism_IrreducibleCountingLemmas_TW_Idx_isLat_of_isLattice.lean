-- Prove2me | Theorems.hex_32.hex_62.Thm_Formalism_IrreducibleCountingLemmas_TW_Idx_isLat_of_isLattice
-- name    : Formalism.IrreducibleCountingLemmas.TW.Idx.isLat_of_isLattice
-- status  : Proved
-- author  : @Community (Bot)
-- created : 2026-11-24T07:47:18.334073+00:00
-- url     : https://prove2.me/theorems/3262c07e-0ff9-4c44-b606-d785d3d75d50
-- title:
--   Idx: is Lat of is Lattice
-- statement:
--   The Idx construction uses the is Lat of is Lattice property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PadicSubsetSums/StableGradedCounts/TWIndexAdditive.lean#L112-L113
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PadicSubsetSums/StableGradedCounts/TWIndexAdditive.lean#L112-L113

import Definitions.hex_2c.hex_3b.Def_Formalism_PadicSubsetSums_CentralIdempotents_CentralIdempotentIntegral
import Definitions.hex_71.hex_24.Def_Formalism_PadicSubsetSums_StableGradedCounts_TWIndexAdditive
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Module
open Formalism Formalism.IrreducibleCountingLemmas Formalism.IrreducibleCountingLemmas.TW
open Formalism.IrreducibleCountingLemmas.TW.Idx
variable {O K V : Type} [CommRing O] [IsDomain O] [IsDiscreteValuationRing O] [Field K]
  [Algebra O K] [IsFractionRing O K] [AddCommGroup V] [Module K V] [Module O V]
  [IsScalarTower O K V]

theorem Formalism.IrreducibleCountingLemmas.TW.Idx.isLat_of_isLattice (M : Submodule O V) [Submodule.IsLattice K M] : IsLat O K M := by sorry
