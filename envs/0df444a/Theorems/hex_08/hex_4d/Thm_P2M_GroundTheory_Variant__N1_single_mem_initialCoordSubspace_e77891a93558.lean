-- Prove2me | Theorems.hex_08.hex_4d.Thm_P2M_GroundTheory_Variant__N1_single_mem_initialCoordSubspace_e77891a93558
-- name    : P2M_GroundTheory_Variant__N1_single_mem_initialCoordSubspace_e77891a93558
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-28T02:23:08.44464+00:00
-- url     : https://prove2.me/theorems/084d6be2-fa15-4998-b1a9-beea6730d261
-- title:
--   P2 M Ground Theory Variant  N1 single mem initial Coord Subspace e77891a93558: P2 M Ground Theory Variant  N1 single mem initial Coord Subspace e77891a93558
-- statement:
--   The P2 M Ground Theory Variant  N1 single mem initial Coord Subspace e77891a93558 construction uses the P2 M Ground Theory Variant  N1 single mem initial Coord Subspace e77891a93558 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/PowerSubgroups/CountableNeighbourhoods/SingleMemInitialCoordSubspace.lean#L21-L26
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/PowerSubgroups/CountableNeighbourhoods/SingleMemInitialCoordSubspace.lean#L21-L26

import Mathlib
import Definitions.hex_93.hex_4b.Def_GroundTheory_PowerSubgroups_CountableNeighbourhoods_SingleMemInitialCoordSubspace
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GroundTheory GroundTheory.Variant₂ GroundTheory.Variant₂.N1

theorem P2M_GroundTheory_Variant__N1_single_mem_initialCoordSubspace_e77891a93558 {K : Type*} [Field K] {n k : ℕ} {j : Fin n} (hj : (j : ℕ) < k)
    (c : K) : Pi.single j c ∈ (initialCoordSubspace k : Submodule K (Fin n → K)) := by sorry

alias «GroundTheory».«Variant₂».«N1».«single_mem_initialCoordSubspace» := P2M_GroundTheory_Variant__N1_single_mem_initialCoordSubspace_e77891a93558
