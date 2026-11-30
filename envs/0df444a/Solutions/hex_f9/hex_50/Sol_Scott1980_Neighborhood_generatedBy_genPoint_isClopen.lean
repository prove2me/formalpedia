-- Prove2me | solution 1 for Scott1980.Neighborhood.generatedBy_genPoint_isClopen
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T01:25:34.517819+00:00
-- url     : https://prove2.me/submissions/8f8ae12d-18b6-4349-a6e8-df142f7b5da8

import Definitions.hex_b6.hex_c6.Def_Scott1980_Neighborhood_Exercise813b
import Mathlib.Topology.Constructions
import Mathlib.Topology.Compactness.Compact
import Mathlib.Topology.Clopen
import Definitions.hex_c2.hex_c6.Def_Scott1980_Neighborhood_Exercise813c
import Theorems.hex_29.hex_ad.Thm_Scott1980_Neighborhood_isClopen_genPoint

set_option autoImplicit true
open Scott1980 Scott1980.Neighborhood
namespace Scott1980.Neighborhood
theorem _root_.solution {Y : Set (ℕ → Bool)} (h : GeneratedBy genPoint Y) :
    IsClopen Y := by
  induction h with
  | of i => exact isClopen_genPoint i
  | univ => exact isClopen_univ
  | inter _ _ ih1 ih2 => exact ih1.inter ih2
  | union _ _ ih1 ih2 => exact ih1.union ih2
  | compl _ ih => exact ih.compl
end Scott1980.Neighborhood
