-- Prove2me | solution 1 for Airr_805S20.all_24_tek_benchmarks_certified
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-09T09:39:43.667414+00:00
-- url     : https://prove2.me/submissions/efa6e12b-8e96-4606-97c7-d88eeb089374

import Definitions.hex_ff.hex_2f.Def_TekBoundsCerts_805S20
import Theorems.hex_1c.hex_93.Thm_Airr_805S20_table1_2d_tek_exact_certified
import Theorems.hex_ed.hex_0e.Thm_Airr_805S20_table2_3d4d_tek_enclosures_certified
import Theorems.hex_c2.hex_17.Thm_Airr_805S20_table3_bakry_emery_tek_certified
import Theorems.hex_e4.hex_58.Thm_Airr_805S20_tek_combinatorics_verified

open Airr_805S20

theorem solution :
    tekCombinatoricsCheck = true /\ allT1Ok = true /\ allT2Ok = true /\ allT3Ok = true :=
  ⟨tek_combinatorics_verified,
   table1_2d_tek_exact_certified,
   table2_3d4d_tek_enclosures_certified,
   table3_bakry_emery_tek_certified⟩
