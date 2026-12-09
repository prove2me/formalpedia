-- Prove2me | solution 1 for Airr_91FTG7.all_24_ymh_benchmarks_certified
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-09T05:46:02.029813+00:00
-- url     : https://prove2.me/submissions/c11cfa49-7644-41f2-95bb-d6b791bbd6fe

import Definitions.hex_89.hex_97.Def_HiggsFradkinShenkerCerts_91FTG7
import Theorems.hex_23.hex_35.Thm_Airr_91FTG7_table1_string_breaking_certified
import Theorems.hex_68.hex_1e.Thm_Airr_91FTG7_table2_mass_gap_and_bakry_emery_certified
import Theorems.hex_b8.hex_4b.Thm_Airr_91FTG7_table3_free_energy_enclosures_certified
import Theorems.hex_8e.hex_8d.Thm_Airr_91FTG7_ymh_scaling_identities_verified

open Airr_91FTG7

theorem solution :
    ymhScalingCheck = true /\ allT1Ok = true /\ allT2Ok = true /\ allT3Ok = true :=
  ⟨ymh_scaling_identities_verified,
   table1_string_breaking_certified,
   table2_mass_gap_and_bakry_emery_certified,
   table3_free_energy_enclosures_certified⟩
