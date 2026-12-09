-- Prove2me | solution 1 for Airr_9T9RWK.all_24_anisotropic_ym_benchmarks_certified
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-09T05:06:15.489758+00:00
-- url     : https://prove2.me/submissions/0a3d0d39-2fb0-47bf-8de0-4e5f17618857

import Definitions.hex_4b.hex_b3.Def_AnisotropicYMCerts_9T9RWK
import Theorems.hex_48.hex_55.Thm_Airr_9T9RWK_aniso_geometry_identities_verified
import Theorems.hex_d7.hex_fa.Thm_Airr_9T9RWK_table1_strict_hierarchy_certified
import Theorems.hex_80.hex_03.Thm_Airr_9T9RWK_table2_anisotropic_enclosures_certified
import Theorems.hex_7e.hex_12.Thm_Airr_9T9RWK_table3_bakry_and_tension_ub_certified

open Airr_9T9RWK

theorem solution :
    anisoGeometryCheck = true /\ allT1Ok = true /\ allT2Ok = true /\ allT3Ok = true :=
  ⟨aniso_geometry_identities_verified,
   table1_strict_hierarchy_certified,
   table2_anisotropic_enclosures_certified,
   table3_bakry_and_tension_ub_certified⟩
