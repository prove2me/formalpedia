-- Prove2me | solution 1 for AMRangeAvoid.Characterization.theorem_3_3
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-28T07:15:24.78246+00:00
-- url     : https://prove2.me/submissions/439cfdcb-68fd-4c61-8345-ea2a16cf45c9

import Theorems.hex_10.hex_72.Thm_AMRangeAvoid_Characterization_Aux_sslbVerifier_efficient
import Theorems.hex_b8.hex_10.Thm_AMRangeAvoid_Characterization_Aux_sslb_completeness
import Theorems.hex_24.hex_df.Thm_AMRangeAvoid_Characterization_Aux_sslb_soundness

open AMRangeAvoid.Characterization

theorem solution : WitnessesAM SSLB sslbVerifier :=
  ⟨Aux.sslbVerifier_efficient, Aux.sslb_completeness, Aux.sslb_soundness⟩
