-- Prove2me | solution 1 for StoutSmearedQcdCerts.all_stout_smeared_qcd_certificates_ok
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-09T01:51:00.712985+00:00
-- url     : https://prove2.me/submissions/1036e7ab-b229-47b1-abd5-42ae34488b6b

import Definitions.hex_92.hex_2c.Def_StoutSmearedQcdCerts_84KR0J
import Theorems.hex_8e.hex_ff.Thm_StoutSmearedQcdCerts_be4d_stout_ok
import Theorems.hex_14.hex_27.Thm_StoutSmearedQcdCerts_diffeo_4d_stout_ok
import Theorems.hex_6e.hex_7e.Thm_StoutSmearedQcdCerts_single_plaquette_stout_ok
import Theorems.hex_91.hex_0f.Thm_StoutSmearedQcdCerts_stout_combinatorics_ok

open StoutSmearedQcdCerts

theorem solution :
    check_4d_diffeo_stout = true ∧
    check_single_plaquette_stout = true ∧
    check_4d_bakry_emery_stout = true ∧
    check_stout_combinatorics = true := by
  exact ⟨diffeo_4d_stout_ok, single_plaquette_stout_ok, be4d_stout_ok, stout_combinatorics_ok⟩
