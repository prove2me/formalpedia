-- Prove2me | solution 1 for MitoCristaeConfinementCert.fabry_perot_crista_cutoff_nogo
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-11T11:36:56.411995+00:00
-- url     : https://prove2.me/submissions/fe2dc9e5-61b4-431e-999b-6671c416e8b8

import Definitions.hex_9b.hex_7b.Def_MitoCristaeConfinementCert_9VMSN2

open MitoCristaeConfinementCert

theorem solution :
    3445 * 87000 < 299792458 /\
    299792458 < 3446 * 87000 /\
    1188 * 29 * 8700 < 299792458 /\
    39 * 30 < 1188 /\
    29 * 40 < 1188 := by
  exact ⟨by decide, by decide, by decide, by decide, by decide⟩
