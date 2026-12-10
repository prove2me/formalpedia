-- Prove2me | solution 1 for YmBhanotCreutz.total_certificate_counts
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-10T02:46:14.498218+00:00
-- url     : https://prove2.me/submissions/e590d2c3-1d47-4975-8666-7b2b8d1b3c45

import Definitions.hex_3e.hex_7b.Def_BhanotCreutzCerts_8FMVFC

open YmBhanotCreutz

theorem solution :
    allStrips.length = 8 ∧
    allVariational.length = 16 ∧
    allStrips.length + allVariational.length = 24 := by
  decide
