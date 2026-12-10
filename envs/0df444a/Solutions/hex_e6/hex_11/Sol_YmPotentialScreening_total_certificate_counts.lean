-- Prove2me | solution 1 for YmPotentialScreening.total_certificate_counts
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-10T04:32:43.624199+00:00
-- url     : https://prove2.me/submissions/49f8ad85-152e-4620-aa84-ae62a25d2430

import Definitions.hex_44.hex_48.Def_PotentialScreeningCerts_9HD9T9

open YmPotentialScreening

theorem solution :
    allCerts.length = 18 ∧
    (allCerts.filter (fun r => r.d = 3)).length = 9 ∧
    (allCerts.filter (fun r => r.d = 4)).length = 9 := by
  decide
