-- Prove2me | solution 1 for YM211.two_zone_hybrid_ibp_admissibility
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-08T06:27:59.916118+00:00
-- url     : https://prove2.me/submissions/87dde9a2-6ba9-488f-8d84-83e3b9e6cffa

import Definitions.hex_13.hex_3d.Def_Core_95B96Y

open YM211

theorem solution :
    (3 * 10000 < 2 * 15707) ∧
    (25 * 25 = 625) ∧
    (12 * (8 * 8) = 768) ∧
    (625 < 768) ∧
    (8 * 8 + 25 * 25 = 689) ∧
    (22 * 22 + 25 * 25 = 1109) ∧
    (484 * 987 < 8 * 1109 * 55) :=
  ⟨by decide, rfl, rfl, by decide, rfl, rfl, by decide⟩
