-- Prove2me | solution 1 for Airr_80HVKY.PermanentCat0Cartier.starTree_poincare_strict_excess
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-11T00:55:54.904883+00:00
-- url     : https://prove2.me/submissions/c78ceabf-3870-49c2-9b57-f4d63bdffb1c

import Definitions.hex_fd.hex_38.Def_PermanentCat0Cartier_80HVKY

open Airr_80HVKY.PermanentCat0Cartier Airr_80HVKY.PermanentCat0Cartier.CommRing Airr_80HVKY PermanentCat0Cartier CommRing

theorem solution (k : Int) (hk : 3 ≤ k) :
    k < 2 * (k - 1) ∧ 2 * (k - 1) < 2 * k := by omega
