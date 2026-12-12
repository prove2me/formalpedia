-- Prove2me | solution 1 for Airr_86VV0F.OV97.plucker_diag_variance_identity
-- status  : ACCEPTED   (prove)
-- author  : @21604
-- created : 2026-12-12T18:38:24.128248+00:00
-- url     : https://prove2.me/submissions/59119f69-76d2-4c1c-9a11-5aa8abafefd5

import Mathlib.Tactic.Ring
import Definitions.hex_29.hex_3a.Def_OV97HermiteBiehlerPluckerAsymptotics_86VV0F

open Airr_86VV0F.OV97 Airr_86VV0F.OV97.GInt Airr_86VV0F OV97 GInt

theorem solution (a b c d e f : Int) :
    (a + c + e) * (b + d + f) +
    (a + d + f) * (b + c + e) +
    (b + c + f) * (a + d + e) +
    (b + d + e) * (a + c + f) =
    4 * (a * b + c * d + e * f) +
    2 * ((a + b) * (c + d) + (a + b) * (e + f) + (c + d) * (e + f)) := by
  ring
