-- Prove2me | solution 1 for RechtReHigherDegrees.transfer_critical_point_exact
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-10T03:30:42.313828+00:00
-- url     : https://prove2.me/submissions/5b05c2d9-aa89-4c50-af69-7ed84408b636

import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum
import Definitions.hex_76.hex_93.Def_RechtReHigherDegrees_99VSD5

open RechtReHigherDegrees RechtReHigherDegrees.Mat2

theorem solution (n : Int) :
    (n - 1) * (n * (n + 2) - 2 * (3 * n - 2)) + (n - 2) * ((3 * n - 2) - n) = n * (n - 1) * (n - 2) ∧
    (n * (n - 2) + (n * (n + 2) - 2 * (3 * n - 2))) = 2 * (n - 1) * (n - 2) := by
  constructor <;> ring
