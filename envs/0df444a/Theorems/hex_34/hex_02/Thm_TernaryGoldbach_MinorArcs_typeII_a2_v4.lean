-- Prove2me | Theorems.hex_34.hex_02.Thm_TernaryGoldbach_MinorArcs_typeII_a2_v4
-- name    : TernaryGoldbach.MinorArcs.typeII_a2_v4
-- status  : Proved
-- author  : @Barry_Wu
-- created : 2026-12-14T05:54:36.049477+00:00
-- url     : https://prove2.me/theorems/3402a32e-bed2-50a0-8720-e386015aafe6
-- title:
--   a2 v4 bridge-pack node
-- statement:
--   a2 replica using published A2CleanBridgeV2 definition pack.
-- source:
--   calr3/ternary-goldbach

import Mathlib
import Definitions.hex_53.hex_3a.Def_A2CleanBridgeV2
import Theorems.hex_1a.hex_b2.Thm_TernaryGoldbach_MinorArcs_typeII_639_probe_clean
open MeasureTheory
open Real
open scoped BigOperators Classical

namespace TernaryGoldbach.MinorArcs
theorem typeII_a2_v4 {α δ T : ℝ} {a : ℤ} {q : ℕ} (hT : 6e6 ≤ T)
    (h : Approx2 α (T ^ 3) δ a q (Q2 T)) (hq16 : T ^ 3 / U2 T < 16 * (q : ℝ)) :
    ‖Helfgott.typeII (α : AddCircle (1 : ℝ)) (T ^ 3) (U2 T) (V2 T)‖ ≤
      1.413 * (Real.log T * √(Real.log T)) * (T ^ 2 * √T) := by sorry
end TernaryGoldbach.MinorArcs
