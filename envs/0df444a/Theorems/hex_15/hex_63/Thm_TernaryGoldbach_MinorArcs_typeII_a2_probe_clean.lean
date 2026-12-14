-- Prove2me | Theorems.hex_15.hex_63.Thm_TernaryGoldbach_MinorArcs_typeII_a2_probe_clean
-- name    : TernaryGoldbach.MinorArcs.typeII_a2_probe_clean
-- status  : Open
-- author  : @Barry_Wu
-- created : 2026-12-14T05:23:24.532679+00:00
-- url     : https://prove2.me/theorems/1563c341-c3ad-58bc-8a0b-c5568868a894
-- title:
--   a2 clean-preamble replica
-- statement:
--   Clean-preamble replica of TernaryGoldbach.MinorArcs.typeII_a2_book; Helfgott.typeII inlined to avoid definition-pack conflict.
-- source:
--   calr3/ternary-goldbach

import Mathlib
import Definitions.hex_d8.hex_f2.Def_Helfgott_ArcCounting
import Definitions.hex_ef.hex_bb.Def_Helfgott_WeightedCounting
import Definitions.hex_7a.hex_59.Def_Helfgott_MinorTotalNumerics
import Definitions.hex_34.hex_d8.Def_TG16_SecondNumerics
open MeasureTheory
open Real
open scoped BigOperators Classical
namespace Helfgott
noncomputable def typeII (α : AddCircle (1 : ℝ)) (x : ℝ) (U V : ℕ) : ℂ :=
  ∑ m ∈ Finset.Icc 1 ⌊x⌋₊,
    (if Odd m then
      (∑ d ∈ m.divisors.filter (U < ·), ((ArithmeticFunction.moebius d : ℝ) : ℂ)) *
        expSum (fun n => if Odd n ∧ V < n then
          (((ArithmeticFunction.vonMangoldt n : ℝ) : ℂ) *
            ((etaTwo (((m * n : ℕ) : ℝ) / x) : ℝ) : ℂ)) else 0)
          ((m : ℕ) • α)
    else 0)
end Helfgott

namespace TernaryGoldbach.MinorArcs
theorem typeII_a2_probe_clean {α δ T : ℝ} {a : ℤ} {q : ℕ} (hT : 6e6 ≤ T)
    (h : Approx2 α (T ^ 3) δ a q (Q2 T)) (hq16 : T ^ 3 / U2 T < 16 * (q : ℝ)) :
    ‖Helfgott.typeII (α : AddCircle (1 : ℝ)) (T ^ 3) (U2 T) (V2 T)‖ ≤
      1.413 * (Real.log T * √(Real.log T)) * (T ^ 2 * √T) := by sorry
end TernaryGoldbach.MinorArcs
