-- Prove2me | solution 1 for ColomboGeneralK2.Odd.pairedSplitNonnegative_of_base
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T01:47:49.801701+00:00
-- url     : https://prove2.me/submissions/75d98881-d3a7-4da8-86bc-d373fe87e1d8

import Definitions.hex_fa.hex_5d.Def_ColomboGeneralK2_OddOrderedChamber
import Definitions.hex_af.hex_a8.Def_ColomboGeneralK2_OddPairedSplitLimit
import Mathlib.MeasureTheory.Integral.Pi
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Definitions.hex_40.hex_d9.Def_ColomboGeneralK2_OddVolterra
import Theorems.hex_3e.hex_76.Thm_ColomboGeneralK2_Odd_pairedSplitNonnegative_succ

set_option autoImplicit true
open ColomboGeneralK2 ColomboGeneralK2.Odd
open MeasureTheory
open scoped BigOperators Pointwise
noncomputable section
namespace ColomboGeneralK2.Odd
theorem _root_.solution {m base r : Nat}
    {x : Fin (2 * m) → Real}
    (hbase : PairedSplitNonnegative base x) (h : base ≤ r) :
    PairedSplitNonnegative r x := by
  exact Nat.le_induction hbase
    (fun p hp ih ↦ pairedSplitNonnegative_succ (m := m) (p := p) (x := x) ih) r h
end ColomboGeneralK2.Odd
