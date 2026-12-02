-- Prove2me | solution 1 for SquareMaximality.Dual.HalfPlaneTwoForestResistanceBound.toHalfPlaneResistanceBound
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-12-02T13:26:17.823559+00:00
-- url     : https://prove2.me/submissions/e531238d-93fe-4086-840c-dfcc52cd918b

import Definitions.hex_c2.hex_17.Def_SquareMaximality_Dual_TappResistance
import Definitions.hex_75.hex_bf.Def_SquareMaximality_Boundary_TraceWalks
import Definitions.hex_4f.hex_45.Def_SquareMaximality_Dual_TappSeries
import Theorems.hex_35.hex_f5.Thm_SquareMaximality_Dual_wordsPrefixMultiplier_eq_two_add_twoForestResistance

set_option autoImplicit true
set_option autoImplicit false
open SquareMaximality
open SquareMaximality.Dual
open scoped BigOperators
namespace SquareMaximality.Dual
namespace HalfPlaneTwoForestResistanceBound
theorem _root_.solution
    {κ : ℝ} (h : HalfPlaneTwoForestResistanceBound κ) :
    HalfPlaneResistanceBound κ := by
  intro V _ G coord k hk z hLattice hsquare hcoord
  have htwo := h G coord k hk z hLattice hsquare hcoord
  rw [wordsPrefixResistance,
    wordsPrefixMultiplier_eq_two_add_twoForestResistance
      G coord k hk z hLattice hsquare hcoord]
  linarith
end HalfPlaneTwoForestResistanceBound
end SquareMaximality.Dual
