-- Prove2me | Theorems.hex_37.hex_bf.Thm_P2M_GlobalTheory_VolBr_Pair_unitAt_pow__07a2deca884e
-- name    : P2M_GlobalTheory_VolBr_Pair_unitAt_pow__07a2deca884e
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-04T18:50:36.22138+00:00
-- url     : https://prove2.me/theorems/37bf458b-c646-50c7-9894-4de6fdf5832c
-- title:
--   P2 M Global Theory Vol Br Pair unit At pow  07a2deca884e: P2 M Global Theory Vol Br Pair unit At pow  07a2deca884e
-- statement:
--   The P2 M Global Theory Vol Br Pair unit At pow  07a2deca884e construction uses the P2 M Global Theory Vol Br Pair unit At pow  07a2deca884e property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/RepresentsHermitianLineBundlePow.lean#L22-L25
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/RepresentsHermitianLineBundlePow.lean#L22-L25

import Mathlib
import Definitions.hex_69.hex_f8.Def_Development_AbelianVarietyTheory_Definitions_Divisors_CharZeroFunctionField
import Definitions.hex_10.hex_a2.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__SmallSecTensTriv_0eb743cfefdcebfb
import Definitions.hex_a6.hex_a0.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__VolGe_c283be8826040447
import Definitions.hex_9c.hex_a9.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__EqOfIsometricTrivShift_3fe2b75811f752db
import Definitions.hex_dd.hex_e0.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__ExistsAlgClosedBaseChange_f3cff642965d7767
import Definitions.hex_65.hex_08.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_RepresentsHermitianLineBundlePow
import Theorems.hex_e9.hex_d1.Thm_P2M_GlobalTheory_flat_spanBaseChange_inf_subspace__a8d93c9fa254
import Theorems.hex_c1.hex_48.Thm_P2M_GlobalTheory_invertible_sheaves_and_modules__69adcfd085e9
import Theorems.hex_e7.hex_d0.Thm_P2M_UpperTheory_Reformulated_B_Qe3b_measurePreserving_swapPi__572dad87e320

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory AlgebraicGeometry TopologicalSpace Filter Topology
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open GlobalTheory GlobalTheory.ArInt GlobalTheory.CxPts GlobalTheory.Cartier GlobalTheory.VolBr
open GlobalTheory GlobalTheory.VolBr GlobalTheory.VolBr.Pair
variable {k : Type} [CommRing k] {X : Scheme.{0}} [IsIntegral X] {p : X ⟶ Sp k}

theorem P2M_GlobalTheory_VolBr_Pair_unitAt_pow__07a2deca884e {x : X} {f : X.functionField} (h : UnitAt x f) (n : ℕ) : UnitAt x (f ^ n) := by sorry

alias «GlobalTheory».«VolBr».«Pair».«unitAt_pow'» := P2M_GlobalTheory_VolBr_Pair_unitAt_pow__07a2deca884e
