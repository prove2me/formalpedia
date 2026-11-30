-- Prove2me | solution 1 for D1Bound5.PairLightPrepared46.left_checked
-- status  : ACCEPTED   (prove)
-- author  : @tp
-- created : 2026-10-24T02:37:36.092835+00:00
-- url     : https://prove2.me/submissions/dd678175-439d-40b2-b2c5-1ef8774123e3

import Init
import Mathlib.Algebra.Order.Ring.Abs
import Mathlib.Algebra.QuadraticAlgebra.Basic
import Mathlib.Algebra.Ring.Basic
import Mathlib.Algebra.Ring.Equiv
import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.Complex.Norm
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Prod
import Mathlib.Data.Int.GCD
import Mathlib.Data.Int.Interval
import Mathlib.Data.Int.Sqrt
import Mathlib.Data.List.Basic
import Mathlib.Data.ZMod.Basic
import Mathlib.LinearAlgebra.Dimension.Free
import Mathlib.NumberTheory.NumberField.InfinitePlace.TotallyRealComplex
import Mathlib.NumberTheory.NumberField.Norm
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring
import Definitions.hex_ae.hex_c7.Def_D1Bound5_Coordinates_Definitions
import Definitions.hex_9a.hex_15.Def_D1Bound5_PairBipartiteCheck_Definitions
import Definitions.hex_d9.hex_3b.Def_D1Bound5_PairCachedResidues_Definitions
import Definitions.hex_11.hex_23.Def_D1Bound5_PairLightArithmeticBridge_Definitions
import Definitions.hex_e4.hex_ed.Def_D1Bound5_PairLightArithmetic_Definitions
import Definitions.hex_03.hex_02.Def_D1Bound5_SmallPairGraphInputs46_Definitions_002
import Definitions.hex_a4.hex_73.Def_D1Bound5_SmallPairLightData46LeftRows_Definitions
import Definitions.hex_6d.hex_8f.Def_D1Bound5_SmallPairLightData46Left_Definitions_001
import Definitions.hex_be.hex_0a.Def_D1Bound5_SmallPairLightData46Left_Definitions_002
import Definitions.hex_20.hex_e9.Def_D1Bound5_SmallPairRawSelectedData46LeftCached_Definitions
import Definitions.hex_07.hex_2a.Def_D1Bound5_SmallPairRawSelectedData46LeftRows_Definitions
import Definitions.hex_64.hex_17.Def_D1Bound5_SmallPairSieve_1_6_Definitions
import Theorems.hex_10.hex_74.Thm_D1Bound5_PairLightAdaptivePrepared46_left_coverage_checked
import Theorems.hex_af.hex_a5.Thm_D1Bound5_PairLightAdaptivePrepared46_left_signatures_checked
import Theorems.hex_eb.hex_b1.Thm_D1Bound5_PairLightPrepared46_leftVertices_eq
import Theorems.hex_fc.hex_02.Thm_D1Bound5_PairLightPrepared46_left_coverage_checked
import Theorems.hex_c5.hex_f6.Thm_D1Bound5_PairLightPrepared46_left_independent_checked
import Theorems.hex_ba.hex_c1.Thm_D1Bound5_PairLightPrepared46_left_signatures_checked
import Theorems.hex_ad.hex_39.Thm_D1Bound5_PairLightPrepared46_sieve_eq
import Theorems.hex_c1.hex_3f.Thm_D1Bound5_pairIndependentBool_of_light_selected_floor_certificate

section
namespace D1Bound5.PairLightPrepared46
set_option maxRecDepth 100000
set_option maxHeartbeats 0







theorem left_certificate_checked :
    pairLightSelectedFloorIndependentCertificateBool 1 6 sieve
      leftVertices leftCached leftRows = true := by
  unfold pairLightSelectedFloorIndependentCertificateBool
  exact Bool.and_eq_true_iff.mpr ⟨left_coverage_checked,
    Bool.and_eq_true_iff.mpr ⟨left_signatures_checked, left_independent_checked⟩⟩

end D1Bound5.PairLightPrepared46
end

section
namespace D1Bound5.PairLightPrepared46
set_option maxRecDepth 100000
set_option maxHeartbeats 0





theorem leftCached_eq :
    leftCached = PairSelectedPrepared46.leftCached.map pairLightCachedCoordinates := by
  rfl

theorem leftRows_eq : leftRows = PairSelectedPrepared46.leftRows := by
  rfl

theorem _root_.solution :
    pairIndependentBool smallPairSieve_1_6 (pairSplitByMask smallPairLarge_46 PairGraphPrepared46.colors).1 = true := by
  apply pairIndependentBool_of_light_selected_floor_certificate (by decide) smallPairSieve_1_6
    (pairSplitByMask smallPairLarge_46 PairGraphPrepared46.colors).1 PairSelectedPrepared46.leftCached PairSelectedPrepared46.leftRows
  rw [← sieve_eq, ← leftVertices_eq, ← leftCached_eq, ← leftRows_eq]
  exact left_certificate_checked









end D1Bound5.PairLightPrepared46
end
