-- Prove2me | solution 1 for D1Bound5.PairLightPrepared6.right_checked
-- status  : ACCEPTED   (prove)
-- author  : @tp
-- created : 2026-10-24T02:33:23.120475+00:00
-- url     : https://prove2.me/submissions/cdd435d0-d5b4-449b-88a4-f667b39dd154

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
import Definitions.hex_10.hex_4a.Def_D1Bound5_SmallPairGraphInputs6_Definitions_003
import Definitions.hex_3b.hex_21.Def_D1Bound5_SmallPairGraphInputs6_Definitions_004
import Definitions.hex_46.hex_ae.Def_D1Bound5_SmallPairLightData6RightCached_Definitions
import Definitions.hex_0b.hex_ce.Def_D1Bound5_SmallPairLightData6RightRows_Definitions
import Definitions.hex_5b.hex_77.Def_D1Bound5_SmallPairLightData6RightVertices_Definitions
import Definitions.hex_b1.hex_aa.Def_D1Bound5_SmallPairLightData6Sieve_Definitions
import Definitions.hex_71.hex_f7.Def_D1Bound5_SmallPairRawSelectedData6RightCached_Definitions
import Definitions.hex_d0.hex_d0.Def_D1Bound5_SmallPairRawSelectedData6RightRows_Definitions
import Definitions.hex_32.hex_6f.Def_D1Bound5_SmallPairSieve_0_1_Definitions
import Theorems.hex_e6.hex_61.Thm_D1Bound5_PairLightAdaptivePrepared6_right_coverage_checked
import Theorems.hex_bb.hex_90.Thm_D1Bound5_PairLightAdaptivePrepared6_right_signatures_checked
import Theorems.hex_d8.hex_67.Thm_D1Bound5_PairLightPrepared6_rightVertices_eq
import Theorems.hex_df.hex_42.Thm_D1Bound5_PairLightPrepared6_right_coverage_checked
import Theorems.hex_2d.hex_7c.Thm_D1Bound5_PairLightPrepared6_right_independent_checked
import Theorems.hex_c9.hex_2b.Thm_D1Bound5_PairLightPrepared6_right_signatures_checked
import Theorems.hex_05.hex_24.Thm_D1Bound5_PairLightPrepared6_sieve_eq
import Theorems.hex_c1.hex_3f.Thm_D1Bound5_pairIndependentBool_of_light_selected_floor_certificate

section
namespace D1Bound5.PairLightPrepared6
set_option maxRecDepth 100000
set_option maxHeartbeats 0







theorem right_certificate_checked :
    pairLightSelectedFloorIndependentCertificateBool 0 1 sieve
      rightVertices rightCached rightRows = true := by
  unfold pairLightSelectedFloorIndependentCertificateBool
  exact Bool.and_eq_true_iff.mpr ⟨right_coverage_checked,
    Bool.and_eq_true_iff.mpr ⟨right_signatures_checked, right_independent_checked⟩⟩

end D1Bound5.PairLightPrepared6
end

section
namespace D1Bound5.PairLightPrepared6
set_option maxRecDepth 100000
set_option maxHeartbeats 0













theorem rightCached_eq :
    rightCached = PairSelectedPrepared6.rightCached.map pairLightCachedCoordinates := by
  rfl

theorem rightRows_eq : rightRows = PairSelectedPrepared6.rightRows := by
  rfl

theorem _root_.solution :
    pairIndependentBool smallPairSieve_0_1 (pairSplitByMask smallPairLarge_6 PairGraphPrepared6.colors).2 = true := by
  apply pairIndependentBool_of_light_selected_floor_certificate (by decide) smallPairSieve_0_1
    (pairSplitByMask smallPairLarge_6 PairGraphPrepared6.colors).2 PairSelectedPrepared6.rightCached PairSelectedPrepared6.rightRows
  rw [← sieve_eq, ← rightVertices_eq, ← rightCached_eq, ← rightRows_eq]
  exact right_certificate_checked

end D1Bound5.PairLightPrepared6
end
