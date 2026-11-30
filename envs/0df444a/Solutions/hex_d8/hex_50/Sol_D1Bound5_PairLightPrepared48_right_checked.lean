-- Prove2me | solution 1 for D1Bound5.PairLightPrepared48.right_checked
-- status  : ACCEPTED   (prove)
-- author  : @tp
-- created : 2026-10-24T02:14:49.757224+00:00
-- url     : https://prove2.me/submissions/32ab1543-0d1e-4012-96ba-d35cd832c07a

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
import Definitions.hex_77.hex_f3.Def_D1Bound5_SmallPairGraphInputs48_Definitions_002
import Definitions.hex_2f.hex_09.Def_D1Bound5_SmallPairLightData48Left_Definitions_001
import Definitions.hex_b4.hex_fd.Def_D1Bound5_SmallPairLightData48Right_Definitions_001
import Definitions.hex_8e.hex_f6.Def_D1Bound5_SmallPairLightData48Right_Definitions_002
import Definitions.hex_8e.hex_24.Def_D1Bound5_SmallPairLightData48Right_Definitions_003
import Definitions.hex_4d.hex_1c.Def_D1Bound5_SmallPairRawSelectedData48_Definitions_003
import Definitions.hex_51.hex_3b.Def_D1Bound5_SmallPairRawSelectedData48_Definitions_004
import Definitions.hex_67.hex_ce.Def_D1Bound5_SmallPairSieve_1_8_Definitions
import Theorems.hex_5c.hex_b4.Thm_D1Bound5_PairLightAdaptivePrepared48_right_coverage_checked
import Theorems.hex_84.hex_26.Thm_D1Bound5_PairLightAdaptivePrepared48_right_signatures_checked
import Theorems.hex_0b.hex_17.Thm_D1Bound5_PairLightPrepared48_rightVertices_eq
import Theorems.hex_ac.hex_62.Thm_D1Bound5_PairLightPrepared48_right_coverage_checked
import Theorems.hex_f1.hex_6e.Thm_D1Bound5_PairLightPrepared48_right_independent_checked
import Theorems.hex_f4.hex_41.Thm_D1Bound5_PairLightPrepared48_right_signatures_checked
import Theorems.hex_d6.hex_45.Thm_D1Bound5_PairLightPrepared48_sieve_eq
import Theorems.hex_c1.hex_3f.Thm_D1Bound5_pairIndependentBool_of_light_selected_floor_certificate

section
namespace D1Bound5.PairLightPrepared48
set_option maxRecDepth 100000
set_option maxHeartbeats 0







theorem right_certificate_checked :
    pairLightSelectedFloorIndependentCertificateBool 1 8 sieve
      rightVertices rightCached rightRows = true := by
  unfold pairLightSelectedFloorIndependentCertificateBool
  exact Bool.and_eq_true_iff.mpr ⟨right_coverage_checked,
    Bool.and_eq_true_iff.mpr ⟨right_signatures_checked, right_independent_checked⟩⟩

end D1Bound5.PairLightPrepared48
end

section
namespace D1Bound5.PairLightPrepared48
set_option maxRecDepth 100000
set_option maxHeartbeats 0













theorem rightCached_eq :
    rightCached = PairSelectedPrepared48.rightCached.map pairLightCachedCoordinates := by
  rfl

theorem rightRows_eq : rightRows = PairSelectedPrepared48.rightRows := by
  rfl

theorem _root_.solution :
    pairIndependentBool smallPairSieve_1_8 (pairSplitByMask smallPairLarge_48 PairGraphPrepared48.colors).2 = true := by
  apply pairIndependentBool_of_light_selected_floor_certificate (by decide) smallPairSieve_1_8
    (pairSplitByMask smallPairLarge_48 PairGraphPrepared48.colors).2 PairSelectedPrepared48.rightCached PairSelectedPrepared48.rightRows
  rw [← sieve_eq, ← rightVertices_eq, ← rightCached_eq, ← rightRows_eq]
  exact right_certificate_checked

end D1Bound5.PairLightPrepared48
end
