-- Prove2me | solution 1 for D1Bound5.PairLightPrepared25.right_checked
-- status  : ACCEPTED   (prove)
-- author  : @tp
-- created : 2026-10-24T02:33:21.408657+00:00
-- url     : https://prove2.me/submissions/a18055fb-4bc8-4e7e-92cb-1ad6dfda688f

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
import Definitions.hex_1a.hex_18.Def_D1Bound5_SmallPairGraphInputs25_Definitions_003
import Definitions.hex_b4.hex_67.Def_D1Bound5_SmallPairGraphInputs25_Definitions_004
import Definitions.hex_34.hex_78.Def_D1Bound5_SmallPairLightData25Left_Definitions_001
import Definitions.hex_10.hex_53.Def_D1Bound5_SmallPairLightData25Right_Definitions_001
import Definitions.hex_38.hex_90.Def_D1Bound5_SmallPairLightData25Right_Definitions_002
import Definitions.hex_b4.hex_42.Def_D1Bound5_SmallPairLightData25Right_Definitions_003
import Definitions.hex_ff.hex_fb.Def_D1Bound5_SmallPairRawSelectedData25_Definitions_003
import Definitions.hex_1a.hex_c5.Def_D1Bound5_SmallPairRawSelectedData25_Definitions_004
import Definitions.hex_c9.hex_c3.Def_D1Bound5_SmallPairSieve_1_1_Definitions
import Theorems.hex_49.hex_e7.Thm_D1Bound5_PairLightAdaptivePrepared25_right_coverage_checked
import Theorems.hex_1d.hex_ea.Thm_D1Bound5_PairLightAdaptivePrepared25_right_signatures_checked
import Theorems.hex_92.hex_18.Thm_D1Bound5_PairLightPrepared25_rightVertices_eq
import Theorems.hex_3b.hex_b7.Thm_D1Bound5_PairLightPrepared25_right_coverage_checked
import Theorems.hex_f7.hex_13.Thm_D1Bound5_PairLightPrepared25_right_independent_checked
import Theorems.hex_f3.hex_6a.Thm_D1Bound5_PairLightPrepared25_right_signatures_checked
import Theorems.hex_56.hex_f3.Thm_D1Bound5_PairLightPrepared25_sieve_eq
import Theorems.hex_c1.hex_3f.Thm_D1Bound5_pairIndependentBool_of_light_selected_floor_certificate

section
namespace D1Bound5.PairLightPrepared25
set_option maxRecDepth 100000
set_option maxHeartbeats 0







theorem right_certificate_checked :
    pairLightSelectedFloorIndependentCertificateBool 1 1 sieve
      rightVertices rightCached rightRows = true := by
  unfold pairLightSelectedFloorIndependentCertificateBool
  exact Bool.and_eq_true_iff.mpr ⟨right_coverage_checked,
    Bool.and_eq_true_iff.mpr ⟨right_signatures_checked, right_independent_checked⟩⟩

end D1Bound5.PairLightPrepared25
end

section
namespace D1Bound5.PairLightPrepared25
set_option maxRecDepth 100000
set_option maxHeartbeats 0













theorem rightCached_eq :
    rightCached = PairSelectedPrepared25.rightCached.map pairLightCachedCoordinates := by
  rfl

theorem rightRows_eq : rightRows = PairSelectedPrepared25.rightRows := by
  rfl

theorem _root_.solution :
    pairIndependentBool smallPairSieve_1_1 (pairSplitByMask smallPairLarge_25 PairGraphPrepared25.colors).2 = true := by
  apply pairIndependentBool_of_light_selected_floor_certificate (by decide) smallPairSieve_1_1
    (pairSplitByMask smallPairLarge_25 PairGraphPrepared25.colors).2 PairSelectedPrepared25.rightCached PairSelectedPrepared25.rightRows
  rw [← sieve_eq, ← rightVertices_eq, ← rightCached_eq, ← rightRows_eq]
  exact right_certificate_checked

end D1Bound5.PairLightPrepared25
end
