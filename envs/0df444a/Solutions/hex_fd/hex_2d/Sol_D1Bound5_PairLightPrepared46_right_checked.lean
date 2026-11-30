-- Prove2me | solution 1 for D1Bound5.PairLightPrepared46.right_checked
-- status  : ACCEPTED   (prove)
-- author  : @tp
-- created : 2026-10-24T02:14:51.714168+00:00
-- url     : https://prove2.me/submissions/6d15d061-5444-4f8a-aa39-8d889fa625c9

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
import Definitions.hex_6d.hex_8f.Def_D1Bound5_SmallPairLightData46Left_Definitions_001
import Definitions.hex_5a.hex_84.Def_D1Bound5_SmallPairLightData46RightRows_Definitions
import Definitions.hex_88.hex_e8.Def_D1Bound5_SmallPairLightData46Right_Definitions_001
import Definitions.hex_ff.hex_17.Def_D1Bound5_SmallPairLightData46Right_Definitions_002
import Definitions.hex_24.hex_7f.Def_D1Bound5_SmallPairRawSelectedData46RightCached_Definitions
import Definitions.hex_c2.hex_18.Def_D1Bound5_SmallPairRawSelectedData46RightRows_Definitions
import Definitions.hex_64.hex_17.Def_D1Bound5_SmallPairSieve_1_6_Definitions
import Theorems.hex_82.hex_5e.Thm_D1Bound5_PairLightAdaptivePrepared46_right_coverage_checked
import Theorems.hex_d3.hex_7c.Thm_D1Bound5_PairLightAdaptivePrepared46_right_signatures_checked
import Theorems.hex_8f.hex_b8.Thm_D1Bound5_PairLightPrepared46_rightVertices_eq
import Theorems.hex_ab.hex_05.Thm_D1Bound5_PairLightPrepared46_right_coverage_checked
import Theorems.hex_e4.hex_66.Thm_D1Bound5_PairLightPrepared46_right_independent_checked
import Theorems.hex_fb.hex_77.Thm_D1Bound5_PairLightPrepared46_right_signatures_checked
import Theorems.hex_ad.hex_39.Thm_D1Bound5_PairLightPrepared46_sieve_eq
import Theorems.hex_c1.hex_3f.Thm_D1Bound5_pairIndependentBool_of_light_selected_floor_certificate

section
namespace D1Bound5.PairLightPrepared46
set_option maxRecDepth 100000
set_option maxHeartbeats 0







theorem right_certificate_checked :
    pairLightSelectedFloorIndependentCertificateBool 1 6 sieve
      rightVertices rightCached rightRows = true := by
  unfold pairLightSelectedFloorIndependentCertificateBool
  exact Bool.and_eq_true_iff.mpr ⟨right_coverage_checked,
    Bool.and_eq_true_iff.mpr ⟨right_signatures_checked, right_independent_checked⟩⟩

end D1Bound5.PairLightPrepared46
end

section
namespace D1Bound5.PairLightPrepared46
set_option maxRecDepth 100000
set_option maxHeartbeats 0













theorem rightCached_eq :
    rightCached = PairSelectedPrepared46.rightCached.map pairLightCachedCoordinates := by
  rfl

theorem rightRows_eq : rightRows = PairSelectedPrepared46.rightRows := by
  rfl

theorem _root_.solution :
    pairIndependentBool smallPairSieve_1_6 (pairSplitByMask smallPairLarge_46 PairGraphPrepared46.colors).2 = true := by
  apply pairIndependentBool_of_light_selected_floor_certificate (by decide) smallPairSieve_1_6
    (pairSplitByMask smallPairLarge_46 PairGraphPrepared46.colors).2 PairSelectedPrepared46.rightCached PairSelectedPrepared46.rightRows
  rw [← sieve_eq, ← rightVertices_eq, ← rightCached_eq, ← rightRows_eq]
  exact right_certificate_checked

end D1Bound5.PairLightPrepared46
end
