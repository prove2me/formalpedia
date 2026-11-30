-- Prove2me | solution 1 for D1Bound5.PairLightPrepared39.right_checked
-- status  : ACCEPTED   (prove)
-- author  : @tp
-- created : 2026-10-24T02:38:50.060818+00:00
-- url     : https://prove2.me/submissions/3beb5a56-e130-435b-af8c-797050854c46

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
import Definitions.hex_a7.hex_d0.Def_D1Bound5_SmallPairGraphInputs39_Definitions_003
import Definitions.hex_2e.hex_5a.Def_D1Bound5_SmallPairGraphInputs39_Definitions_004
import Definitions.hex_0c.hex_c3.Def_D1Bound5_SmallPairLightData39RightCached_Definitions
import Definitions.hex_5e.hex_1f.Def_D1Bound5_SmallPairLightData39RightRows_Definitions
import Definitions.hex_ba.hex_4f.Def_D1Bound5_SmallPairLightData39RightVertices_Definitions
import Definitions.hex_3d.hex_0b.Def_D1Bound5_SmallPairLightData39Sieve_Definitions
import Definitions.hex_ca.hex_4d.Def_D1Bound5_SmallPairRawSelectedData39RightCached_Definitions
import Definitions.hex_73.hex_c1.Def_D1Bound5_SmallPairRawSelectedData39RightRows_Definitions
import Definitions.hex_7b.hex_e7.Def_D1Bound5_SmallPairSieve_1_2_Definitions
import Theorems.hex_cd.hex_1c.Thm_D1Bound5_PairLightAdaptivePrepared39_right_coverage_checked
import Theorems.hex_f3.hex_18.Thm_D1Bound5_PairLightAdaptivePrepared39_right_signatures_checked
import Theorems.hex_00.hex_3a.Thm_D1Bound5_PairLightPrepared39_rightVertices_eq
import Theorems.hex_41.hex_08.Thm_D1Bound5_PairLightPrepared39_right_coverage_checked
import Theorems.hex_c4.hex_d6.Thm_D1Bound5_PairLightPrepared39_right_independent_checked
import Theorems.hex_8f.hex_61.Thm_D1Bound5_PairLightPrepared39_right_signatures_checked
import Theorems.hex_04.hex_8e.Thm_D1Bound5_PairLightPrepared39_sieve_eq
import Theorems.hex_c1.hex_3f.Thm_D1Bound5_pairIndependentBool_of_light_selected_floor_certificate

section
namespace D1Bound5.PairLightPrepared39
set_option maxRecDepth 100000
set_option maxHeartbeats 0







theorem right_certificate_checked :
    pairLightSelectedFloorIndependentCertificateBool 1 2 sieve
      rightVertices rightCached rightRows = true := by
  unfold pairLightSelectedFloorIndependentCertificateBool
  exact Bool.and_eq_true_iff.mpr ⟨right_coverage_checked,
    Bool.and_eq_true_iff.mpr ⟨right_signatures_checked, right_independent_checked⟩⟩

end D1Bound5.PairLightPrepared39
end

section
namespace D1Bound5.PairLightPrepared39
set_option maxRecDepth 100000
set_option maxHeartbeats 0













theorem rightCached_eq :
    rightCached = PairSelectedPrepared39.rightCached.map pairLightCachedCoordinates := by
  rfl

theorem rightRows_eq : rightRows = PairSelectedPrepared39.rightRows := by
  rfl

theorem _root_.solution :
    pairIndependentBool smallPairSieve_1_2 (pairSplitByMask smallPairLarge_39 PairGraphPrepared39.colors).2 = true := by
  apply pairIndependentBool_of_light_selected_floor_certificate (by decide) smallPairSieve_1_2
    (pairSplitByMask smallPairLarge_39 PairGraphPrepared39.colors).2 PairSelectedPrepared39.rightCached PairSelectedPrepared39.rightRows
  rw [← sieve_eq, ← rightVertices_eq, ← rightCached_eq, ← rightRows_eq]
  exact right_certificate_checked

end D1Bound5.PairLightPrepared39
end
