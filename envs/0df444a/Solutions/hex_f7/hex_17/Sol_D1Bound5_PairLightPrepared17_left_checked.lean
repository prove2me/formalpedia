-- Prove2me | solution 1 for D1Bound5.PairLightPrepared17.left_checked
-- status  : ACCEPTED   (prove)
-- author  : @tp
-- created : 2026-10-24T02:26:10.104458+00:00
-- url     : https://prove2.me/submissions/3d7968ed-43c1-45d6-a53e-acd24118597b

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
import Definitions.hex_06.hex_19.Def_D1Bound5_SmallPairGraphInputs17_Definitions_002
import Definitions.hex_d5.hex_b1.Def_D1Bound5_SmallPairLightData17_Definitions_001
import Definitions.hex_23.hex_3d.Def_D1Bound5_SmallPairLightData17_Definitions_002
import Definitions.hex_d6.hex_d7.Def_D1Bound5_SmallPairLightData17_Definitions_003
import Definitions.hex_01.hex_3f.Def_D1Bound5_SmallPairRawSelectedData17_Definitions_001
import Definitions.hex_93.hex_9c.Def_D1Bound5_SmallPairRawSelectedData17_Definitions_002
import Definitions.hex_46.hex_9c.Def_D1Bound5_SmallPairSieve_0_2_Definitions
import Theorems.hex_b3.hex_02.Thm_D1Bound5_PairLightAdaptivePrepared17_left_coverage_checked
import Theorems.hex_94.hex_08.Thm_D1Bound5_PairLightAdaptivePrepared17_left_signatures_checked
import Theorems.hex_dc.hex_c8.Thm_D1Bound5_PairLightPrepared17_leftVertices_eq
import Theorems.hex_b0.hex_c7.Thm_D1Bound5_PairLightPrepared17_left_coverage_checked
import Theorems.hex_a0.hex_cf.Thm_D1Bound5_PairLightPrepared17_left_independent_checked
import Theorems.hex_a2.hex_6e.Thm_D1Bound5_PairLightPrepared17_left_signatures_checked
import Theorems.hex_e5.hex_a3.Thm_D1Bound5_PairLightPrepared17_sieve_eq
import Theorems.hex_c1.hex_3f.Thm_D1Bound5_pairIndependentBool_of_light_selected_floor_certificate

section
namespace D1Bound5.PairLightPrepared17
set_option maxRecDepth 100000
set_option maxHeartbeats 0







theorem left_certificate_checked :
    pairLightSelectedFloorIndependentCertificateBool 0 2 sieve
      leftVertices leftCached leftRows = true := by
  unfold pairLightSelectedFloorIndependentCertificateBool
  exact Bool.and_eq_true_iff.mpr ⟨left_coverage_checked,
    Bool.and_eq_true_iff.mpr ⟨left_signatures_checked, left_independent_checked⟩⟩

end D1Bound5.PairLightPrepared17
end

section
namespace D1Bound5.PairLightPrepared17
set_option maxRecDepth 100000
set_option maxHeartbeats 0





theorem leftCached_eq :
    leftCached = PairSelectedPrepared17.leftCached.map pairLightCachedCoordinates := by
  rfl

theorem leftRows_eq : leftRows = PairSelectedPrepared17.leftRows := by
  rfl

theorem _root_.solution :
    pairIndependentBool smallPairSieve_0_2 (pairSplitByMask smallPairLarge_17 PairGraphPrepared17.colors).1 = true := by
  apply pairIndependentBool_of_light_selected_floor_certificate (by decide) smallPairSieve_0_2
    (pairSplitByMask smallPairLarge_17 PairGraphPrepared17.colors).1 PairSelectedPrepared17.leftCached PairSelectedPrepared17.leftRows
  rw [← sieve_eq, ← leftVertices_eq, ← leftCached_eq, ← leftRows_eq]
  exact left_certificate_checked









end D1Bound5.PairLightPrepared17
end
