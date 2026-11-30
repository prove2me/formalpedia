-- Prove2me | solution 1 for D1Bound5.PairLightPrepared39.left_checked
-- status  : ACCEPTED   (prove)
-- author  : @tp
-- created : 2026-10-24T02:26:06.109223+00:00
-- url     : https://prove2.me/submissions/92ff2bad-733b-4dba-936d-5affa3f5f371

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
import Definitions.hex_73.hex_d5.Def_D1Bound5_SmallPairLightData39LeftCached_Definitions
import Definitions.hex_00.hex_5a.Def_D1Bound5_SmallPairLightData39LeftRows_Definitions
import Definitions.hex_b7.hex_1f.Def_D1Bound5_SmallPairLightData39LeftVertices_Definitions
import Definitions.hex_3d.hex_0b.Def_D1Bound5_SmallPairLightData39Sieve_Definitions
import Definitions.hex_56.hex_d8.Def_D1Bound5_SmallPairRawSelectedData39LeftCached_Definitions
import Definitions.hex_1b.hex_22.Def_D1Bound5_SmallPairRawSelectedData39LeftRows_Definitions
import Definitions.hex_7b.hex_e7.Def_D1Bound5_SmallPairSieve_1_2_Definitions
import Theorems.hex_93.hex_6f.Thm_D1Bound5_PairLightAdaptivePrepared39_left_coverage_checked
import Theorems.hex_3f.hex_38.Thm_D1Bound5_PairLightAdaptivePrepared39_left_signatures_checked
import Theorems.hex_c5.hex_5c.Thm_D1Bound5_PairLightPrepared39_leftVertices_eq
import Theorems.hex_63.hex_4d.Thm_D1Bound5_PairLightPrepared39_left_coverage_checked
import Theorems.hex_4a.hex_a7.Thm_D1Bound5_PairLightPrepared39_left_independent_checked
import Theorems.hex_dd.hex_57.Thm_D1Bound5_PairLightPrepared39_left_signatures_checked
import Theorems.hex_04.hex_8e.Thm_D1Bound5_PairLightPrepared39_sieve_eq
import Theorems.hex_c1.hex_3f.Thm_D1Bound5_pairIndependentBool_of_light_selected_floor_certificate

section
namespace D1Bound5.PairLightPrepared39
set_option maxRecDepth 100000
set_option maxHeartbeats 0







theorem left_certificate_checked :
    pairLightSelectedFloorIndependentCertificateBool 1 2 sieve
      leftVertices leftCached leftRows = true := by
  unfold pairLightSelectedFloorIndependentCertificateBool
  exact Bool.and_eq_true_iff.mpr ⟨left_coverage_checked,
    Bool.and_eq_true_iff.mpr ⟨left_signatures_checked, left_independent_checked⟩⟩

end D1Bound5.PairLightPrepared39
end

section
namespace D1Bound5.PairLightPrepared39
set_option maxRecDepth 100000
set_option maxHeartbeats 0





theorem leftCached_eq :
    leftCached = PairSelectedPrepared39.leftCached.map pairLightCachedCoordinates := by
  rfl

theorem leftRows_eq : leftRows = PairSelectedPrepared39.leftRows := by
  rfl

theorem _root_.solution :
    pairIndependentBool smallPairSieve_1_2 (pairSplitByMask smallPairLarge_39 PairGraphPrepared39.colors).1 = true := by
  apply pairIndependentBool_of_light_selected_floor_certificate (by decide) smallPairSieve_1_2
    (pairSplitByMask smallPairLarge_39 PairGraphPrepared39.colors).1 PairSelectedPrepared39.leftCached PairSelectedPrepared39.leftRows
  rw [← sieve_eq, ← leftVertices_eq, ← leftCached_eq, ← leftRows_eq]
  exact left_certificate_checked









end D1Bound5.PairLightPrepared39
end
