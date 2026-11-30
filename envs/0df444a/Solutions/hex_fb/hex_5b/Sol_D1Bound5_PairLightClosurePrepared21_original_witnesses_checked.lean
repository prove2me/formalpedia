-- Prove2me | solution 1 for D1Bound5.PairLightClosurePrepared21.original_witnesses_checked
-- status  : ACCEPTED   (prove)
-- author  : @tp
-- created : 2026-10-24T02:51:00.179409+00:00
-- url     : https://prove2.me/submissions/aadc2346-4549-404a-a12d-06ece0aa5b65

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
import Mathlib.Data.ZMod.Basic
import Mathlib.LinearAlgebra.Dimension.Free
import Mathlib.NumberTheory.NumberField.InfinitePlace.TotallyRealComplex
import Mathlib.NumberTheory.NumberField.Norm
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring
import Definitions.hex_ae.hex_c7.Def_D1Bound5_Coordinates_Definitions
import Definitions.hex_2b.hex_5e.Def_D1Bound5_PairClosureIndexedWitness_Definitions
import Definitions.hex_94.hex_eb.Def_D1Bound5_PairClosureWitness_Definitions
import Definitions.hex_11.hex_23.Def_D1Bound5_PairLightArithmeticBridge_Definitions
import Definitions.hex_e4.hex_ed.Def_D1Bound5_PairLightArithmetic_Definitions
import Definitions.hex_9e.hex_ac.Def_D1Bound5_PairLightClosureBridge_Definitions
import Definitions.hex_6a.hex_74.Def_D1Bound5_PairLightClosure_Definitions
import Definitions.hex_8a.hex_f5.Def_D1Bound5_SmallPairGraphInputs21_Definitions_001
import Definitions.hex_21.hex_b4.Def_D1Bound5_SmallPairGraphInputs21_Definitions_002
import Definitions.hex_47.hex_12.Def_D1Bound5_SmallPairGraphWitnessData21_Definitions_001
import Definitions.hex_41.hex_f7.Def_D1Bound5_SmallPairGraphWitnessData21_Definitions_003
import Definitions.hex_25.hex_7c.Def_D1Bound5_SmallPairPureClosureData21Destinations_Definitions
import Definitions.hex_a4.hex_df.Def_D1Bound5_SmallPairPureClosureData21Vertices_Definitions
import Definitions.hex_3e.hex_ff.Def_D1Bound5_SmallPairPureClosureData21_Definitions
import Theorems.hex_86.hex_96.Thm_D1Bound5_PairLightClosurePrepared21_all_checked
import Theorems.hex_9c.hex_55.Thm_D1Bound5_pairLightIndexedWitnessesCheckedBool_eq

section
namespace D1Bound5.PairLightClosurePrepared21
set_option autoImplicit false
set_option maxRecDepth 100000
set_option maxHeartbeats 0

theorem a_eq : a = pairLightCoordinates smallPairA_21 := by rfl
theorem b_eq : b = pairLightCoordinates smallPairB_21 := by rfl
theorem anchorRoot_eq : anchorRoot = pairLightCoordinates PairGraphPrepared21.anchorRoot := by rfl
theorem vertices_eq : vertices = smallPairClosure_21.map pairLightCoordinates := by rfl
theorem witnesses_eq : witnesses = PairGraphPrepared21.witnesses.map pairLightRootWitnessCoordinates := by rfl
theorem destinations_eq : destinations = PairGraphPrepared21.destinations := by rfl

theorem _root_.solution :
    pairIndexedWitnessesCheckedBool smallPairA_21 smallPairB_21 PairGraphPrepared21.anchorRoot
      (10^1100) smallPairClosure_21 PairGraphPrepared21.witnesses PairGraphPrepared21.destinations = true := by
  have hcheck : pairLightIndexedWitnessesCheckedBool 1 1
      (pairLightCoordinates smallPairA_21) (pairLightCoordinates smallPairB_21)
      (pairLightCoordinates PairGraphPrepared21.anchorRoot) (10^1100)
      (smallPairClosure_21.map pairLightCoordinates)
      (PairGraphPrepared21.witnesses.map pairLightRootWitnessCoordinates) PairGraphPrepared21.destinations = true := by
    rw [← a_eq, ← b_eq, ← anchorRoot_eq, ← vertices_eq, ← witnesses_eq, ← destinations_eq]
    exact all_checked
  exact (pairLightIndexedWitnessesCheckedBool_eq smallPairA_21 smallPairB_21
    PairGraphPrepared21.anchorRoot (10^1100) smallPairClosure_21
    PairGraphPrepared21.witnesses PairGraphPrepared21.destinations).symm.trans hcheck



end D1Bound5.PairLightClosurePrepared21
end
