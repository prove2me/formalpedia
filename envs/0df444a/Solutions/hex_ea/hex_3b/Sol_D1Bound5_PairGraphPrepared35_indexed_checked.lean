-- Prove2me | solution 1 for D1Bound5.PairGraphPrepared35.indexed_checked
-- status  : ACCEPTED   (prove)
-- author  : @tp
-- created : 2026-10-24T02:52:05.431757+00:00
-- url     : https://prove2.me/submissions/7dc5b4a3-ecf1-4e5b-bd46-d9bb5225873a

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
import Definitions.hex_2b.hex_5e.Def_D1Bound5_PairClosureIndexedWitness_Definitions
import Definitions.hex_94.hex_eb.Def_D1Bound5_PairClosureWitness_Definitions
import Definitions.hex_3f.hex_7f.Def_D1Bound5_SmallPairGraphInputs35_Definitions_001
import Definitions.hex_31.hex_3c.Def_D1Bound5_SmallPairGraphInputs35_Definitions_002
import Definitions.hex_53.hex_c0.Def_D1Bound5_SmallPairGraphWitnessData35_Definitions_001
import Definitions.hex_28.hex_7a.Def_D1Bound5_SmallPairGraphWitnessData35_Definitions_003
import Theorems.hex_cb.hex_0e.Thm_D1Bound5_PairGraphPrepared35_indexed_chunk00_checked
import Theorems.hex_42.hex_21.Thm_D1Bound5_PairGraphPrepared35_indexed_chunk01_checked
import Theorems.hex_a2.hex_6c.Thm_D1Bound5_PairGraphPrepared35_indexed_chunk02_checked
import Theorems.hex_3d.hex_1e.Thm_D1Bound5_PairGraphPrepared35_indexed_chunk03_checked
import Theorems.hex_3a.hex_80.Thm_D1Bound5_PairGraphPrepared35_indexed_chunk04_checked
import Theorems.hex_4f.hex_ff.Thm_D1Bound5_PairGraphPrepared35_indexed_chunk05_checked
import Theorems.hex_e8.hex_ac.Thm_D1Bound5_PairGraphPrepared35_indexed_coverage_checked
import Theorems.hex_30.hex_35.Thm_D1Bound5_pairClosureIndexedWitnessBool_of_checked_parts
import Theorems.hex_db.hex_0e.Thm_D1Bound5_pairIndexedWitnessesCheckedBool_of_prefix_drop

section
namespace D1Bound5
set_option maxRecDepth 100000
set_option maxHeartbeats 0

open PairGraphPrepared35

theorem _root_.solution :
    pairClosureIndexedWitnessBool smallPairA_35 smallPairB_35 anchorRoot
      (10^1100) smallPairClosure_35 witnesses destinations = true := by
  apply pairClosureIndexedWitnessBool_of_checked_parts
    smallPairA_35 smallPairB_35 anchorRoot (10^1100) smallPairClosure_35
    witnesses destinations indexed_coverage_checked
  have h006 : pairIndexedWitnessesCheckedBool smallPairA_35 smallPairB_35 anchorRoot
      (10^1100) smallPairClosure_35 (witnesses.drop 739) (destinations.drop 739) = true := by
    rfl
  have h005 : pairIndexedWitnessesCheckedBool smallPairA_35 smallPairB_35 anchorRoot
      (10^1100) smallPairClosure_35 (witnesses.drop 640)
      (destinations.drop 640) = true := by
    apply pairIndexedWitnessesCheckedBool_of_prefix_drop
      smallPairA_35 smallPairB_35 anchorRoot (10^1100) smallPairClosure_35 99
      (witnesses.drop 640) (destinations.drop 640)
      indexed_chunk05_checked
    simpa only [List.drop_drop, Nat.reduceAdd] using h006
  have h004 : pairIndexedWitnessesCheckedBool smallPairA_35 smallPairB_35 anchorRoot
      (10^1100) smallPairClosure_35 (witnesses.drop 512)
      (destinations.drop 512) = true := by
    apply pairIndexedWitnessesCheckedBool_of_prefix_drop
      smallPairA_35 smallPairB_35 anchorRoot (10^1100) smallPairClosure_35 128
      (witnesses.drop 512) (destinations.drop 512)
      indexed_chunk04_checked
    simpa only [List.drop_drop, Nat.reduceAdd] using h005
  have h003 : pairIndexedWitnessesCheckedBool smallPairA_35 smallPairB_35 anchorRoot
      (10^1100) smallPairClosure_35 (witnesses.drop 384)
      (destinations.drop 384) = true := by
    apply pairIndexedWitnessesCheckedBool_of_prefix_drop
      smallPairA_35 smallPairB_35 anchorRoot (10^1100) smallPairClosure_35 128
      (witnesses.drop 384) (destinations.drop 384)
      indexed_chunk03_checked
    simpa only [List.drop_drop, Nat.reduceAdd] using h004
  have h002 : pairIndexedWitnessesCheckedBool smallPairA_35 smallPairB_35 anchorRoot
      (10^1100) smallPairClosure_35 (witnesses.drop 256)
      (destinations.drop 256) = true := by
    apply pairIndexedWitnessesCheckedBool_of_prefix_drop
      smallPairA_35 smallPairB_35 anchorRoot (10^1100) smallPairClosure_35 128
      (witnesses.drop 256) (destinations.drop 256)
      indexed_chunk02_checked
    simpa only [List.drop_drop, Nat.reduceAdd] using h003
  have h001 : pairIndexedWitnessesCheckedBool smallPairA_35 smallPairB_35 anchorRoot
      (10^1100) smallPairClosure_35 (witnesses.drop 128)
      (destinations.drop 128) = true := by
    apply pairIndexedWitnessesCheckedBool_of_prefix_drop
      smallPairA_35 smallPairB_35 anchorRoot (10^1100) smallPairClosure_35 128
      (witnesses.drop 128) (destinations.drop 128)
      indexed_chunk01_checked
    simpa only [List.drop_drop, Nat.reduceAdd] using h002
  have h000 : pairIndexedWitnessesCheckedBool smallPairA_35 smallPairB_35 anchorRoot
      (10^1100) smallPairClosure_35 (witnesses.drop 0)
      (destinations.drop 0) = true := by
    apply pairIndexedWitnessesCheckedBool_of_prefix_drop
      smallPairA_35 smallPairB_35 anchorRoot (10^1100) smallPairClosure_35 128
      (witnesses.drop 0) (destinations.drop 0)
      indexed_chunk00_checked
    simpa only [List.drop_drop, Nat.reduceAdd] using h001
  simpa only [List.drop_zero] using h000



end D1Bound5
end
