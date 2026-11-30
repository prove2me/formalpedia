-- Prove2me | solution 1 for D1Bound5.PairGraphPrepared17.indexed_checked
-- status  : ACCEPTED   (prove)
-- author  : @tp
-- created : 2026-10-24T02:53:56.402627+00:00
-- url     : https://prove2.me/submissions/66ee5afa-c2ee-4013-a769-2b4a7bec603c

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
import Definitions.hex_db.hex_33.Def_D1Bound5_SmallPairGraphInputs17_Definitions_001
import Definitions.hex_96.hex_fb.Def_D1Bound5_SmallPairGraphWitnessData17_Definitions_001
import Definitions.hex_f1.hex_b1.Def_D1Bound5_SmallPairGraphWitnessData17_Definitions_003
import Theorems.hex_88.hex_b7.Thm_D1Bound5_PairGraphPrepared17_indexed_chunk00_checked
import Theorems.hex_d9.hex_73.Thm_D1Bound5_PairGraphPrepared17_indexed_chunk01_checked
import Theorems.hex_af.hex_e0.Thm_D1Bound5_PairGraphPrepared17_indexed_chunk02_checked
import Theorems.hex_f7.hex_33.Thm_D1Bound5_PairGraphPrepared17_indexed_chunk03_checked
import Theorems.hex_f3.hex_b9.Thm_D1Bound5_PairGraphPrepared17_indexed_chunk04_checked
import Theorems.hex_24.hex_73.Thm_D1Bound5_PairGraphPrepared17_indexed_chunk05_checked
import Theorems.hex_98.hex_4f.Thm_D1Bound5_PairGraphPrepared17_indexed_coverage_checked
import Theorems.hex_30.hex_35.Thm_D1Bound5_pairClosureIndexedWitnessBool_of_checked_parts
import Theorems.hex_db.hex_0e.Thm_D1Bound5_pairIndexedWitnessesCheckedBool_of_prefix_drop

section
namespace D1Bound5
set_option maxRecDepth 100000
set_option maxHeartbeats 0

open PairGraphPrepared17

theorem _root_.solution :
    pairClosureIndexedWitnessBool smallPairA_17 smallPairB_17 anchorRoot
      (10^1100) smallPairClosure_17 witnesses destinations = true := by
  apply pairClosureIndexedWitnessBool_of_checked_parts
    smallPairA_17 smallPairB_17 anchorRoot (10^1100) smallPairClosure_17
    witnesses destinations indexed_coverage_checked
  have h006 : pairIndexedWitnessesCheckedBool smallPairA_17 smallPairB_17 anchorRoot
      (10^1100) smallPairClosure_17 (witnesses.drop 719) (destinations.drop 719) = true := by
    rfl
  have h005 : pairIndexedWitnessesCheckedBool smallPairA_17 smallPairB_17 anchorRoot
      (10^1100) smallPairClosure_17 (witnesses.drop 640)
      (destinations.drop 640) = true := by
    apply pairIndexedWitnessesCheckedBool_of_prefix_drop
      smallPairA_17 smallPairB_17 anchorRoot (10^1100) smallPairClosure_17 79
      (witnesses.drop 640) (destinations.drop 640)
      indexed_chunk05_checked
    simpa only [List.drop_drop, Nat.reduceAdd] using h006
  have h004 : pairIndexedWitnessesCheckedBool smallPairA_17 smallPairB_17 anchorRoot
      (10^1100) smallPairClosure_17 (witnesses.drop 512)
      (destinations.drop 512) = true := by
    apply pairIndexedWitnessesCheckedBool_of_prefix_drop
      smallPairA_17 smallPairB_17 anchorRoot (10^1100) smallPairClosure_17 128
      (witnesses.drop 512) (destinations.drop 512)
      indexed_chunk04_checked
    simpa only [List.drop_drop, Nat.reduceAdd] using h005
  have h003 : pairIndexedWitnessesCheckedBool smallPairA_17 smallPairB_17 anchorRoot
      (10^1100) smallPairClosure_17 (witnesses.drop 384)
      (destinations.drop 384) = true := by
    apply pairIndexedWitnessesCheckedBool_of_prefix_drop
      smallPairA_17 smallPairB_17 anchorRoot (10^1100) smallPairClosure_17 128
      (witnesses.drop 384) (destinations.drop 384)
      indexed_chunk03_checked
    simpa only [List.drop_drop, Nat.reduceAdd] using h004
  have h002 : pairIndexedWitnessesCheckedBool smallPairA_17 smallPairB_17 anchorRoot
      (10^1100) smallPairClosure_17 (witnesses.drop 256)
      (destinations.drop 256) = true := by
    apply pairIndexedWitnessesCheckedBool_of_prefix_drop
      smallPairA_17 smallPairB_17 anchorRoot (10^1100) smallPairClosure_17 128
      (witnesses.drop 256) (destinations.drop 256)
      indexed_chunk02_checked
    simpa only [List.drop_drop, Nat.reduceAdd] using h003
  have h001 : pairIndexedWitnessesCheckedBool smallPairA_17 smallPairB_17 anchorRoot
      (10^1100) smallPairClosure_17 (witnesses.drop 128)
      (destinations.drop 128) = true := by
    apply pairIndexedWitnessesCheckedBool_of_prefix_drop
      smallPairA_17 smallPairB_17 anchorRoot (10^1100) smallPairClosure_17 128
      (witnesses.drop 128) (destinations.drop 128)
      indexed_chunk01_checked
    simpa only [List.drop_drop, Nat.reduceAdd] using h002
  have h000 : pairIndexedWitnessesCheckedBool smallPairA_17 smallPairB_17 anchorRoot
      (10^1100) smallPairClosure_17 (witnesses.drop 0)
      (destinations.drop 0) = true := by
    apply pairIndexedWitnessesCheckedBool_of_prefix_drop
      smallPairA_17 smallPairB_17 anchorRoot (10^1100) smallPairClosure_17 128
      (witnesses.drop 0) (destinations.drop 0)
      indexed_chunk00_checked
    simpa only [List.drop_drop, Nat.reduceAdd] using h001
  simpa only [List.drop_zero] using h000



end D1Bound5
end
