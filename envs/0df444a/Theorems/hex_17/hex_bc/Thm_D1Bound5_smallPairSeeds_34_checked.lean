-- Prove2me | Theorems.hex_17.hex_bc.Thm_D1Bound5_smallPairSeeds_34_checked
-- name    : D1Bound5.smallPairSeeds_34_checked
-- status  : Proved
-- author  : @tp
-- created : 2026-10-24T01:28:28.596997+00:00
-- url     : https://prove2.me/theorems/17bc7701-3012-4724-ad72-61aafc73dffc
-- title:
--   Small Pair Seeds 34 checked
-- statement:
--   Auxiliary result `smallPairSeeds_34_checked` in the proof of the bound five for Diophantine D(1) sets in imaginary quadratic integer rings. The formal statement specifies its hypotheses and conclusion; a mathematical prose description remains to be supplied.
-- source:
--   D1Bound5/SmallPairGraphArithmetic34.lean, lines 8-11, SHA-256 4fd515feae97b8be9538890f102e6379da84a749b5ea6b0ffea89e5e7e28cbc9. Project: https://github.com/tomislav-math/d1-bound5-lean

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
import Mathlib.Data.List.Range
import Mathlib.Data.ZMod.Basic
import Mathlib.LinearAlgebra.Dimension.Free
import Mathlib.NumberTheory.NumberField.InfinitePlace.TotallyRealComplex
import Mathlib.NumberTheory.NumberField.Norm
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring
import Definitions.hex_80.hex_b8.Def_D1Bound5_PairExtensionCore_Definitions
import Definitions.hex_a3.hex_06.Def_D1Bound5_PairSeedDisks_Definitions
import Definitions.hex_aa.hex_b6.Def_D1Bound5_SmallPairGraphInputs34_Definitions_001
import Definitions.hex_66.hex_40.Def_D1Bound5_SmallPairGraphInputs34_Definitions_002

section
namespace D1Bound5
set_option maxRecDepth 100000
set_option maxHeartbeats 0

theorem _root_.D1Bound5.smallPairSeeds_34_checked :
    pairSeedsCoveredBool smallPairA_34 smallPairB_34
      seedRootDisk_1_2 smallPairClosure_34 = true := by sorry





end D1Bound5
end
