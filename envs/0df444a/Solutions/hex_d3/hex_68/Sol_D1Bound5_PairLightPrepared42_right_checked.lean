-- Prove2me | solution 1 for D1Bound5.PairLightPrepared42.right_checked
-- status  : ACCEPTED   (prove)
-- author  : @tp
-- created : 2026-10-24T02:14:47.304927+00:00
-- url     : https://prove2.me/submissions/4bf1087a-7071-4fac-a051-4e7ba0c9f77a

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
import Mathlib.Data.List.Range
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
import Definitions.hex_9b.hex_6d.Def_D1Bound5_SmallPairGraphData42_Definitions_003
import Definitions.hex_af.hex_3e.Def_D1Bound5_SmallPairGraphData42_Definitions_004
import Definitions.hex_7a.hex_fd.Def_D1Bound5_SmallPairGraphData42_Definitions_007
import Definitions.hex_09.hex_f6.Def_D1Bound5_SmallPairLightData42_Definitions_001
import Definitions.hex_5f.hex_05.Def_D1Bound5_SmallPairLightData42_Definitions_003
import Definitions.hex_01.hex_d0.Def_D1Bound5_SmallPairLightData42_Definitions_004
import Definitions.hex_d8.hex_1d.Def_D1Bound5_SmallPairSieve_1_3_Definitions
import Theorems.hex_0f.hex_74.Thm_D1Bound5_PairLightAdaptivePrepared42_right_coverage_checked
import Theorems.hex_94.hex_f6.Thm_D1Bound5_PairLightAdaptivePrepared42_right_signatures_checked
import Theorems.hex_82.hex_b4.Thm_D1Bound5_PairLightPrepared42_rightVertices_eq
import Theorems.hex_87.hex_34.Thm_D1Bound5_PairLightPrepared42_right_coverage_checked
import Theorems.hex_92.hex_af.Thm_D1Bound5_PairLightPrepared42_right_independent_checked
import Theorems.hex_b2.hex_e9.Thm_D1Bound5_PairLightPrepared42_right_signatures_checked
import Theorems.hex_f7.hex_6a.Thm_D1Bound5_PairLightPrepared42_sieve_eq
import Theorems.hex_c1.hex_3f.Thm_D1Bound5_pairIndependentBool_of_light_selected_floor_certificate

section
namespace D1Bound5.PairLightPrepared42
set_option maxRecDepth 100000
set_option maxHeartbeats 0







theorem right_certificate_checked :
    pairLightSelectedFloorIndependentCertificateBool 1 3 sieve
      rightVertices rightCached rightRows = true := by
  unfold pairLightSelectedFloorIndependentCertificateBool
  exact Bool.and_eq_true_iff.mpr ⟨right_coverage_checked,
    Bool.and_eq_true_iff.mpr ⟨right_signatures_checked, right_independent_checked⟩⟩

end D1Bound5.PairLightPrepared42
end

section
/- Preserved body from D1Bound5.SmallPairGraphInputs42; original SHA256 e751a5007e71d6837bdcdd3b8c93aacd9a20b359f3364e1165d9ae650d464a20. -/

namespace D1Bound5
set_option maxRecDepth 100000

open QuadInt








namespace PairGraphPrepared42



end PairGraphPrepared42
end D1Bound5

/- Preserved body from D1Bound5.SmallPairGraphArithmetic42; original SHA256 11d316a549a5c95b93a9ed98fc580dafac8bfeae3a40c435639662a2c047d64e. -/

namespace D1Bound5
set_option maxRecDepth 100000
set_option maxHeartbeats 0







end D1Bound5

/- Preserved body from D1Bound5.SmallPairGraphWitnessData42; original SHA256 709c0bd6914ee1c1181f151840da49be63f2fae2e4de4d163170b17c5dc72c11. -/

namespace D1Bound5.PairGraphPrepared42
set_option maxRecDepth 100000









end D1Bound5.PairGraphPrepared42

/- Preserved body from D1Bound5.SmallPairGraphClosure42; original SHA256 2f7911b205f189a4b5a1cc26fedf3608921021ba95e39dc0344768ee9a21263e. -/

namespace D1Bound5
set_option maxRecDepth 100000
set_option maxHeartbeats 0

open PairGraphPrepared42





end D1Bound5

/- Preserved body from D1Bound5.SmallPairRawSelectedData42; original SHA256 245fb4473f619e3d17a60299f8662a982d483bd8ab8f2abc1366b272dd797def. -/

namespace D1Bound5.PairSelectedPrepared42
set_option maxRecDepth 100000









end D1Bound5.PairSelectedPrepared42

/- Preserved body from D1Bound5.SmallPairLightAssembly42; original SHA256 60c90a5f9d67d181917899dbdbbad52af21334e0b65779e96864677d03075657. -/

namespace D1Bound5.PairLightPrepared42
set_option maxRecDepth 100000
set_option maxHeartbeats 0













theorem rightCached_eq :
    rightCached = PairSelectedPrepared42.rightCached.map pairLightCachedCoordinates := by
  rfl

theorem rightRows_eq : rightRows = PairSelectedPrepared42.rightRows := by
  rfl

theorem _root_.solution :
    pairIndependentBool smallPairSieve_1_3 (pairSplitByMask smallPairLarge_42 PairGraphPrepared42.colors).2 = true := by
  apply pairIndependentBool_of_light_selected_floor_certificate (by decide) smallPairSieve_1_3
    (pairSplitByMask smallPairLarge_42 PairGraphPrepared42.colors).2 PairSelectedPrepared42.rightCached PairSelectedPrepared42.rightRows
  rw [← sieve_eq, ← rightVertices_eq, ← rightCached_eq, ← rightRows_eq]
  exact right_certificate_checked

end D1Bound5.PairLightPrepared42

/- Preserved body from D1Bound5.SmallPairGraphTriangle42; original SHA256 91c579c9ca406a72e9bd3b12d424418d47a488728036d60bd1046b2dca9865fe. -/

namespace D1Bound5
set_option maxRecDepth 100000



end D1Bound5

/- Preserved body from D1Bound5.SmallPairGraphData42; original SHA256 fe2f13df896894ce55ebbe0d8a39f9ac40b2578d241debfd77f1b8603357b039. -/
end
