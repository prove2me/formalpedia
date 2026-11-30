-- Prove2me | solution 1 for D1Bound5.PairLightPrepared45.right_checked
-- status  : ACCEPTED   (prove)
-- author  : @tp
-- created : 2026-10-24T02:14:53.43338+00:00
-- url     : https://prove2.me/submissions/b9a02430-cbe7-4a3c-b7b1-b75cba986aa6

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
import Definitions.hex_8f.hex_47.Def_D1Bound5_SmallPairGraphData45_Definitions_002
import Definitions.hex_1e.hex_93.Def_D1Bound5_SmallPairGraphData45_Definitions_005
import Definitions.hex_8d.hex_86.Def_D1Bound5_SmallPairLightData45_Definitions_001
import Definitions.hex_1f.hex_a0.Def_D1Bound5_SmallPairLightData45_Definitions_003
import Definitions.hex_af.hex_17.Def_D1Bound5_SmallPairLightData45_Definitions_004
import Definitions.hex_a8.hex_ab.Def_D1Bound5_SmallPairSieve_1_5_Definitions
import Theorems.hex_d9.hex_61.Thm_D1Bound5_PairLightAdaptivePrepared45_right_coverage_checked
import Theorems.hex_34.hex_7d.Thm_D1Bound5_PairLightAdaptivePrepared45_right_signatures_checked
import Theorems.hex_72.hex_e7.Thm_D1Bound5_PairLightPrepared45_rightVertices_eq
import Theorems.hex_4d.hex_d0.Thm_D1Bound5_PairLightPrepared45_right_coverage_checked
import Theorems.hex_3b.hex_52.Thm_D1Bound5_PairLightPrepared45_right_independent_checked
import Theorems.hex_c3.hex_07.Thm_D1Bound5_PairLightPrepared45_right_signatures_checked
import Theorems.hex_83.hex_27.Thm_D1Bound5_PairLightPrepared45_sieve_eq
import Theorems.hex_c1.hex_3f.Thm_D1Bound5_pairIndependentBool_of_light_selected_floor_certificate

section
namespace D1Bound5.PairLightPrepared45
set_option maxRecDepth 100000
set_option maxHeartbeats 0







theorem right_certificate_checked :
    pairLightSelectedFloorIndependentCertificateBool 1 5 sieve
      rightVertices rightCached rightRows = true := by
  unfold pairLightSelectedFloorIndependentCertificateBool
  exact Bool.and_eq_true_iff.mpr ⟨right_coverage_checked,
    Bool.and_eq_true_iff.mpr ⟨right_signatures_checked, right_independent_checked⟩⟩

end D1Bound5.PairLightPrepared45
end

section
/- Preserved body from D1Bound5.SmallPairGraphInputs45; original SHA256 e005e2e8cd75649429508b44f8449f6119b1af70789808e26eb05b3deea835d1. -/

namespace D1Bound5
set_option maxRecDepth 100000

open QuadInt








namespace PairGraphPrepared45



end PairGraphPrepared45
end D1Bound5

/- Preserved body from D1Bound5.SmallPairGraphArithmetic45; original SHA256 3a94fa935fa21ad5943c323eba44b6f35df957553b7d8649176809e361d51776. -/

namespace D1Bound5
set_option maxRecDepth 100000
set_option maxHeartbeats 0







end D1Bound5

/- Preserved body from D1Bound5.SmallPairGraphWitnessData45; original SHA256 5f07a239e6e5d926162b0a89c88c4e5e19bf9ed2c077da34499a3eaf01573086. -/

namespace D1Bound5.PairGraphPrepared45
set_option maxRecDepth 100000









end D1Bound5.PairGraphPrepared45

/- Preserved body from D1Bound5.SmallPairGraphClosure45; original SHA256 a8e126e0ea71de1ea4fb613714cd6df1bb0f1f365d315068cb7ca1965805c4b5. -/

namespace D1Bound5
set_option maxRecDepth 100000
set_option maxHeartbeats 0

open PairGraphPrepared45





end D1Bound5

/- Preserved body from D1Bound5.SmallPairRawSelectedData45; original SHA256 65ac4f5dfac9d6e9fbbc457210c34487e3fe2bc52c553f1bf2e8620e0971f157. -/

namespace D1Bound5.PairSelectedPrepared45
set_option maxRecDepth 100000









end D1Bound5.PairSelectedPrepared45

/- Preserved body from D1Bound5.SmallPairLightAssembly45; original SHA256 ca0792cbca80dc647182dd3f457cd828d94bd590ac4a226175f3d673683d7b8c. -/

namespace D1Bound5.PairLightPrepared45
set_option maxRecDepth 100000
set_option maxHeartbeats 0













theorem rightCached_eq :
    rightCached = PairSelectedPrepared45.rightCached.map pairLightCachedCoordinates := by
  rfl

theorem rightRows_eq : rightRows = PairSelectedPrepared45.rightRows := by
  rfl

theorem _root_.solution :
    pairIndependentBool smallPairSieve_1_5 (pairSplitByMask smallPairLarge_45 PairGraphPrepared45.colors).2 = true := by
  apply pairIndependentBool_of_light_selected_floor_certificate (by decide) smallPairSieve_1_5
    (pairSplitByMask smallPairLarge_45 PairGraphPrepared45.colors).2 PairSelectedPrepared45.rightCached PairSelectedPrepared45.rightRows
  rw [← sieve_eq, ← rightVertices_eq, ← rightCached_eq, ← rightRows_eq]
  exact right_certificate_checked

end D1Bound5.PairLightPrepared45

/- Preserved body from D1Bound5.SmallPairGraphTriangle45; original SHA256 350e1602c0b0fbb99542419ef70a981c0070ba309dfe2268bd9f355a70eb5aaa. -/

namespace D1Bound5
set_option maxRecDepth 100000



end D1Bound5

/- Preserved body from D1Bound5.SmallPairGraphData45; original SHA256 0932d1428f25bf1fbddb795e60ed173381edd6d1ae54456d0fbf29b9282010db. -/
end
