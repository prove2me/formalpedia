-- Prove2me | solution 1 for GlobalTheory.HTBetti.coe_toUJ
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-29T20:56:41.960443+00:00
-- url     : https://prove2.me/submissions/0df2e1cc-179d-4adb-a869-0acaf17fc08e

import Mathlib
import Definitions.hex_c6.hex_60.Def_Development_AbelianVarietyTheory_Definitions_GaloisGeometry_FinrankPartTrivialMulRel
import Definitions.hex_d5.hex_9c.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_FinrankGroupCohomologyFunRep
import Definitions.hex_82.hex_77.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HermitianCongrOfPositiveIndexEq
import Definitions.hex_f9.hex_88.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_BijectiveRealTensorToProdMatrixAlgebrasInfPlaces
import Definitions.hex_90.hex_5a.Def_Development_AbelianVarietyTheory_Definitions_Divisors_JmMulJm
import Definitions.hex_ef.hex_68.Def_Development_AbelianVarietyTheory_Definitions_GaloisGeometry_RealPointsToUnitaryGroupVal

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField Matrix GlobalTheory.LKTrip GlobalTheory.Mt.Adelic ReciprocityTheory.ChartRestriction.DS GlobalTheory.Kg
open scoped TensorProduct Matrix.Norms.L2Operator
open GlobalTheory GlobalTheory.HTBetti
variable {p : ℕ} [Fact p.Prime] (G : HTGroup p)
namespace GlobalTheory.HTBetti
theorem _root_.solution (h : PosSim G) (g : G.GR) :
    ((toUJ G h g : UJfam (eps G)) : (MatT (InfinitePlace G.F) G.n)ˣ) = realPointsToUnitaryGroup G g := rfl
end GlobalTheory.HTBetti
