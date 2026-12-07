-- Prove2me | solution 1 for PositivityTheory.LocInh.tie_o
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T20:32:29.964644+00:00
-- url     : https://prove2.me/submissions/eedc9d51-1bf2-4ea9-994b-c7063ca810d8

import Mathlib
import Definitions.hex_8c.hex_b8.Def_Development_WeilBound_CoreStatements_CrystallinePeriodRings_LocTied6
import Definitions.hex_ad.hex_fe.Def_Development_WeilBound_CoreStatements_CrystallinePeriodRings_AinfMapSurjective
import Definitions.hex_f8.hex_16.Def_Development_WeilBound_CoreStatements_CrystallinePeriodRings_PhiGalCris
import Definitions.hex_09.hex_f1.Def_Development_WeilBound_CoreStatements_CrystallinePeriodRings_InstCommRingBcris
import Definitions.hex_74.hex_ee.Def_Development_WeilBound_CoreStatements_CrystallinePeriodRings_MaximalIdealEqSpanT
import Theorems.hex_99.hex_49.Thm_PositivityTheory_LocInh_tie_qD
import Theorems.hex_2b.hex_49.Thm_GroundTheory_PAdicHodge_eq_algClToBdR
import Theorems.hex_9d.hex_bc.Thm_PositivityTheory_LocInh_frob_oD_apply


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open PositivityTheory PositivityTheory.LocInh
open GroundTheory.PAdicHodge Formalism Formalism.BasicNotions Formalism.BasicNotions.Loc
variable {l : ℕ} [Fact l.Prime] {P : LocPrime l} {AI : LocAinf l P}
variable (T : LocTied6 l P AI)
namespace PositivityTheory.LocInh
theorem _root_.solution (x : Om l) : T.eD (algebraMap (Om l) P.R.BdR x) = oD l x := by
  choose y hy hθ using T.om
  have hj := IsPerfectoidField.algebraMap_bDeRham_injective (K := ℂ_[l]) (p := l)
  let f : Om l →ₐ[ℚ_[l]] Per6.BdRp l :=
    { toFun := y
      map_one' := hj (by rw [← hy, map_one, map_one, map_one])
      map_mul' := fun a b => hj (by rw [← hy, map_mul, map_mul, map_mul, hy, hy])
      map_zero' := hj (by rw [← hy, map_zero, map_zero, map_zero])
      map_add' := fun a b => hj (by rw [← hy, map_add, map_add, map_add, hy, hy])
      commutes' := fun q => hj (by
        rw [← hy, ← IsScalarTower.algebraMap_apply, tie_qD, frob_oD_apply, AlgHom.commutes]) }
  have hf : f = algClToBdR l := eq_algClToBdR l f hθ
  rw [hy, frob_oD_apply, ← hf]
  rfl
end PositivityTheory.LocInh
