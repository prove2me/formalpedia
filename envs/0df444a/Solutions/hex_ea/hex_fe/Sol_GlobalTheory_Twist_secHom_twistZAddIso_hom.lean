-- Prove2me | solution 1 for GlobalTheory.Twist.secHom_twistZAddIso_hom
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-12-03T05:28:04.654019+00:00
-- url     : https://prove2.me/submissions/079f8dc3-f6f8-49fe-943d-a15240f1c0fb

import Mathlib
import Definitions.hex_ef.hex_f1.Def_Development_AbelianVarietyTheory_Definitions_QuasicoherentCohomology_IsQuasicoherentOfLocallyIso
import Definitions.hex_e1.hex_5c.Def_Development_AbelianVarietyTheory_Definitions_QuasicoherentCohomology_TopologicalKrullDimLeOfIrreducibleCloseds
import Definitions.hex_39.hex_d0.Def_Development_AbelianVarietyTheory_Definitions_ThetaMetrics_ExistsSecNonzeroLocusEqOfLbIso
import Definitions.hex_b4.hex_ee.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_ThetaUnifAV
import Definitions.hex_c3.hex_d5.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_CocycleIdentityIso
import Definitions.hex_7b.hex_ff.Def_Development_AbelianVarietyTheory_Definitions_QuasicoherentCohomology_PreservesFiniteColimitsTwistFunctor
import Theorems.hex_86.hex_1a.Thm_GlobalTheory_Twist_zcoord_twistZAddIso_hom_app

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open CategoryTheory AlgebraicGeometry TopologicalSpace Opposite
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open GlobalTheory.LB (resG_resG resG_self val_res le_iSup_inf unitMod homOfLinear isoOfLinear toMod
  resG_g_self resG_cocycle)
open GlobalTheory
open GlobalTheory.Twist
variable {X Y : Scheme.{0}} {F G H : X.Modules} {L M N : LB X}
variable {n m m' k k' l : ℤ}
namespace GlobalTheory.Twist
theorem _root_.solution (hL : L.IsLB) (σ : LB.Sec (lbZPow L m)) (h : n + m = k) :
    secHom (twistZ F L n) σ ≫ (twistZAddIso F hL h).hom = mulSecOfEq F σ h :=
  zhom_ext fun V s i => by
    change zcoord ((twistZAddIso F hL h).hom.app V ((secHom (twistZ F L n) σ).app V s)) i = _
    have e : zcoord ((secHom (twistZ F L n) σ).app V s) i =
        resG X (inf_le_right : V ⊓ L.U i ≤ L.U i) (zfun σ i) • resM _ inf_le_left s := by
      rw [zcoord, coord_secHom_app, resM_smul, resM_resM, zfun, resG_resG, resG_resG]
    rw [zcoord_twistZAddIso_hom_app, e, zcoord_smul, zcoord_resM, resM_smul, resM_resM, resG_resG,
      resG_resG, resM_self, zcoord_mulSecOfEq_app]
end GlobalTheory.Twist
