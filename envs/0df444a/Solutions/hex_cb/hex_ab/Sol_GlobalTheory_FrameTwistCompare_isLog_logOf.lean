-- Prove2me | solution 1 for GlobalTheory.FrameTwistCompare.isLog_logOf
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-29T10:47:27.274445+00:00
-- url     : https://prove2.me/submissions/afa5e52f-ed0c-4281-ab3d-8f807c5eaa20

import Mathlib
import Definitions.hex_fc.hex_bd.Def_Development_AbelianVarietyTheory_BlockTheory_JetGauges_ScaledBilinearLog
import Definitions.hex_8b.hex_01.Def_Formalism_SharpRestriction_Divisibility_GeneratorPowers_CIndFrFix
import Definitions.hex_c4.hex_8f.Def_Formalism_SharpRestriction_Divisibility_GeneratorPowers_FBIdSy
import Definitions.hex_1e.hex_ce.Def_Formalism_SharpRestriction_Divisibility_GeneratorPowers_ThetaSwapFirstTwo
import Definitions.hex_05.hex_68.Def_Formalism_SharpRestriction_Divisibility_GeneratorPowers_PrimUniqPf
import Definitions.hex_30.hex_c8.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_AbelianSchemeGerms
import Definitions.hex_53.hex_fd.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_TaylorDiscriminants_WickVanishing_IntegralFamilyPointZero
import Definitions.hex_8f.hex_fc.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_TaylorDiscriminants_WickVanishing_ExpLaw
import Definitions.hex_f2.hex_74.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_TaylorDiscriminants_WickVanishing_CalcExp
import Definitions.hex_98.hex_56.Def_Development_AbelianVarietyTheory_Proofs_AbelianSchemeLawProofs_GlobalFnsHolds
import Definitions.hex_cc.hex_b5.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_PsJetTwistedSeriesOfLeOne
import Theorems.hex_83.hex_56.Thm_GlobalTheory_FrameTwistCompare_lin_eq_coeff
import Theorems.hex_0c.hex_c1.Thm_Formalism_FG_InjVAux_HasOrd_add
import Theorems.hex_90.hex_70.Thm_GlobalTheory_restrictPoints_val
import Theorems.hex_c4.hex_c1.Thm_ReciprocityTheory_ChartRestriction_G_DVR_HasGen_add
import Theorems.hex_43.hex_78.Thm_ReciprocityTheory_ChartRestriction_G_TB_LogPf_CZ_pt
import Theorems.hex_3d.hex_39.Thm_ReciprocityTheory_ChartRestriction_G_TB_LogPf_addPt
import Theorems.hex_30.hex_cb.Thm_ReciprocityTheory_ChartRestriction_G_TB_LogPf_cc_om
import Theorems.hex_ee.hex_1c.Thm_ReciprocityTheory_ChartRestriction_G_TB_LogPf_constantCoeff_prim
import Theorems.hex_bd.hex_3e.Thm_ReciprocityTheory_ChartRestriction_G_TB_LogPf_logOf_add
import Theorems.hex_80.hex_35.Thm_ReciprocityTheory_ChartRestriction_G_TB_LogPf_pderiv_logOf
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GlobalTheory.restrictPoints_val



set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.FrameTwistCompare
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Geo.Tor Formalism.L2.Pj
open ReciprocityTheory.ChartRestriction.G.Geo.Tor.Germ (PS Pt ev pt comp1 FGLaw FB)
open ReciprocityTheory.ChartRestriction.G.TB (dLin)
open ReciprocityTheory.ChartRestriction.G.TB.LogPf (logOf CZ)
open Formalism.MainNotions.ModuliIntegralCharts.H1 Formalism.MainNotions.ModuliIntegralCharts.H1.CIndFrFix
open GlobalTheory.IndefiniteRowSideFullHecke.ScaledBilinearLog
attribute [local instance] Over.cartesianMonoidalCategory
open MvPowerSeries
variable {S : Type} [CommRing S]
variable {n d : ℕ}
variable {c : Fin d → Fin d → S} {P Q : Pt S n d}
variable [Algebra ℚ S]
namespace GlobalTheory.FrameTwistCompare
theorem _root_.solution (G : FGLaw S d) : IsLog G (logOf G) := by
  refine ⟨fun i => TB.LogPf.constantCoeff_prim _, ?_, ?_⟩
  · refine Matrix.ext fun i j => ?_
    have h := congrArg constantCoeff (TB.LogPf.pderiv_logOf G i j)
    have h2 := congrFun (congrFun (TB.LogPf.cc_om G) i) j
    simp only [Matrix.map_apply] at h2
    rw [h2] at h
    exact (lin_eq_coeff _ _).symm.trans h
  · funext i
    show ev (n := 2) ![G.add (pt S d 0) (pt S d 1)] (logOf G i) =
      ev (n := 2) ![pt S d 0] (logOf G i) + ev (n := 2) ![pt S d 1] (logOf G i)
    rw [TB.LogPf.addPt]
    exact TB.LogPf.logOf_add G i
end GlobalTheory.FrameTwistCompare
