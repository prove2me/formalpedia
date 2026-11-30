-- Prove2me | solution 1 for Formalism.MainNotions.ModuliIntegralCharts.H1.CIndFrFix2b.log_act
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-28T10:18:06.135462+00:00
-- url     : https://prove2.me/submissions/3059375c-600d-409e-b356-e54447a6dcc6

import Definitions.hex_8b.hex_01.Def_Formalism_SharpRestriction_Divisibility_GeneratorPowers_CIndFrFix
import Definitions.hex_1e.hex_ce.Def_Formalism_SharpRestriction_Divisibility_GeneratorPowers_ThetaSwapFirstTwo
import Definitions.hex_f2.hex_74.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_TaylorDiscriminants_WickVanishing_CalcExp
import Definitions.hex_c8.hex_0f.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_TaylorDiscriminants_WickVanishing_CalcAdd
import Definitions.hex_a0.hex_bb.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_TaylorDiscriminants_WickVanishing_ActLin
import Definitions.hex_8f.hex_fc.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_TaylorDiscriminants_WickVanishing_ExpLaw
import Definitions.hex_a0.hex_15.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_TaylorDiscriminants_WickVanishing_HomUniq
import Definitions.hex_11.hex_8f.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_TaylorDiscriminants_WickVanishing_PderivSecondEvFirstPointEqZero
import Definitions.hex_5d.hex_20.Def_Formalism_SharpRestriction_Divisibility_GeneratorPowers_ConstantCoeffAddSecondThird
import Theorems.hex_71.hex_9d.Thm_Formalism_MainNotions_ModuliIntegralCharts_H1_CIndFrFix2b_cc_logOf
import Theorems.hex_a1.hex_d2.Thm_Formalism_MainNotions_ModuliIntegralCharts_H1_CIndFrFix2b_dLin_lgv
import Theorems.hex_dc.hex_88.Thm_Formalism_MainNotions_ModuliIntegralCharts_H1_CIndFrFix2b_add_lgv
import Theorems.hex_38.hex_54.Thm_Formalism_MainNotions_ModuliIntegralCharts_H1_CIndFrFix2b_ev_lin
import Theorems.hex_43.hex_78.Thm_ReciprocityTheory_ChartRestriction_G_TB_LogPf_CZ_pt
import Theorems.hex_36.hex_3b.Thm_ReciprocityTheory_ChartRestriction_G_TB_LogPf_ev_X
import Theorems.hex_27.hex_f0.Thm_ReciprocityTheory_ChartRestriction_G_TB_LogPf_ev_ev
import Theorems.hex_62.hex_09.Thm_ReciprocityTheory_ChartRestriction_G_TB_WickVanishing_action_linear
import Theorems.hex_13.hex_ed.Thm_ReciprocityTheory_ChartRestriction_G_TB_WickVanishing_cc_comp1
import Theorems.hex_81.hex_79.Thm_ReciprocityTheory_ChartRestriction_G_TB_WickVanishing_composition_identity_point_right
import Theorems.hex_de.hex_1a.Thm_ReciprocityTheory_ChartRestriction_G_TB_WickVanishing_ev_X
import Theorems.hex_23.hex_8c.Thm_ReciprocityTheory_ChartRestriction_G_TB_WickVanishing_ev_ev
import Theorems.hex_b1.hex_9c.Thm_ReciprocityTheory_ChartRestriction_G_TB_WickVanishing_exp_add
import Theorems.hex_90.hex_ce.Thm_ReciprocityTheory_ChartRestriction_G_TB_WickVanishing_formal_exp_law
import Theorems.hex_5a.hex_a3.Thm_ReciprocityTheory_ChartRestriction_G_TB_WickVanishing_germComp1_germComp1_eq_substitute
import Theorems.hex_b8.hex_56.Thm_ReciprocityTheory_ChartRestriction_G_TB_WickVanishing_hasSubst_pts
import Theorems.hex_4a.hex_02.Thm_ReciprocityTheory_ChartRestriction_G_TB_WickVanishing_subst_exp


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
open Formalism Formalism.MainNotions Formalism.MainNotions.ModuliIntegralCharts Formalism.MainNotions.ModuliIntegralCharts.H1 Formalism.MainNotions.ModuliIntegralCharts.H1.CIndFrFix2b
open MvPolynomial Formalism.L2.Pj Formalism.MainNotions.ModuliIntegralCharts.H1.CIndFrFix ReciprocityTheory.ChartRestriction.G.TB
open ReciprocityTheory.ChartRestriction.G.Geo.Tor.Germ (PS Pt ev pt comp1 FGLaw FB)
variable {S : Type} [CommRing S] [Algebra ℚ S] {d : ℕ}
open ReciprocityTheory.ChartRestriction.G.TB.WickVanishing (ev_ev ev_X hasSubst_pts exp_add subst_exp)
namespace Formalism.MainNotions.ModuliIntegralCharts.H1.CIndFrFix2b
theorem _root_.solution {O : Type} [CommRing O] [StarRing O] (B : FB S d O) (a : O) (i : Fin d) :
    comp1 (lgv B.G) (B.A.act a) i = ∑ j, dLin (B.A.act a) i j • lgv B.G j := by
  obtain ⟨ε, hinv, -⟩ := WickVanishing.formal_exp_law S d B.G (lgv B.G) (cc_logOf B.G) (dLin_lgv B.G) (add_lgv B.G)
  have hlin := WickVanishing.action_linear S d O B (lgv B.G) ε (cc_logOf B.G) (dLin_lgv B.G) (add_lgv B.G) hinv a
  have hε0 : ∀ i, MvPowerSeries.constantCoeff (ε i) = 0 := hinv.1
  have hl0 : ∀ i, MvPowerSeries.constantCoeff (lgv B.G i) = 0 := cc_logOf B.G
  have hA0 : ∀ i, MvPowerSeries.constantCoeff (B.A.act a i) = 0 := B.A.const a
  have hAε : ∀ i, MvPowerSeries.constantCoeff (comp1 (B.A.act a) ε i) = 0 := WickVanishing.cc_comp1 _ _ hA0 hε0
  have e1 : comp1 (lgv B.G) (B.A.act a) = comp1 (comp1 (lgv B.G) (comp1 (B.A.act a) ε)) (lgv B.G) := by
    conv_lhs => rw [← WickVanishing.composition_identity_point_right (B.A.act a), ← hinv.2.2.1]
    rw [WickVanishing.germComp1_germComp1_eq_substitute _ _ _ hε0 hl0, WickVanishing.germComp1_germComp1_eq_substitute _ _ _ hAε hl0]
  rw [e1]
  show ev ![lgv B.G] (comp1 (lgv B.G) (comp1 (B.A.act a) ε) i) = _
  rw [hlin i, ev_lin _ _ hl0]
end Formalism.MainNotions.ModuliIntegralCharts.H1.CIndFrFix2b
