-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.Ar.Kill.dxFirst
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-29T10:34:54.139454+00:00
-- url     : https://prove2.me/submissions/cda5cc6c-caca-4fa3-9c45-b257c0bf3c94

import Mathlib
import Definitions.hex_f5.hex_30.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_ToFirst
import Definitions.hex_11.hex_5f.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_UniformisationConclusion
import Definitions.hex_4c.hex_86.Def_Development_AbelianVarietyTheory_Proofs_RingsOfIntegers_GermPointsNoConstantTermFirstZero
import Definitions.hex_1a.hex_04.Def_Development_AutomorphicSpectrum_Proofs_AlgebraProofs_FormalModuleActionLawsStatement
import Definitions.hex_66.hex_0d.Def_Development_AutomorphicSpectrum_Proofs_AlgebraProofs_MultiplicationByPFactorsFrobeniusStatement
import Definitions.hex_b9.hex_18.Def_Development_AutomorphicSpectrum_Proofs_AlgebraProofs_PowOneSeriesPFormulaStatement
import Definitions.hex_ac.hex_f7.Def_Development_AutomorphicSpectrum_Proofs_AlgebraProofs_PowerSeriesPowPFrobeniusStatement
import Definitions.hex_a3.hex_19.Def_Development_AutomorphicSpectrum_Proofs_AlgebraProofs_AlphaKernelDerivativeVanishes
import Theorems.hex_47.hex_27.Thm_GlobalTheory_CompanionTheory_Ar_Kill_no_constant_evaluation_triple
import Theorems.hex_1f.hex_11.Thm_GlobalTheory_CompanionTheory_Ar_Kill_partial_derivative_first_evaluation
import Theorems.hex_7c.hex_c8.Thm_GlobalTheory_CompanionTheory_Ar_Kill_evaluation_zero_first_variable
import Theorems.hex_3d.hex_68.Thm_GlobalTheory_CompanionTheory_Ar_Conj_IsMapOf_trans
import Theorems.hex_aa.hex_a1.Thm_GlobalTheory_DerivEndo_cc_ev
import Theorems.hex_b7.hex_78.Thm_GlobalTheory_DerivEndo_ev_C
import Theorems.hex_ac.hex_4d.Thm_GlobalTheory_DerivEndo_ev_mul
import Theorems.hex_e6.hex_ba.Thm_GlobalTheory_DerivEndo_ev_sum
import Theorems.hex_69.hex_ac.Thm_GlobalTheory_DerivEndo_noConst_one
import Theorems.hex_85.hex_1a.Thm_PositivityTheory_HtPt_Ca_cc_ev
import Theorems.hex_65.hex_7d.Thm_PositivityTheory_HtPt_Cb_scl_apply
import Theorems.hex_ee.hex_9b.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_Germ_ev_C
import Theorems.hex_96.hex_18.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_Germ_ev_mul
import Theorems.hex_95.hex_6e.Thm_ReciprocityTheory_ChartRestriction_G_TB_ChartChgPfTP_ev_C
import Theorems.hex_3a.hex_7b.Thm_ReciprocityTheory_ChartRestriction_G_TB_ChartChgPfTP_ev_mul
import Theorems.hex_3a.hex_0d.Thm_ReciprocityTheory_ChartRestriction_G_TB_ChartChgPfTP_ev_sum
import Theorems.hex_43.hex_78.Thm_ReciprocityTheory_ChartRestriction_G_TB_LogPf_CZ_pt
import Theorems.hex_36.hex_f7.Thm_ReciprocityTheory_ChartRestriction_G_TB_LogPf_cc_ev
import Theorems.hex_97.hex_51.Thm_ReciprocityTheory_ChartRestriction_G_TB_LogPf_ev_C
import Theorems.hex_03.hex_e4.Thm_ReciprocityTheory_ChartRestriction_G_TB_LogPf_ev_mul
import Theorems.hex_e3.hex_44.Thm_ReciprocityTheory_ChartRestriction_G_TB_LogPf_ev_sum
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] PositivityTheory.HtPt.Cb.scl_apply



set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor Formalism.L2.Pj Formalism.MainNotions.ModuliIntegralCharts.H1 GlobalTheory.CompanionTheory.Ar.Crv GlobalTheory.CompanionTheory.Ar.Conj
open scoped CategoryTheory.Obj
attribute [local instance] Over.cartesianMonoidalCategory
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Kill
open MvPowerSeries ReciprocityTheory.ChartRestriction.G.Geo.Tor.Germ GlobalTheory.DerivEndo
variable {R : Type} [CommRing R] {d : ℕ}
namespace GlobalTheory.CompanionTheory.Ar.Kill
theorem _root_.solution (u : Fin d → R) (h : PS R 2 d) (b : Pt R 3 d) (hb0 : ∀ l, constantCoeff (b l) = 0)
    (hb : ∀ i l, pderiv R ((0 : Fin 3), i) (b l) = 0) :
    ∑ i, C (u i) * ev (n := 2) ![0, pt R d 0, pt R d 1]
        (pderiv R ((0 : Fin 3), i) (ev (n := 3) ![pt R d 0, b] h)) =
      ev (n := 2) ![fun l => ev (n := 2) ![0, pt R d 0, pt R d 1] (b l)]
        (∑ i, C (u i) * ev (n := 1) ![0, pt R d 0] (pderiv R ((0 : Fin 2), i) h)) := by
  have nb : NoConst (![fun l => ev (n := 2) ![0, pt R d 0, pt R d 1] (b l)] : Fin 1 → Pt R 2 d) :=
    noConst_one fun l => (GlobalTheory.DerivEndo.cc_ev no_constant_evaluation_triple _).trans (hb0 l)
  simp only [partial_derivative_first_evaluation _ b hb0 hb, evaluation_zero_first_variable _ b hb0]
  rw [GlobalTheory.DerivEndo.ev_sum nb]
  simp only [GlobalTheory.DerivEndo.ev_mul nb, GlobalTheory.DerivEndo.ev_C]
end GlobalTheory.CompanionTheory.Ar.Kill
