-- Prove2me | solution 1 for GlobalTheory.BesMean.ker_right
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-11T16:54:30.526066+00:00
-- url     : https://prove2.me/submissions/97aa2ff7-6cae-40e5-a9be-74a3160cc3e4

import Mathlib
import Definitions.hex_18.hex_56.Def_Development_AbelianVarietyTheory_Definitions_TwistedInnerProducts_PartFixed
import Definitions.hex_9c.hex_88.Def_Development_AbelianVarietyTheory_Definitions_TwistedInnerProducts_IsVacFOfIsVacVec
import Definitions.hex_7e.hex_05.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_UnitaryQuotientHeightComparableWittDecompositionStatement
import Definitions.hex_bd.hex_da.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_BesselToJacobiFlatMapEquivariant
import Definitions.hex_d5.hex_34.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_LintegralLeOfTsum
import Definitions.hex_a6.hex_19.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_UnitaryAdelicHeightWittEmbeddingLeConstMul
import Definitions.hex_02.hex_5a.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_UnitaryAdelicHeightOrthogonalEmbeddingLePow
import Definitions.hex_dc.hex_d7.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_WittAnisotropicGroupNormalizesFlagUnipotent
import Definitions.hex_4f.hex_58.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_RapidDecRTrans
import Definitions.hex_b0.hex_34.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_ContinuousFlatMapWeilRepresentationJoint
import Definitions.hex_5b.hex_3f.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_UnfoldingBasePointFourierJacobiGroup
import Definitions.hex_28.hex_73.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_FlatThetaMapsConvergeThetaFunctions
import Definitions.hex_68.hex_22.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_IsotropicUnipotentRadicalsRationalCocompact
import Definitions.hex_0e.hex_1e.Def_Development_AbelianVarietyTheory_PublishedTheorems_TwistedTraceFormula_UnifModGrowthOfIsUnifModerate
import Definitions.hex_96.hex_30.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_BesselMeanPeriodConvergesContinuous
import Theorems.hex_4e.hex_b9.Thm_GlobalTheory_BesMean_ptT_rat
import Theorems.hex_b6.hex_62.Thm_GlobalTheory_BesMean_heisO_zero_pt
import Theorems.hex_f3.hex_1c.Thm_GlobalTheory_BesMean_theta_flBF
import Theorems.hex_80.hex_2c.Thm_Formalism_FrobeniusOrbits_Cond_emb
import Theorems.hex_70.hex_69.Thm_Formalism_IndefR_FWT_IsChosenExtremalVector_norm
import Theorems.hex_a0.hex_73.Thm_Formalism_L2_Pj_FJ_FnVia_smul_apply
import Theorems.hex_e1.hex_30.Thm_Formalism_L2_Pj_IsCoreIso_trans
import Theorems.hex_f5.hex_07.Thm_Formalism_L2_Pj_MuVal_norm
import Theorems.hex_13.hex_10.Thm_Formalism_NormUnitaryCountingLemmas_Final_h2
import Theorems.hex_f5.hex_63.Thm_GlobalTheory_AbLaw_FromCube_weil
import Theorems.hex_22.hex_b5.Thm_GlobalTheory_ArcQ_ThMul_trans
import Theorems.hex_9b.hex_14.Thm_GlobalTheory_AscFlatEqui_flBF_equivariant
import Theorems.hex_6f.hex_49.Thm_GlobalTheory_IndefiniteRowSideFullHecke_WeilTwistColumns_TwistFactorAt_norm
import Theorems.hex_ba.hex_76.Thm_GlobalTheory_IndefiniteRowSideFullHecke_WordMatrixSeminorms_ThetaGrowth_at
import Theorems.hex_70.hex_2c.Thm_GlobalTheory_QuadSymbol_NormBaseChange_NormsEscape_trans
import Theorems.hex_00.hex_93.Thm_GlobalTheory_RowLev_Red_map_one
import Theorems.hex_cb.hex_c2.Thm_GlobalTheory_SmGL_IsSubquotient_trans
import Theorems.hex_ab.hex_eb.Thm_GlobalTheory_ThFr_Gauss_one_mem
import Theorems.hex_1b.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_trans
import Theorems.hex_02.hex_ef.Thm_ReciprocityTheory_L2DbarEstimates_Ck_d
import Theorems.hex_f8.hex_c2.Thm_ReciprocityTheory_L2DbarEstimates_norm


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta Formalism.IndefR Formalism.IndefR.Datum Formalism.IndefR.Links MeasureTheory IsDedekindDomain NumberField Matrix
open GlobalTheory.MixModel GlobalTheory.MixPer GlobalTheory.Grow GlobalTheory.Unf GlobalTheory.ChiGrid GlobalTheory.FunObj GlobalTheory.SepRows
open scoped TensorProduct
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory.Asc
open GlobalTheory GlobalTheory.BesMean
variable {D : D7} {ψ : AddChar (AF D.host.F) ℂ}
variable {ρ : ℕ} {B : BesL D ρ} {J : JacL D ρ} (s : StBF ψ B J) {Φ : WO B.V J.W → ℂ}
namespace GlobalTheory.BesMean
theorem _root_.solution (hΦ : IsThetaFunO ψ B.V J.W Φ) (h₀ : GA D B.A) {n : GA D J.W} (hn : n ∈ flagN J.d) (hnq : n ∈ GQ J.W)
    {h' : GA D J.W₀} (hhq : h' ∈ GQ J.W₀) (g : GA D J.W) :
    ‖ker s Φ h₀ (n * J.d.emb0 h' * g)‖ = ‖ker s Φ h₀ g‖ := by
  have hΨ := s.weil.om_pres (embA B.d B.o h₀, g) _ hΦ
  have hΞ := theta_flBF s hΨ
  have e : s.om (embA B.d B.o h₀, n * J.d.emb0 h' * g) Φ =
      s.om (embA B.d B.o 1, n * J.d.emb0 h') (s.om (embA B.d B.o h₀, g) Φ) := by
    rw [← Module.End.mul_apply, ← map_mul, Prod.mk_mul_mk, map_one, one_mul]
  have e2 : ((B.o.emb (1, 1), 1) : GA D B.V₀ × GA D J.W₀) = 1 := by
    rw [show ((1, 1) : GA D B.A × GA D B.L) = 1 from rfl, map_one]; rfl
  obtain ⟨δ, hδ⟩ := ptT_rat J.d B.V₀ (vecB B.o B.ζ) hnq
  have hψ := s.weil.std.1.2.1
  have hp : ‖star (psiFlag ψ J.d n)‖ = 1 := by rw [norm_star]; exact hψ _
  have h2 := (s.weil₀.om_pres (1, h') _ hΞ).quasi δ 0
  rw [add_zero, s.weil₀.om_aut 1 (one_mem _) h' hhq _ hΞ] at h2
  rw [ker, e, GlobalTheory.AscFlatEqui.flBF_equivariant D ψ ρ B J s _ hΨ 1 n hn h', e2, map_one, Module.End.one_apply,
    Pi.smul_apply, smul_eq_mul, norm_mul, hp, one_mul, opA, jacT, Pi.smul_apply, heisO_zero_pt, ← hδ, smul_eq_mul,
    norm_mul, hψ, one_mul]
  refine (congrArg norm h2).trans ?_
  rw [norm_mul, hψ, one_mul]
  rfl
end GlobalTheory.BesMean
