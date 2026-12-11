-- Prove2me | solution 1 for GlobalTheory.BesMean.ker_left
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-11T16:54:23.490872+00:00
-- url     : https://prove2.me/submissions/4abd6ad7-e26b-4cf6-aa1c-6bcf629ab8bc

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
import Theorems.hex_f3.hex_1c.Thm_GlobalTheory_BesMean_theta_flBF
import Theorems.hex_a0.hex_73.Thm_Formalism_L2_Pj_FJ_FnVia_smul_apply
import Theorems.hex_f5.hex_63.Thm_GlobalTheory_AbLaw_FromCube_weil
import Theorems.hex_9b.hex_14.Thm_GlobalTheory_AscFlatEqui_flBF_equivariant
import Theorems.hex_5b.hex_cf.Thm_GlobalTheory_IsGradedMap_id
import Theorems.hex_9a.hex_e6.Thm_GlobalTheory_MixModel_OrthDec_emb_mem_GQ
import Theorems.hex_0d.hex_d1.Thm_GlobalTheory_MixPer_jacT_one
import Theorems.hex_00.hex_93.Thm_GlobalTheory_RowLev_Red_map_one
import Theorems.hex_ab.hex_eb.Thm_GlobalTheory_ThFr_Gauss_one_mem
import Theorems.hex_02.hex_ef.Thm_ReciprocityTheory_L2DbarEstimates_Ck_d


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
theorem _root_.solution (hΦ : IsThetaFunO ψ B.V J.W Φ) {γ : GA D B.A} (hγ : γ ∈ GQ B.A) (h₀ : GA D B.A) (g : GA D J.W) :
    ‖ker s Φ (γ * h₀) g‖ = ‖ker s Φ h₀ g‖ := by
  have hΨ := s.weil.om_pres (embA B.d B.o h₀, g) _ hΦ
  have hΞ := theta_flBF s hΨ
  have e : s.om (embA B.d B.o (γ * h₀), g) Φ =
      s.om (embA B.d B.o γ, 1 * J.d.emb0 1) (s.om (embA B.d B.o h₀, g) Φ) := by
    rw [← Module.End.mul_apply, ← map_mul, Prod.mk_mul_mk, map_one, one_mul, one_mul, map_mul (embA B.d B.o)]
  have e1 : ((1, 1) : GA D B.V₀ × GA D J.W₀) = 1 := rfl
  have hp : ‖star (psiFlag ψ J.d 1)‖ = 1 := by rw [norm_star]; exact s.weil.std.1.2.1 _
  rw [ker, e, GlobalTheory.AscFlatEqui.flBF_equivariant D ψ ρ B J s _ hΨ γ 1 (one_mem _) 1, opA, jacT_one, e1, map_one,
    Module.End.one_apply, id, Pi.smul_apply, smul_eq_mul, norm_mul, hp, one_mul,
    s.weil₀.om_aut _ (B.o.emb_mem_GQ hγ (one_mem _)) 1 (one_mem _) _ hΞ]
  rfl
end GlobalTheory.BesMean
