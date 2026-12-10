-- Prove2me | solution 1 for GlobalTheory.BesMean.theta_flBF
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-10T11:18:16.968389+00:00
-- url     : https://prove2.me/submissions/2ab80319-639b-4465-b99e-220c3f784283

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
import Theorems.hex_f5.hex_63.Thm_GlobalTheory_AbLaw_FromCube_weil
import Theorems.hex_ba.hex_76.Thm_GlobalTheory_IndefiniteRowSideFullHecke_WordMatrixSeminorms_ThetaGrowth_at
import Theorems.hex_be.hex_5d.Thm_GlobalTheory_Unf_Flat_flatLaw
import Theorems.hex_76.hex_da.Thm_GlobalTheory_Unf_base_point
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
theorem _root_.solution (hΦ : IsThetaFunO ψ B.V J.W Φ) : IsThetaFunO ψ B.V₀ J.W₀ (flBF s Φ) := by
  obtain ⟨hb, -, hx, -⟩ := GlobalTheory.Unf.base_point D J.W J.W₀ ρ J.d
  have h := (GlobalTheory.Unf.Flat.flatLaw D ψ s.weil.std B.V B.V₀ J.W J.W₀ ρ ρ B.d J.d s.vS s.vT s.vU J.d.e hb.1
    (yZero B.V₀ ρ (vecB B.o B.ζ)) Φ hΦ).2
  rw [← hx] at h
  exact h
end GlobalTheory.BesMean
