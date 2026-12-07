-- Prove2me | Theorems.hex_34.hex_11.Thm_GlobalTheory_UnitaryToGl_transp_of_pairs
-- name    : GlobalTheory.UnitaryToGl.transp_of_pairs
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T02:20:42.70574+00:00
-- url     : https://prove2.me/theorems/341187b6-40f1-58f7-bf5e-e61072ef2adc
-- title:
--   Unitary To Gl: transp of pairs
-- statement:
--   The Unitary To Gl construction uses the transp of pairs property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/UnitaryRepresentativesExistVector.lean#L245-L264
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/UnitaryRepresentativesExistVector.lean#L245-L264

import Mathlib
import Definitions.hex_ef.hex_46.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_LengthPosOfPosDef
import Definitions.hex_b1.hex_75.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_AdjFormula
import Definitions.hex_50.hex_8b.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_ParamsEx
import Definitions.hex_cb.hex_aa.Def_Formalism_LocalToGlobal_IndefiniteReal_LinksStage
import Definitions.hex_d7.hex_51.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_AutomorphicForms__ExistsNormLeHeightPow_a73f111d375ada63
import Definitions.hex_f5.hex_5e.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_GaloisGeometry__HoweUnram_eefddb7069b11965
import Definitions.hex_e3.hex_9c.Def_Development_AbelianVarietyTheory_BlockTheory_TwistedDiscreteSeries_GaussianBinomialClosedForm
import Definitions.hex_1e.hex_28.Def_Development_AbelianVarietyTheory_Definitions_TwistedInnerProducts_SqNormIntegralFundamentalDomainEqL2NormSq
import Definitions.hex_0c.hex_35.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ActOfMemGfC
import Definitions.hex_6b.hex_2d.Def_Development_AbelianVarietyTheory_BlockTheory_TwistedDiscreteSeries_RaisingLoweringOperators
import Definitions.hex_59.hex_41.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_TranslateMemCoefLatFn
import Definitions.hex_40.hex_be.Def_Development_AbelianVarietyTheory_Definitions_Foundations_ForallEventuallyFinLocIff
import Definitions.hex_5c.hex_a6.Def_Development_AbelianVarietyTheory_Definitions_TwistedInnerProducts_RealLowestKTypeCoeffSquareIntegrable
import Definitions.hex_e4.hex_85.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_IsKHwMap
import Definitions.hex_e8.hex_a5.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ScalarWeightSum
import Definitions.hex_3d.hex_ab.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_UnitaryRepresentativesExistVector
import Theorems.hex_57.hex_f2.Thm_GlobalTheory_SplitCentral_hinj

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.MainNotions.S MeasureTheory IsDedekindDomain NumberField Matrix
open Formalism.L2.Theta Formalism.L2.DIV Formalism.L2.Indef
open Formalism.IndefR.Lev Formalism.IndefR.Mult Formalism.IndefR.Datum Formalism.IndefR.Cx Formalism.IndefR.Links
open scoped TensorProduct InnerProductSpace
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory.DownLift
open GlobalTheory GlobalTheory.UnitaryToGl
open MvPolynomial
open Formalism.IndefR.Links (PolF)
open Classical
noncomputable section
variable {D : D7} {m n : ℕ}
variable {K W : Type} [Group K] [AddCommGroup W] [Module ℂ W] (w : GlobalTheory.ExportSeries.Weight D n)
  (BS : GlobalTheory.ExportSeries.GLR D n) (r : K →* GlobalTheory.ExportSeries.GLR D n) (ρ : K →* Module.End ℂ W)
variable {w BS r ρ}

theorem GlobalTheory.UnitaryToGl.transp_of_pairs {ψ : W →ₗ[ℂ] PolF D m n} (hinj : Function.Injective ψ) (hψ : IsEqv w BS r ρ ψ)
    {O : Module.End ℂ (PolF D m n)}
    (h : ∀ φ : W →ₗ[ℂ] PolF D m n, IsEqv w BS r ρ φ → ∀ x, ∃ y, ψ y = O (ψ x) ∧ φ y = O (φ x)) :
    Transp w BS r ρ O := by sorry
