-- Prove2me | Theorems.hex_3e.hex_81.Thm_GlobalTheory_RealCoefSq_exists_coef_sq
-- name    : GlobalTheory.RealCoefSq.exists_coef_sq
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-12-04T07:07:39.596969+00:00
-- url     : https://prove2.me/theorems/3e813e81-574a-50f8-a165-c7e6128e3636
-- title:
--   Real Coef Sq: exists coef sq
-- statement:
--   The Real Coef Sq construction uses the exists coef sq property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/LowestKTypeCoefficientsSqIntegrable.lean#L221-L254
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/LowestKTypeCoefficientsSqIntegrable.lean#L221-L254

import Mathlib
import Definitions.hex_5c.hex_a6.Def_Development_AbelianVarietyTheory_Definitions_TwistedInnerProducts_RealLowestKTypeCoeffSquareIntegrable
import Definitions.hex_e0.hex_66.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsIsFdegSmulOfIsDS
import Definitions.hex_e4.hex_77.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsIsMeasLevW
import Definitions.hex_ed.hex_72.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_AutomorphicForms__FormalDegreeCompactDualIff_d708c1b4fa6cfda8
import Definitions.hex_f4.hex_49.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_DiscreteSeriesUnitary__SubmatrixMemUJsetIff_2a19d0d76c348cec
import Definitions.hex_1a.hex_d2.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_HaarUpqHasOmegaDensity
import Definitions.hex_3d.hex_45.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_OmegaDensityUpqUniqueAndSmulStatement
import Definitions.hex_c4.hex_cf.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IntegralEqClassSumOfHom
import Definitions.hex_6d.hex_75.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_CdScaleIsTrueScale
import Definitions.hex_64.hex_e1.Def_Formalism_RealPlaceAnalysis_RealPlaceTaylor_ModularCharacterEqOneOnExpHermitian
import Definitions.hex_5e.hex_ae.Def_Formalism_LocalToGlobal_IndefiniteReal_ExistsChosenExtremalVector
import Definitions.hex_d1.hex_18.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_LowestKTypeCoefficientsSqIntegrable
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.MainNotions.S MeasureTheory IsDedekindDomain NumberField Matrix
open Formalism.L2.Theta Formalism.L2.DIV Formalism.L2.Indef Formalism.DivisionValues
open Formalism.IndefR Formalism.IndefR.Links Formalism.IndefR.Lev Formalism.IndefR.Mult Formalism.IndefR.Datum Formalism.IndefR.Cx
open scoped TensorProduct InnerProductSpace
open GlobalTheory.LiftRows
attribute [local instance] Formalism.BasicNotions.Host.cmStar
noncomputable section
open GlobalTheory GlobalTheory.RealCoefSq
open GlobalTheory.AdelicScalar
variable {D : D7} {W : HSp D} {S : D.what₂.Tau → SPar}

theorem GlobalTheory.RealCoefSq.exists_coef_sq (M : DSModel W S) (ρ : D.what₂.Tau)
    (hn : (W.sig (tauE D ρ)).1 + (W.sig (tauE D ρ)).2 = W.rank) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ Fr : Frames W, IsFrames W Fr → ∀ mR : Measure (Upq W ρ), Lev.IsMinf mR →
      ∀ v : M.H ρ, ‖v‖ = 1 →
        Integrable (fun b => ‖⟪v, M.rep ρ (realMat W Fr ρ b) v⟫_ℂ‖ ^ 2) mR ∧
          ∫ b, ‖⟪v, M.rep ρ (realMat W Fr ρ b) v⟫_ℂ‖ ^ 2 ∂mR = δ := by sorry
