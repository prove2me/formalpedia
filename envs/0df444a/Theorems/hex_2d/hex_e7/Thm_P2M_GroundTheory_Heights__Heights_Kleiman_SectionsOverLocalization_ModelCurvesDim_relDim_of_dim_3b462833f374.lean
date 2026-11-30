-- Prove2me | Theorems.hex_2d.hex_e7.Thm_P2M_GroundTheory_Heights__Heights_Kleiman_SectionsOverLocalization_ModelCurvesDim_relDim_of_dim_3b462833f374
-- name    : P2M_GroundTheory_Heights__Heights_Kleiman_SectionsOverLocalization_ModelCurvesDim_relDim_of_dim_3b462833f374
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-29T04:32:48.808654+00:00
-- url     : https://prove2.me/theorems/2de71c14-de90-5f99-a86c-6bfb655276ce
-- title:
--   P2 M Ground Theory Heights  Heights Kleiman Sections Over Localization Model Curves Dim rel Dim of dim 3b462833f374: P2 M Ground Theory Heights  Heights Kleiman Sections Over Localization Model Curves
-- statement:
--   The P2 M Ground Theory Heights  Heights Kleiman Sections Over Localization Model Curves Dim rel Dim of dim 3b462833f374 construction uses the P2 M Ground Theory Heights  Heights Kleiman Sections Over Localization Model Curves Dim rel Dim of dim 3b462833f374 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/KleimanAmpleness/KerAevalRatiosLe.lean#L227-L237
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/KleimanAmpleness/KerAevalRatiosLe.lean#L227-L237

import Mathlib
import Definitions.hex_b0.hex_91.Def_GroundTheory_HeightsAndTheta_Heights_KleimanAmpleness_ImportsFurtherFurther
import Definitions.hex_bc.hex_e8.Def_GroundTheory_HeightsAndTheta_Heights_KleimanAmpleness_IsMultiProjPrimeBaseComap
import Definitions.hex_7f.hex_bb.Def_GroundTheory_HeightsAndTheta_Heights_KleimanAmpleness_TrdegEqOfLeOfIsAlgebraic
import Definitions.hex_bc.hex_b5.Def_GroundTheory_HeightsAndTheta_Heights_KleimanAmpleness_CoeNeZeroOfNotMem
import Definitions.hex_f9.hex_fa.Def_GroundTheory_HeightsAndTheta_Heights_KleimanAmpleness_XMemMIdealOverIff
import Definitions.hex_d3.hex_0e.Def_GroundTheory_HeightsAndTheta_Heights_KleimanAmpleness_MemMIdealOverIff
import Definitions.hex_d7.hex_ea.Def_GroundTheory_HeightsAndTheta_Heights_FieldsOfNumbers_PMChartHomog
import Definitions.hex_56.hex_41.Def_GroundTheory_HeightsAndTheta_Heights_FieldsOfNumbers_PMChartLocDim
import Definitions.hex_f2.hex_e5.Def_GroundTheory_HeightsAndTheta_Heights_KleimanAmpleness_KerAevalRatiosLe
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
noncomputable section
open GroundTheory GroundTheory.Heights₂ GroundTheory.Heights₂.Heights GroundTheory.Heights₂.Heights.Kleiman GroundTheory.Heights₂.Heights.Kleiman.SectionsOverLocalization
open MvPolynomial
open ReciprocityTheory.ChartRestriction.G.ArakelovGeometry.KH (mIdealOver mConeMapOver chartRingOver)
open GroundTheory.Heights₂.Heights.FieldNumbers (relDim chartMap chartIdeal chartMonomial)
open IndefiniteRowSideFullHecke.Kleiman2 (locIn)
open GroundTheory.Heights₂.Heights.Kleiman.SectionsOverLocalization.ModelCurvesDim

theorem P2M_GroundTheory_Heights__Heights_Kleiman_SectionsOverLocalization_ModelCurvesDim_relDim_of_dim_3b462833f374 {K : Type} [Fintype K] {ι : K → Type} {F : Type} [Field F]
    (I : Ideal (NumbersDVR.MRing ι F)) (t : ℕ)
    (h : ringKrullDim (NumbersDVR.MRing ι F ⧸ I) = (((t + Fintype.card K : ℕ) : ℕ∞) : WithBot ℕ∞)) :
    relDim I = ((t : ℕ) : WithBot (WithTop ℤ)) := by sorry

alias «GroundTheory».«Heights₂».«Heights».«Kleiman».«SectionsOverLocalization».«ModelCurvesDim».«relDim_of_dim» := P2M_GroundTheory_Heights__Heights_Kleiman_SectionsOverLocalization_ModelCurvesDim_relDim_of_dim_3b462833f374
