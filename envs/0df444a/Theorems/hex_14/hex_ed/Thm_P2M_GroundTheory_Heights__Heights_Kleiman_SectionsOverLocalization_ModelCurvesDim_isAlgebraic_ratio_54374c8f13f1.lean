-- Prove2me | Theorems.hex_14.hex_ed.Thm_P2M_GroundTheory_Heights__Heights_Kleiman_SectionsOverLocalization_ModelCurvesDim_isAlgebraic_ratio_54374c8f13f1
-- name    : P2M_GroundTheory_Heights__Heights_Kleiman_SectionsOverLocalization_ModelCurvesDim_isAlgebraic_ratio_54374c8f13f1
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-29T04:32:38.219835+00:00
-- url     : https://prove2.me/theorems/14edbf48-0059-5900-a8b3-cec38635a290
-- title:
--   P2 M Ground Theory Heights  Heights Kleiman Sections Over Localization Model Curves Dim is Algebraic ratio 54374c8f13f1: P2 M Ground Theory Heights  Heights Kleiman Sections Over Localization Model Cu
-- statement:
--   The P2 M Ground Theory Heights  Heights Kleiman Sections Over Localization Model Curves Dim is Algebraic ratio 54374c8f13f1 construction uses the P2 M Ground Theory Heights  Heights Kleiman Sections Over Localization Model Curves Dim is Algebraic ratio 54374c8f13f1 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/KleimanAmpleness/KerAevalRatiosLe.lean#L123-L223
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/KleimanAmpleness/KerAevalRatiosLe.lean#L123-L223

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
variable {F : Type} [Field F] {K : Type} {ι : K → Type} {Ω : Type} [Field Ω] [Algebra F Ω]
  {L : Type} [Field L] [Algebra F L]

theorem P2M_GroundTheory_Heights__Heights_Kleiman_SectionsOverLocalization_ModelCurvesDim_isAlgebraic_ratio_54374c8f13f1 (y : (Σ k, ι k) → Ω) (k₀ : K)
    (hmod : IndefiniteRowSideFullHecke.Kleiman2.SameModel F y (IndefiniteRowSideFullHecke.Kleiman2.oneBlock (IndefiniteRowSideFullHecke.Kleiman2.blockVec y k₀)))
    (c : ∀ k, ι k) (hc : ∀ k, y ⟨k, c k⟩ ≠ 0) (z : (Σ k, ι k) → L)
    (σ : chartRingOver F y c →ₐ[F] L)
    (hσ : ∀ p, σ ⟨y p / y ⟨p.1, c p.1⟩, ratios_mem' y c p⟩ = z p / z ⟨p.1, c p.1⟩)
    (S0 : Subalgebra F L) (hS0 : ∀ j : ι k₀, z ⟨k₀, j⟩ / z ⟨k₀, c k₀⟩ ∈ S0) (p : Σ k, ι k) :
    IsAlgebraic S0 (z p / z ⟨p.1, c p.1⟩) := by sorry

alias «GroundTheory».«Heights₂».«Heights».«Kleiman».«SectionsOverLocalization».«ModelCurvesDim».«isAlgebraic_ratio» := P2M_GroundTheory_Heights__Heights_Kleiman_SectionsOverLocalization_ModelCurvesDim_isAlgebraic_ratio_54374c8f13f1
