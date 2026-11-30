-- Prove2me | Theorems.hex_01.hex_56.Thm_P2M_GroundTheory_Heights__Heights_Kleiman_SectionsOverLocalization_ModelCurvesDim_ker_aeval_ratios_le_3347d2dd25b7
-- name    : P2M_GroundTheory_Heights__Heights_Kleiman_SectionsOverLocalization_ModelCurvesDim_ker_aeval_ratios_le_3347d2dd25b7
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-29T04:32:46.974972+00:00
-- url     : https://prove2.me/theorems/01560683-aa51-5240-872a-867f7a3ea750
-- title:
--   P2 M Ground Theory Heights  Heights Kleiman Sections Over Localization Model Curves Dim ker aeval ratios le 3347d2dd25b7: P2 M Ground Theory Heights  Heights Kleiman Sections Over Localization Model C
-- statement:
--   The P2 M Ground Theory Heights  Heights Kleiman Sections Over Localization Model Curves Dim ker aeval ratios le 3347d2dd25b7 construction uses the P2 M Ground Theory Heights  Heights Kleiman Sections Over Localization Model Curves Dim ker aeval ratios le 3347d2dd25b7 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/KleimanAmpleness/KerAevalRatiosLe.lean#L35-L87
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/KleimanAmpleness/KerAevalRatiosLe.lean#L35-L87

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
variable {F : Type} [Field F] {K : Type} [Fintype K] [DecidableEq K] {ι : K → Type} [∀ k, Fintype (ι k)]
  {Ω : Type} [Field Ω] [Algebra F Ω]

theorem P2M_GroundTheory_Heights__Heights_Kleiman_SectionsOverLocalization_ModelCurvesDim_ker_aeval_ratios_le_3347d2dd25b7 (y : (Σ k, ι k) → Ω) (c : ∀ k, ι k) (hc : ∀ k, y ⟨k, c k⟩ ≠ 0)
    (W : Ideal (NumbersDVR.MRing ι F)) [W.IsPrime] (hW : mIdealOver F y ≤ W)
    (hcW : ∀ k, (X ⟨k, c k⟩ : NumbersDVR.MRing ι F) ∉ W) :
    RingHom.ker (aeval (ratios y c) : MvPolynomial (Σ k, ι k) F →ₐ[F] Ω) ≤ chartIdeal W c := by sorry

alias «GroundTheory».«Heights₂».«Heights».«Kleiman».«SectionsOverLocalization».«ModelCurvesDim».«ker_aeval_ratios_le» := P2M_GroundTheory_Heights__Heights_Kleiman_SectionsOverLocalization_ModelCurvesDim_ker_aeval_ratios_le_3347d2dd25b7
