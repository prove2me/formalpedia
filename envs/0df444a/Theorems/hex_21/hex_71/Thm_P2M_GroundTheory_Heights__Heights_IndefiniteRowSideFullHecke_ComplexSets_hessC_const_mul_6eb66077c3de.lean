-- Prove2me | Theorems.hex_21.hex_71.Thm_P2M_GroundTheory_Heights__Heights_IndefiniteRowSideFullHecke_ComplexSets_hessC_const_mul_6eb66077c3de
-- name    : P2M_GroundTheory_Heights__Heights_IndefiniteRowSideFullHecke_ComplexSets_hessC_const_mul_6eb66077c3de
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-29T04:30:35.084025+00:00
-- url     : https://prove2.me/theorems/2171f97b-d55b-52e4-b1a2-7f08473ef5b5
-- title:
--   P2 M Ground Theory Heights  Heights Indefinite Row Side Full Hecke Complex Sets hess C const mul 6eb66077c3de: P2 M Ground Theory Heights  Heights Indefinite Row Side Full Hecke Complex Sets hess C co
-- statement:
--   The P2 M Ground Theory Heights  Heights Indefinite Row Side Full Hecke Complex Sets hess C const mul 6eb66077c3de construction uses the P2 M Ground Theory Heights  Heights Indefinite Row Side Full Hecke Complex Sets hess C const mul 6eb66077c3de property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/ComplexAnalyticSets/MeasurableOfContinuousOnNeZero.lean#L25-L37
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/ComplexAnalyticSets/MeasurableOfContinuousOnNeZero.lean#L25-L37

import Mathlib
import Definitions.hex_90.hex_75.Def_GroundTheory_ArithmeticGeometry_AbelianVarieties_JacobianSmoothness_RingKrullDimLeRingKrullDimQuotientAddOne
import Definitions.hex_e4.hex_df.Def_GroundTheory_HeightsAndTheta_Heights_ChowForms_Assembly
import Definitions.hex_3c.hex_ca.Def_GroundTheory_HeightsAndTheta_Heights_ChowForms_PAffineChartTrdeg
import Definitions.hex_c8.hex_db.Def_GroundTheory_HeightsAndTheta_Heights_ChowForms_PChartDehomog
import Definitions.hex_e7.hex_12.Def_GroundTheory_HeightsAndTheta_Heights_ComplexAnalyticSets_StatementsCurrent
import Definitions.hex_3f.hex_4f.Def_GroundTheory_HeightsAndTheta_Heights_ComplexAnalyticSets_EqZeroOfMemZeroLocusLineOriginIdeal
import Definitions.hex_bd.hex_a2.Def_GroundTheory_HeightsAndTheta_Heights_ComplexAnalyticSets_ImportsBis
import Definitions.hex_92.hex_d4.Def_GroundTheory_HeightsAndTheta_Heights_ComplexAnalyticSets_GraphChartEventuallyEqSheet
import Definitions.hex_7b.hex_54.Def_GroundTheory_HeightsAndTheta_Heights_ComplexAnalyticSets_MeasurableOfContinuousOnNeZero
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
open GroundTheory GroundTheory.Heights₂ GroundTheory.Heights₂.Heights GroundTheory.Heights₂.Heights.IndefiniteRowSideFullHecke GroundTheory.Heights₂.Heights.IndefiniteRowSideFullHecke.ComplexSets
open MvPolynomial MeasureTheory Filter Topology Matrix
noncomputable section

theorem P2M_GroundTheory_Heights__Heights_IndefiniteRowSideFullHecke_ComplexSets_hessC_const_mul_6eb66077c3de {D : ℕ} (c : ℝ) (φ : (Fin D → ℂ) → ℝ) (z : Fin D → ℂ) :
    ReciprocityTheory.AnForm.hessC (fun w => c * φ w) z = (c : ℂ) • ReciprocityTheory.AnForm.hessC φ z := by sorry

alias «GroundTheory».«Heights₂».«Heights».«IndefiniteRowSideFullHecke».«ComplexSets».«hessC_const_mul» := P2M_GroundTheory_Heights__Heights_IndefiniteRowSideFullHecke_ComplexSets_hessC_const_mul_6eb66077c3de
