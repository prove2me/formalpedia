-- Prove2me | Theorems.hex_14.hex_ef.Thm_P2M_GroundTheory_Heights__Heights_FormIntegralPositivity_maDens_cons_add_84e54e860de7
-- name    : P2M_GroundTheory_Heights__Heights_FormIntegralPositivity_maDens_cons_add_84e54e860de7
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-29T04:17:02.314372+00:00
-- url     : https://prove2.me/theorems/14efcb37-84ee-5873-a05b-95fedc255d4d
-- title:
--   P2 M Ground Theory Heights  Heights Form Integral Positivity ma Dens cons add 84e54e860de7: P2 M Ground Theory Heights  Heights Form Integral Positivity ma Dens cons add 84e54e860de7
-- statement:
--   The P2 M Ground Theory Heights  Heights Form Integral Positivity ma Dens cons add 84e54e860de7 construction uses the P2 M Ground Theory Heights  Heights Form Integral Positivity ma Dens cons add 84e54e860de7 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/ComplexAnalyticSets/PFormIntPos.lean#L35-L59
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/ComplexAnalyticSets/PFormIntPos.lean#L35-L59

import Mathlib
import Definitions.hex_b8.hex_e3.Def_GroundTheory_HeightsAndTheta_Heights_ComplexAnalyticSets_StatementsGreenReg
import Definitions.hex_76.hex_58.Def_GroundTheory_HeightsAndTheta_Heights_ComplexAnalyticSets_StSliceFormMass
import Definitions.hex_08.hex_ce.Def_GroundTheory_HeightsAndTheta_Heights_ComplexAnalyticSets_StSheetLogNormDens
import Definitions.hex_14.hex_25.Def_GroundTheory_HeightsAndTheta_Heights_ComplexAnalyticSets_FsLogRegBasic
import Definitions.hex_23.hex_88.Def_GroundTheory_HeightsAndTheta_Heights_ComplexAnalyticSets_PSheetSumMeasurable
import Definitions.hex_a6.hex_f8.Def_GroundTheory_HeightsAndTheta_Heights_ComplexAnalyticSets_PCutOff
import Definitions.hex_71.hex_aa.Def_GroundTheory_HeightsAndTheta_Heights_ComplexAnalyticSets_PSliceSectionMass
import Definitions.hex_70.hex_64.Def_GroundTheory_HeightsAndTheta_Heights_ComplexAnalyticSets_LogIntegrableOnOfLogIntegrable
import Definitions.hex_8a.hex_bd.Def_ReciprocityTheory_AnalyticForms_PlurisubharmonicFunctions_LintegralImageEqLintegralNormSqDetMul
import Definitions.hex_d4.hex_f3.Def_ReciprocityTheory_AnalyticForms_PlurisubharmonicFunctions_MdiscSt
import Definitions.hex_06.hex_d9.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_InterOsgood
import Definitions.hex_70.hex_d5.Def_GroundTheory_HeightsAndTheta_Heights_ComplexAnalyticSets_PFormIntPos
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
open GroundTheory GroundTheory.Heights₂ GroundTheory.Heights₂.Heights
open MvPolynomial MeasureTheory Filter Topology Matrix ComplexSets ReciprocityTheory.AnForm
open scoped ContDiff
noncomputable section
open GroundTheory.Heights₂.Heights.FormIntegralPositivity
variable {n : ℕ}

theorem P2M_GroundTheory_Heights__Heights_FormIntegralPositivity_maDens_cons_add_84e54e860de7 {d : ℕ} {J : Ideal (MvPolynomial (Fin n) ℂ)}
    {A : Matrix (Fin (d + 1)) (Fin n) ℂ} {x : Fin n → ℂ} {s : (Fin (d + 1) → ℂ) → Fin n → ℂ}
    (hs : IsSheetAt J A x s) (f g : (Fin n → ℂ) → ℝ) (φ : Fin d → (Fin n → ℂ) → ℝ)
    (hf : ContDiffAt ℝ 2 f x) (hg : ContDiffAt ℝ 2 g x) :
    maDens (fun k => vecCons (fun z => f z + g z) φ k ∘ s) (A *ᵥ x) =
      maDens (fun k => vecCons f φ k ∘ s) (A *ᵥ x) + maDens (fun k => vecCons g φ k ∘ s) (A *ᵥ x) := by sorry

alias «GroundTheory».«Heights₂».«Heights».«FormIntegralPositivity».«maDens_cons_add» := P2M_GroundTheory_Heights__Heights_FormIntegralPositivity_maDens_cons_add_84e54e860de7
