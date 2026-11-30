-- Prove2me | Theorems.hex_25.hex_35.Thm_P2M_GroundTheory_Heights__Heights_SliceRegVarBound_abs_chartDens_le_mul_6b8b5878f955
-- name    : P2M_GroundTheory_Heights__Heights_SliceRegVarBound_abs_chartDens_le_mul_6b8b5878f955
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-29T04:36:41.967649+00:00
-- url     : https://prove2.me/theorems/253597ed-b377-5eda-a064-0b0130cc92ed
-- title:
--   P2 M Ground Theory Heights  Heights Slice Reg Var Bound abs chart Dens le mul 6b8b5878f955: P2 M Ground Theory Heights  Heights Slice Reg Var Bound abs chart Dens le mul 6b8b5878f955
-- statement:
--   The P2 M Ground Theory Heights  Heights Slice Reg Var Bound abs chart Dens le mul 6b8b5878f955 construction uses the P2 M Ground Theory Heights  Heights Slice Reg Var Bound abs chart Dens le mul 6b8b5878f955 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/ComplexAnalyticSets/PSliceRegVarBound.lean#L18-L29
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/ComplexAnalyticSets/PSliceRegVarBound.lean#L18-L29

import Mathlib
import Definitions.hex_87.hex_0f.Def_GroundTheory_HeightsAndTheta_Heights_ComplexAnalyticSets_StSliceRegVarBound
import Definitions.hex_70.hex_d5.Def_GroundTheory_HeightsAndTheta_Heights_ComplexAnalyticSets_PFormIntPos
import Definitions.hex_24.hex_76.Def_GroundTheory_HeightsAndTheta_Heights_ComplexAnalyticSets_PSheetLogNormDens
import Definitions.hex_ff.hex_06.Def_GroundTheory_HeightsAndTheta_Heights_ComplexAnalyticSets_PSliceRegVarBound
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
open GroundTheory.Heights₂.Heights.SliceRegVarBound
variable {n d : ℕ}

theorem P2M_GroundTheory_Heights__Heights_SliceRegVarBound_abs_chartDens_le_mul_6b8b5878f955 {J : Ideal (MvPolynomial (Fin n) ℂ)} {A : Matrix (Fin d) (Fin n) ℂ}
    (hfin : ∀ y, (fibre J A y).Finite) (f : (Fin n → ℂ) → ℝ) (K : ℝ) (hf : ∀ x, |f x| ≤ K)
    (φ : Fin d → (Fin n → ℂ) → ℝ) (y : Fin d → ℂ) :
    |chartDens J A f φ y| ≤ K * chartAbsDens J A (fun _ => 1) φ y := by sorry

alias «GroundTheory».«Heights₂».«Heights».«SliceRegVarBound».«abs_chartDens_le_mul» := P2M_GroundTheory_Heights__Heights_SliceRegVarBound_abs_chartDens_le_mul_6b8b5878f955
