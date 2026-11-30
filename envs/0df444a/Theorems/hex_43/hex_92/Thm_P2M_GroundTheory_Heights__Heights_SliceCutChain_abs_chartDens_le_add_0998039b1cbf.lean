-- Prove2me | Theorems.hex_43.hex_92.Thm_P2M_GroundTheory_Heights__Heights_SliceCutChain_abs_chartDens_le_add_0998039b1cbf
-- name    : P2M_GroundTheory_Heights__Heights_SliceCutChain_abs_chartDens_le_add_0998039b1cbf
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-28T15:20:17.423364+00:00
-- url     : https://prove2.me/theorems/4392c173-e7ac-4ccb-a0fc-ec60c1359bca
-- title:
--   P2 M Ground Theory Heights  Heights Slice Cut Chain abs chart Dens le add 0998039b1cbf: P2 M Ground Theory Heights  Heights Slice Cut Chain abs chart Dens le add 0998039b1cbf
-- statement:
--   The P2 M Ground Theory Heights  Heights Slice Cut Chain abs chart Dens le add 0998039b1cbf construction uses the P2 M Ground Theory Heights  Heights Slice Cut Chain abs chart Dens le add 0998039b1cbf property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/ComplexAnalyticSets/PSliceCutChain.lean#L137-L153
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/ComplexAnalyticSets/PSliceCutChain.lean#L137-L153

import Mathlib
import Definitions.hex_a1.hex_25.Def_GroundTheory_HeightsAndTheta_Heights_ComplexAnalyticSets_StSliceCutChain
import Definitions.hex_85.hex_62.Def_GroundTheory_HeightsAndTheta_Heights_ComplexAnalyticSets_StChartMassCompact
import Definitions.hex_19.hex_2a.Def_GroundTheory_HeightsAndTheta_Heights_ComplexAnalyticSets_PCutOffBoundaryBound
import Definitions.hex_c4.hex_1d.Def_GroundTheory_HeightsAndTheta_Heights_ComplexAnalyticSets_PCutOffGradient
import Definitions.hex_ab.hex_b7.Def_GroundTheory_HeightsAndTheta_Heights_ComplexAnalyticSets_PHessCCompPluri
import Definitions.hex_07.hex_ca.Def_GroundTheory_HeightsAndTheta_Heights_ComplexAnalyticSets_PLogLogCutHessDeriv
import Definitions.hex_17.hex_23.Def_GroundTheory_HeightsAndTheta_Heights_ComplexAnalyticSets_PFibreBound
import Definitions.hex_23.hex_88.Def_GroundTheory_HeightsAndTheta_Heights_ComplexAnalyticSets_PSheetSumMeasurable
import Definitions.hex_75.hex_01.Def_GroundTheory_HeightsAndTheta_Heights_ComplexAnalyticSets_PSliceIdeal
import Definitions.hex_59.hex_aa.Def_ReciprocityTheory_AnalyticForms_PlurisubharmonicFunctions_PartsPiola
import Definitions.hex_46.hex_7c.Def_GroundTheory_HeightsAndTheta_Heights_ComplexAnalyticSets_PSliceCutChain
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
open MvPolynomial MeasureTheory Filter Topology Matrix ComplexSets ReciprocityTheory.AnForm ReciprocityTheory.AnForm.A
open scoped ContDiff
noncomputable section
open GroundTheory.Heights₂.Heights.SliceCutChain

theorem P2M_GroundTheory_Heights__Heights_SliceCutChain_abs_chartDens_le_add_0998039b1cbf {n d : ℕ} {J : Ideal (MvPolynomial (Fin n) ℂ)} {A : Matrix (Fin d) (Fin n) ℂ}
    (hfin : ∀ y, (fibre J A y).Finite) (w v₁ v₂ : (Fin n → ℂ) → ℝ) (φ : Fin d → (Fin n → ℂ) → ℝ) (M : ℝ)
    (h : ∀ y, ∀ x ∈ fibre J A y, ∀ s, IsSheetAt J A x s →
      |w x * maDens (fun k => φ k ∘ s) y| ≤
        |v₁ x * maDens (fun k => φ k ∘ s) y| + M * |v₂ x * maDens (fun k => φ k ∘ s) y|)
    (y : Fin d → ℂ) :
    |chartDens J A w φ y| ≤ chartAbsDens J A v₁ φ y + M * chartAbsDens J A v₂ φ y := by sorry

alias «GroundTheory».«Heights₂».«Heights».«SliceCutChain».«abs_chartDens_le_add» := P2M_GroundTheory_Heights__Heights_SliceCutChain_abs_chartDens_le_add_0998039b1cbf
