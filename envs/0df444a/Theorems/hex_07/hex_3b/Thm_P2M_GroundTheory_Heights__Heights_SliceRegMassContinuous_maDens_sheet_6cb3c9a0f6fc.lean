-- Prove2me | Theorems.hex_07.hex_3b.Thm_P2M_GroundTheory_Heights__Heights_SliceRegMassContinuous_maDens_sheet_6cb3c9a0f6fc
-- name    : P2M_GroundTheory_Heights__Heights_SliceRegMassContinuous_maDens_sheet_6cb3c9a0f6fc
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-28T15:20:11.449704+00:00
-- url     : https://prove2.me/theorems/073b47a6-ae04-59a3-b00c-b49beb3f6b03
-- title:
--   P2 M Ground Theory Heights  Heights Slice Reg Mass Continuous ma Dens sheet 6cb3c9a0f6fc: P2 M Ground Theory Heights  Heights Slice Reg Mass Continuous ma Dens sheet 6cb3c9a0f6fc
-- statement:
--   The P2 M Ground Theory Heights  Heights Slice Reg Mass Continuous ma Dens sheet 6cb3c9a0f6fc construction uses the P2 M Ground Theory Heights  Heights Slice Reg Mass Continuous ma Dens sheet 6cb3c9a0f6fc property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/ComplexAnalyticSets/PSliceRegMassContinuous.lean#L74-L106
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/ComplexAnalyticSets/PSliceRegMassContinuous.lean#L74-L106

import Mathlib
import Definitions.hex_e7.hex_b2.Def_GroundTheory_HeightsAndTheta_Heights_ComplexAnalyticSets_StSliceRegMassContinuous
import Definitions.hex_62.hex_44.Def_GroundTheory_HeightsAndTheta_Heights_ComplexAnalyticSets_StSliceCutOffLimit
import Definitions.hex_0c.hex_16.Def_GroundTheory_HeightsAndTheta_Heights_ComplexAnalyticSets_StSliceMassFinite
import Definitions.hex_b5.hex_f2.Def_GroundTheory_HeightsAndTheta_Heights_ComplexAnalyticSets_StSheetFormCompare
import Definitions.hex_75.hex_01.Def_GroundTheory_HeightsAndTheta_Heights_ComplexAnalyticSets_PSliceIdeal
import Definitions.hex_46.hex_7c.Def_GroundTheory_HeightsAndTheta_Heights_ComplexAnalyticSets_PSliceCutChain
import Definitions.hex_91.hex_fb.Def_GroundTheory_HeightsAndTheta_Heights_ComplexAnalyticSets_PCutOffDominated
import Definitions.hex_92.hex_d4.Def_GroundTheory_HeightsAndTheta_Heights_ComplexAnalyticSets_GraphChartEventuallyEqSheet
import Definitions.hex_70.hex_64.Def_GroundTheory_HeightsAndTheta_Heights_ComplexAnalyticSets_LogIntegrableOnOfLogIntegrable
import Definitions.hex_15.hex_d1.Def_GroundTheory_HeightsAndTheta_Heights_ComplexAnalyticSets_PSliceRegMassContinuous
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
open MvPolynomial MeasureTheory Filter Topology Matrix ComplexSets
open scoped ContDiff
noncomputable section
open GroundTheory.Heights₂.Heights.SliceRegMassContinuous
variable {n : ℕ}

theorem P2M_GroundTheory_Heights__Heights_SliceRegMassContinuous_maDens_sheet_6cb3c9a0f6fc {D : ℕ} (h : HermNorm n) (u : Fin n → ℂ) {ε : ℝ} (hε : 0 < ε)
    (Φ : Fin D → (Fin (D + 1) → ℂ) → ℝ) {s : (Fin (D + 1) → ℂ) → Fin n → ℂ} {U : Set (Fin (D + 1) → ℂ)}
    {y : Fin (D + 1) → ℂ} (hU : IsOpen U) (hyU : y ∈ U) (hs : DifferentiableOn ℂ s U) (hs0 : s y ≠ 0) :
    ReciprocityTheory.AnForm.maDens (Fin.cons (fsLogReg h u ε ∘ s) Φ) y =
      coefA (fsSq h u (s y)) ε * ReciprocityTheory.AnForm.maDens (Fin.cons (fsSq h u ∘ s) Φ) y -
        coefB (fsSq h u (s y)) ε * ReciprocityTheory.AnForm.maDens (Fin.cons (fun z => fsSq h u (s z) ^ 2 / 2) Φ) y := by sorry

alias «GroundTheory».«Heights₂».«Heights».«SliceRegMassContinuous».«maDens_sheet» := P2M_GroundTheory_Heights__Heights_SliceRegMassContinuous_maDens_sheet_6cb3c9a0f6fc
