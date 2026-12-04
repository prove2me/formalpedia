-- Prove2me | Theorems.hex_2a.hex_77.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_ChartLatQCech_val_mul_mem_chartRingQ_cd31b2d1c8db
-- name    : P2M_GroundTheory_Heights__Heights_HilbertSamuel_ChartLatQCech_val_mul_mem_chartRingQ_cd31b2d1c8db
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-29T10:32:28.199519+00:00
-- url     : https://prove2.me/theorems/2a7766b8-c912-5be8-b458-525c8ca9bfbf
-- title:
--   P2 M Ground Theory Heights  Heights Hilbert Samuel Chart Lat QCech val mul mem chart Ring Q cd31b2d1c8db: P2 M Ground Theory Heights  Heights Hilbert Samuel Chart Lat QCech val mul mem chart Ring Q cd
-- statement:
--   The P2 M Ground Theory Heights  Heights Hilbert Samuel Chart Lat QCech val mul mem chart Ring Q cd31b2d1c8db construction uses the P2 M Ground Theory Heights  Heights Hilbert Samuel Chart Lat QCech val mul mem chart Ring Q cd31b2d1c8db property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HilbertSamuel/PChartLatQCech.lean#L315-L350
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HilbertSamuel/PChartLatQCech.lean#L315-L350

import Mathlib
import Definitions.hex_b0.hex_63.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_StatementsChartLatQCech
import Definitions.hex_39.hex_9f.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_PGenOnFibres
import Definitions.hex_93.hex_cd.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_PZeroCocycleSection
import Definitions.hex_cc.hex_e1.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_PChartLatQCech
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
open GroundTheory GroundTheory.Heights₂ GroundTheory.Heights₂.Heights GroundTheory.Heights₂.Heights.HilbertSamuel
open MvPolynomial ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.ArakelovGeometry
noncomputable section
open GroundTheory.Heights₂.Heights.HilbertSamuel.ChartLatQCech
set_option linter.unusedSectionVars false
open GenOnFibres ZeroCocycleSection
variable {K : Type} [Fintype K] {ι : K → Type} [∀ k, Fintype (ι k)]
variable {Ω : Type} [Field Ω] [CharZero Ω] {y : (Σ k, ι k) → Ω}

theorem P2M_GroundTheory_Heights__Heights_HilbertSamuel_ChartLatQCech_val_mul_mem_chartRingQ_cd31b2d1c8db {c : ∀ k, ι k} (hc : ∀ k, y ⟨k, c k⟩ ≠ 0) {b : K → ℤ}
    {x : LocalizedModule (KH.cellMon ℚ (chartCell c).1) (MRingOver ℚ ι ⧸ idealOver y ℚ)}
    (hx : x ∈ KH.locPart ι (KH.quotPart ℚ (idealOver y ℚ)) (KH.cellMon ℚ (chartCell c).1) b) :
    val y _ x * ∏ k, y ⟨k, c k⟩ ^ (-b k) ∈ chartRingQ y c := by sorry

alias «GroundTheory».«Heights₂».«Heights».«HilbertSamuel».«ChartLatQCech».«val_mul_mem_chartRingQ» := P2M_GroundTheory_Heights__Heights_HilbertSamuel_ChartLatQCech_val_mul_mem_chartRingQ_cd31b2d1c8db
