-- Prove2me | Theorems.hex_10.hex_7d.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_ChartLatQCech_val_step_lt_d800f421e7a5
-- name    : P2M_GroundTheory_Heights__Heights_HilbertSamuel_ChartLatQCech_val_step_lt_d800f421e7a5
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-02T18:12:49.279223+00:00
-- url     : https://prove2.me/theorems/107dcfa7-136f-58a7-9af1-f9297e476a50
-- title:
--   P2 M Ground Theory Heights  Heights Hilbert Samuel Chart Lat QCech val step lt d800f421e7a5: P2 M Ground Theory Heights  Heights Hilbert Samuel Chart Lat QCech val step lt d800f421e7a5
-- statement:
--   The P2 M Ground Theory Heights  Heights Hilbert Samuel Chart Lat QCech val step lt d800f421e7a5 construction uses the P2 M Ground Theory Heights  Heights Hilbert Samuel Chart Lat QCech val step lt d800f421e7a5 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HilbertSamuel/PChartLatQCech.lean#L439-L504
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HilbertSamuel/PChartLatQCech.lean#L439-L504

import Mathlib
import Definitions.hex_b0.hex_63.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_StatementsChartLatQCech
import Definitions.hex_39.hex_9f.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_PGenOnFibres
import Definitions.hex_93.hex_cd.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_PZeroCocycleSection
import Definitions.hex_cc.hex_e1.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_PChartLatQCech
import Theorems.hex_cf.hex_76.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_ZeroCocycleSection_val_step_lt_de790d204175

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
variable [LinearOrder K] [∀ k, LinearOrder (ι k)]
variable {Ω : Type} [Field Ω] [CharZero Ω] {y : (Σ k, ι k) → Ω}
variable {v : KH.CechC ℚ ι (MRingOver ℚ ι ⧸ idealOver y ℚ) 0}

theorem P2M_GroundTheory_Heights__Heights_HilbertSamuel_ChartLatQCech_val_step_lt_d800f421e7a5 (hz : KH.cechD ℚ ι _ 0 v = 0) {c d : ∀ k, ι k}
    (hc : ∀ k, y ⟨k, c k⟩ ≠ 0) (hd : ∀ k, y ⟨k, d k⟩ ≠ 0) (k0 : K) (hcd : ∀ k ≠ k0, c k = d k)
    (hlt : c k0 < d k0) :
    val y _ (v (chartCell c)) = val y _ (v (chartCell d)) := by sorry

alias «GroundTheory».«Heights₂».«Heights».«HilbertSamuel».«ChartLatQCech».«val_step_lt» := P2M_GroundTheory_Heights__Heights_HilbertSamuel_ChartLatQCech_val_step_lt_d800f421e7a5
