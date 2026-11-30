-- Prove2me | Theorems.hex_37.hex_c2.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_ChartLatQCech_mem_idealOverQ_874aebf21ed7
-- name    : P2M_GroundTheory_Heights__Heights_HilbertSamuel_ChartLatQCech_mem_idealOverQ_874aebf21ed7
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-29T10:32:22.548635+00:00
-- url     : https://prove2.me/theorems/37c2302f-34b4-5cc9-9a71-97e0cadd79dc
-- title:
--   P2 M Ground Theory Heights  Heights Hilbert Samuel Chart Lat QCech mem ideal Over Q 874aebf21ed7: P2 M Ground Theory Heights  Heights Hilbert Samuel Chart Lat QCech mem ideal Over Q 874aebf21ed7
-- statement:
--   The P2 M Ground Theory Heights  Heights Hilbert Samuel Chart Lat QCech mem ideal Over Q 874aebf21ed7 construction uses the P2 M Ground Theory Heights  Heights Hilbert Samuel Chart Lat QCech mem ideal Over Q 874aebf21ed7 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HilbertSamuel/PChartLatQCech.lean#L69-L96
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HilbertSamuel/PChartLatQCech.lean#L69-L96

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
attribute [local instance] MvPolynomial.algebraMvPolynomial

theorem P2M_GroundTheory_Heights__Heights_HilbertSamuel_ChartLatQCech_mem_idealOverQ_874aebf21ed7 {p : MRingOver ℚ ι} {d : K → ℕ} (hp : IsMultiHomog p d) (h0 : aeval y p = 0) :
    p ∈ idealOver y ℚ := by sorry

alias «GroundTheory».«Heights₂».«Heights».«HilbertSamuel».«ChartLatQCech».«mem_idealOverQ» := P2M_GroundTheory_Heights__Heights_HilbertSamuel_ChartLatQCech_mem_idealOverQ_874aebf21ed7
