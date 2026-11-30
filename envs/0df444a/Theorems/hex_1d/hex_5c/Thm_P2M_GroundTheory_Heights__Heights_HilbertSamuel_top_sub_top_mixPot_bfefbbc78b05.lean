-- Prove2me | Theorems.hex_1d.hex_5c.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_top_sub_top_mixPot_bfefbbc78b05
-- name    : P2M_GroundTheory_Heights__Heights_HilbertSamuel_top_sub_top_mixPot_bfefbbc78b05
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-29T12:06:12.018137+00:00
-- url     : https://prove2.me/theorems/1d5cfc19-251e-5a4d-b619-dcabdffa48cc
-- title:
--   P2 M Ground Theory Heights  Heights Hilbert Samuel top sub top mix Pot bfefbbc78b05: P2 M Ground Theory Heights  Heights Hilbert Samuel top sub top mix Pot bfefbbc78b05
-- statement:
--   The P2 M Ground Theory Heights  Heights Hilbert Samuel top sub top mix Pot bfefbbc78b05 construction uses the P2 M Ground Theory Heights  Heights Hilbert Samuel top sub top mix Pot bfefbbc78b05 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HilbertSamuel/PDefectMetricChange.lean#L14-L61
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HilbertSamuel/PDefectMetricChange.lean#L14-L61

import Mathlib
import Definitions.hex_7c.hex_6a.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_StatementsRealGramComparison
import Definitions.hex_f2.hex_40.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_StatementsComplexGramMetricChange
import Definitions.hex_af.hex_86.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_StatementsResolutionMixedIntegral
import Definitions.hex_eb.hex_30.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ArakelovGeometry_ATeleSt
import Definitions.hex_28.hex_ba.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_PDefectMetricChange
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
open MvPolynomial ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.ArakelovGeometry ReciprocityTheory.GeometryOfNumbersTheory Filter Asymptotics
noncomputable section

theorem P2M_GroundTheory_Heights__Heights_HilbertSamuel_top_sub_top_mixPot_bfefbbc78b05 (I : AllFam) (hI : I.IsFamily) {D : ℕ} {Ω : Type} [Field Ω] [CharZero Ω] {κ : Type}
    [Fintype κ] {x : Ix κ → Ω} {m₀ m₁ : ConeMetric ℂ (Ix κ)}
    (hP : IsArithVar (ι := GlobalTheory κ) (coordIdeal ℤ x) (D + 1)) (hs₀ : IsSmoothMetric m₀)
    (hs₁ : IsSmoothMetric m₁) :
    top I x m₁ D - top I x m₀ D = ∑ i ∈ Finset.range (D + 1),
      ptsIntegral (ι := GlobalTheory κ) (coordIdeal ℤ x) (mixPot m₀ m₁ D i) (logRatio m₀ m₁) := by sorry

alias «GroundTheory».«Heights₂».«Heights».«HilbertSamuel».«top_sub_top_mixPot» := P2M_GroundTheory_Heights__Heights_HilbertSamuel_top_sub_top_mixPot_bfefbbc78b05
