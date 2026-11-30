-- Prove2me | Theorems.hex_22.hex_dc.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_ResolutionPullback_exp_weight_987ffe8b10c3
-- name    : P2M_GroundTheory_Heights__Heights_HilbertSamuel_ResolutionPullback_exp_weight_987ffe8b10c3
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-29T04:24:27.406987+00:00
-- url     : https://prove2.me/theorems/22dc7003-9227-56f1-a2ea-faf21ede4e6e
-- title:
--   P2 M Ground Theory Heights  Heights Hilbert Samuel Resolution Pullback exp weight 987ffe8b10c3: P2 M Ground Theory Heights  Heights Hilbert Samuel Resolution Pullback exp weight 987ffe8b10c3
-- statement:
--   The P2 M Ground Theory Heights  Heights Hilbert Samuel Resolution Pullback exp weight 987ffe8b10c3 construction uses the P2 M Ground Theory Heights  Heights Hilbert Samuel Resolution Pullback exp weight 987ffe8b10c3 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HilbertSamuel/PResolutionPullback.lean#L316-L322
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HilbertSamuel/PResolutionPullback.lean#L316-L322

import Mathlib
import Definitions.hex_31.hex_e4.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_StatementsResolutionPullback
import Definitions.hex_30.hex_f8.Def_ReciprocityTheory_AnalyticForms_PotentialTheory_PshShiftA
import Definitions.hex_6d.hex_4c.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ArakelovGeometry_ADensStC
import Definitions.hex_b6.hex_ec.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_PResolutionPullback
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
open MvPolynomial ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.ArakelovGeometry ReciprocityTheory.AnForm ReciprocityTheory.AnForm.M MeasureTheory Filter
  Topology Set
open scoped ContDiff ENNReal
noncomputable section
set_option linter.unusedSectionVars false
open GroundTheory.Heights₂.Heights.HilbertSamuel.ResolutionPullback
variable {D : ℕ} {K : Type} [Fintype K] [DecidableEq K] {ι : K → Type} [∀ k, Fintype (ι k)]
  {Ω : Type} [Field Ω] [CharZero Ω] (d : HSMBlockDatum D K ι Ω)
variable {m : ℕ} (pt : Fin m → d.R.X) (hcov : ∀ x, ∃ i, x ∈ nbhd d (pt i))

theorem P2M_GroundTheory_Heights__Heights_HilbertSamuel_ResolutionPullback_exp_weight_987ffe8b10c3 {t : ℝ} (ht : 0 < t) (n : ℕ) :
    Real.exp (-(n : ℝ) * (2 * Real.log t)) = ((t ^ n) ^ 2)⁻¹ := by sorry

alias «GroundTheory».«Heights₂».«Heights».«HilbertSamuel».«ResolutionPullback».«exp_weight» := P2M_GroundTheory_Heights__Heights_HilbertSamuel_ResolutionPullback_exp_weight_987ffe8b10c3
