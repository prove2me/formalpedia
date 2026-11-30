-- Prove2me | Theorems.hex_15.hex_42.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_resPot_smoothOn_94c351fe11b4
-- name    : P2M_GroundTheory_Heights__Heights_HilbertSamuel_resPot_smoothOn_94c351fe11b4
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-29T04:29:50.910336+00:00
-- url     : https://prove2.me/theorems/15426689-94fa-4825-a71c-d15f0c62d363
-- title:
--   P2 M Ground Theory Heights  Heights Hilbert Samuel res Pot smooth On 94c351fe11b4: P2 M Ground Theory Heights  Heights Hilbert Samuel res Pot smooth On 94c351fe11b4
-- statement:
--   The P2 M Ground Theory Heights  Heights Hilbert Samuel res Pot smooth On 94c351fe11b4 construction uses the P2 M Ground Theory Heights  Heights Hilbert Samuel res Pot smooth On 94c351fe11b4 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HilbertSamuel/ResolutionPotentials.lean#L32-L37
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HilbertSamuel/ResolutionPotentials.lean#L32-L37

import Mathlib
import Definitions.hex_68.hex_40.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_ResolutionMetricObjects
import Definitions.hex_d3.hex_c6.Def_ReciprocityTheory_AnalyticForms_PotentialTheory_PotentialContDiffAt
import Definitions.hex_63.hex_a1.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ArakelovGeometry_AMixSt
import Definitions.hex_9c.hex_bd.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_ResolutionPotentials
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
open MvPolynomial ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.ArakelovGeometry ReciprocityTheory.AnForm.M Filter Topology
open scoped ContDiff
noncomputable section
variable {D : ℕ} {Ω : Type} [Field Ω] [CharZero Ω] {κ : Type} [Fintype κ]

theorem P2M_GroundTheory_Heights__Heights_HilbertSamuel_resPot_smoothOn_94c351fe11b4 (d : HSMDatum D Ω κ) {m : ConeMetric ℂ (Ix κ)} (hm : IsSmoothMetric m)
    (x : d.R.X) : d.R.A.SmoothOn ((resPot d m).U x) ((resPot d m).φ x) := by sorry

alias «GroundTheory».«Heights₂».«Heights».«HilbertSamuel».«resPot_smoothOn» := P2M_GroundTheory_Heights__Heights_HilbertSamuel_resPot_smoothOn_94c351fe11b4
