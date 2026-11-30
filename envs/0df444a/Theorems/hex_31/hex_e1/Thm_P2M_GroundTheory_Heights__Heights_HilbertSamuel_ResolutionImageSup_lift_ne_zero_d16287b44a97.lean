-- Prove2me | Theorems.hex_31.hex_e1.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_ResolutionImageSup_lift_ne_zero_d16287b44a97
-- name    : P2M_GroundTheory_Heights__Heights_HilbertSamuel_ResolutionImageSup_lift_ne_zero_d16287b44a97
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-28T13:38:49.775048+00:00
-- url     : https://prove2.me/theorems/31e1e7fd-9ece-5714-a208-8420f673645b
-- title:
--   P2 M Ground Theory Heights  Heights Hilbert Samuel Resolution Image Sup lift ne zero d16287b44a97: P2 M Ground Theory Heights  Heights Hilbert Samuel Resolution Image Sup lift ne zero d16287b44a97
-- statement:
--   The P2 M Ground Theory Heights  Heights Hilbert Samuel Resolution Image Sup lift ne zero d16287b44a97 construction uses the P2 M Ground Theory Heights  Heights Hilbert Samuel Resolution Image Sup lift ne zero d16287b44a97 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HilbertSamuel/PResolutionImageSup.lean#L32-L35
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HilbertSamuel/PResolutionImageSup.lean#L32-L35

import Mathlib
import Definitions.hex_c5.hex_ec.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_StatementsResolutionImageSup
import Definitions.hex_e4.hex_f0.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_StatementsChartSup
import Definitions.hex_30.hex_7d.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_PResolutionSupBound
import Definitions.hex_65.hex_71.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_PResolutionImageSup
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
open MvPolynomial ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.ArakelovGeometry ReciprocityTheory.AnForm.M MeasureTheory Set Filter Topology
noncomputable section
open GroundTheory.Heights₂.Heights.HilbertSamuel.ResolutionImageSup
variable {D : ℕ} {Ω : Type} [Field Ω] [CharZero Ω] {κ : Type} [Fintype κ]

theorem P2M_GroundTheory_Heights__Heights_HilbertSamuel_ResolutionImageSup_lift_ne_zero_d16287b44a97 (d : HSMDatum D Ω κ) {x y : d.R.X} (hy : y ∈ d.R.U x) : d.R.lift x y ≠ 0 := by sorry

alias «GroundTheory».«Heights₂».«Heights».«HilbertSamuel».«ResolutionImageSup».«lift_ne_zero» := P2M_GroundTheory_Heights__Heights_HilbertSamuel_ResolutionImageSup_lift_ne_zero_d16287b44a97
