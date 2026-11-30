-- Prove2me | Theorems.hex_46.hex_25.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_SectionBounded_homog_chartMon_a45d3a5ba838
-- name    : P2M_GroundTheory_Heights__Heights_HilbertSamuel_SectionBounded_homog_chartMon_a45d3a5ba838
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-28T13:11:40.343491+00:00
-- url     : https://prove2.me/theorems/462577a8-bc32-5767-8208-31caa7fea0bd
-- title:
--   P2 M Ground Theory Heights  Heights Hilbert Samuel Section Bounded homog chart Mon a45d3a5ba838: P2 M Ground Theory Heights  Heights Hilbert Samuel Section Bounded homog chart Mon a45d3a5ba838
-- statement:
--   The P2 M Ground Theory Heights  Heights Hilbert Samuel Section Bounded homog chart Mon a45d3a5ba838 construction uses the P2 M Ground Theory Heights  Heights Hilbert Samuel Section Bounded homog chart Mon a45d3a5ba838 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HilbertSamuel/PSectionBounded.lean#L102-L117
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HilbertSamuel/PSectionBounded.lean#L102-L117

import Mathlib
import Definitions.hex_70.hex_3c.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_StatementsSectionRing
import Definitions.hex_c6.hex_2e.Def_GroundTheory_PowerSubgroups_CountableNeighbourhoods_PSectionBoundedCountable
import Definitions.hex_65.hex_bf.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_PSectionBounded
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GroundTheory GroundTheory.Heights₂ GroundTheory.Heights₂.Heights GroundTheory.Heights₂.Heights.HilbertSamuel
open MvPolynomial ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.ArakelovGeometry
noncomputable section
set_option linter.unusedSectionVars false
open GroundTheory.Heights₂.Heights.HilbertSamuel.SectionBounded
variable {K : Type} [Fintype K] {ι : K → Type} [∀ k, Fintype (ι k)] {Ω : Type} [Field Ω]

theorem P2M_GroundTheory_Heights__Heights_HilbertSamuel_SectionBounded_homog_chartMon_a45d3a5ba838 (c : ∀ k, ι k) (d : K → ℕ) : IsMultiHomog (chartMon c d) d := by sorry

alias «GroundTheory».«Heights₂».«Heights».«HilbertSamuel».«SectionBounded».«homog_chartMon» := P2M_GroundTheory_Heights__Heights_HilbertSamuel_SectionBounded_homog_chartMon_a45d3a5ba838
