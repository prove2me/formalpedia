-- Prove2me | Theorems.hex_21.hex_a4.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_SectionBounded_mConeMap_homog_81b55e75614a
-- name    : P2M_GroundTheory_Heights__Heights_HilbertSamuel_SectionBounded_mConeMap_homog_81b55e75614a
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-28T13:12:59.484176+00:00
-- url     : https://prove2.me/theorems/21a48054-d7af-416b-b241-3cfcd9d82b94
-- title:
--   P2 M Ground Theory Heights  Heights Hilbert Samuel Section Bounded m Cone Map homog 81b55e75614a: P2 M Ground Theory Heights  Heights Hilbert Samuel Section Bounded m Cone Map homog 81b55e75614a
-- statement:
--   The P2 M Ground Theory Heights  Heights Hilbert Samuel Section Bounded m Cone Map homog 81b55e75614a construction uses the P2 M Ground Theory Heights  Heights Hilbert Samuel Section Bounded m Cone Map homog 81b55e75614a property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HilbertSamuel/PSectionBounded.lean#L127-L145
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HilbertSamuel/PSectionBounded.lean#L127-L145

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

theorem P2M_GroundTheory_Heights__Heights_HilbertSamuel_SectionBounded_mConeMap_homog_81b55e75614a (y : (Σ k, ι k) → Ω) {g : MRing ι} {d : K → ℕ} (hg : IsMultiHomog g d) :
    mConeMap y g = MvPolynomial.C (aeval y g) * ∏ k, (MvPolynomial.X k : MvPolynomial K Ω) ^ d k := by sorry

alias «GroundTheory».«Heights₂».«Heights».«HilbertSamuel».«SectionBounded».«mConeMap_homog» := P2M_GroundTheory_Heights__Heights_HilbertSamuel_SectionBounded_mConeMap_homog_81b55e75614a
