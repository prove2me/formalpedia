-- Prove2me | Theorems.hex_41.hex_99.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_SectionBoundedMul_isMultiHomog_sub_665f79e9bd9f
-- name    : P2M_GroundTheory_Heights__Heights_HilbertSamuel_SectionBoundedMul_isMultiHomog_sub_665f79e9bd9f
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-28T13:11:45.265239+00:00
-- url     : https://prove2.me/theorems/419932f4-b93e-5cf2-9239-4477a3e4b6c5
-- title:
--   P2 M Ground Theory Heights  Heights Hilbert Samuel Section Bounded Mul is Multi Homog sub 665f79e9bd9f: P2 M Ground Theory Heights  Heights Hilbert Samuel Section Bounded Mul is Multi Homog sub 665f79
-- statement:
--   The P2 M Ground Theory Heights  Heights Hilbert Samuel Section Bounded Mul is Multi Homog sub 665f79e9bd9f construction uses the P2 M Ground Theory Heights  Heights Hilbert Samuel Section Bounded Mul is Multi Homog sub 665f79e9bd9f property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HilbertSamuel/PSectionBoundedMul.lean#L27-L33
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HilbertSamuel/PSectionBoundedMul.lean#L27-L33

import Mathlib
import Definitions.hex_70.hex_3c.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_StatementsSectionRing
import Definitions.hex_91.hex_10.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_PSectionBoundedMul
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
open GroundTheory.Heights₂.Heights.HilbertSamuel.SectionBoundedMul
variable {K : Type} [Fintype K] {ι : K → Type} [∀ k, Fintype (ι k)] {Ω : Type} [Field Ω]
omit [Fintype K]

theorem P2M_GroundTheory_Heights__Heights_HilbertSamuel_SectionBoundedMul_isMultiHomog_sub_665f79e9bd9f {g h : MRing ι} {d : K → ℕ} (hg : IsMultiHomog g d)
    (hh : IsMultiHomog h d) : IsMultiHomog (g - h) d := by sorry

alias «GroundTheory».«Heights₂».«Heights».«HilbertSamuel».«SectionBoundedMul».«isMultiHomog_sub» := P2M_GroundTheory_Heights__Heights_HilbertSamuel_SectionBoundedMul_isMultiHomog_sub_665f79e9bd9f
