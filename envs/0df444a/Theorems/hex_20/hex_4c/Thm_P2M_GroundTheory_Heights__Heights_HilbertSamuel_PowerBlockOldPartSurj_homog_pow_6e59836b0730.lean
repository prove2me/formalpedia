-- Prove2me | Theorems.hex_20.hex_4c.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_PowerBlockOldPartSurj_homog_pow_6e59836b0730
-- name    : P2M_GroundTheory_Heights__Heights_HilbertSamuel_PowerBlockOldPartSurj_homog_pow_6e59836b0730
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-29T12:10:19.997677+00:00
-- url     : https://prove2.me/theorems/204c6d66-4cdd-57fc-b64e-c7e46f8430e6
-- title:
--   P2 M Ground Theory Heights  Heights Hilbert Samuel Power Block Old Part Surj homog pow 6e59836b0730: P2 M Ground Theory Heights  Heights Hilbert Samuel Power Block Old Part Surj homog pow 6e59836b0730
-- statement:
--   The P2 M Ground Theory Heights  Heights Hilbert Samuel Power Block Old Part Surj homog pow 6e59836b0730 construction uses the P2 M Ground Theory Heights  Heights Hilbert Samuel Power Block Old Part Surj homog pow 6e59836b0730 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HilbertSamuel/PPowerBlockOldPartSurj.lean#L92-L98
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HilbertSamuel/PPowerBlockOldPartSurj.lean#L92-L98

import Mathlib
import Definitions.hex_0e.hex_dd.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_StatementsPowerBlockOldPartSurj
import Definitions.hex_51.hex_6a.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_PPowerBlockOldPartSurj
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
set_option linter.unusedSectionVars false
open GroundTheory.Heights₂.Heights.HilbertSamuel.PowerBlockOldPartSurj
variable {K : Type} [Fintype K] {ι : K → Type} [∀ k, Fintype (ι k)] {Ω : Type} [Field Ω]

theorem P2M_GroundTheory_Heights__Heights_HilbertSamuel_PowerBlockOldPartSurj_homog_pow_6e59836b0730 {f : MRing ι} {a : K → ℕ} (hf : IsMultiHomog f a) (n : ℕ) :
    IsMultiHomog (f ^ n) (n • a) := by sorry

alias «GroundTheory».«Heights₂».«Heights».«HilbertSamuel».«PowerBlockOldPartSurj».«homog_pow» := P2M_GroundTheory_Heights__Heights_HilbertSamuel_PowerBlockOldPartSurj_homog_pow_6e59836b0730
