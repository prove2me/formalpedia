-- Prove2me | Theorems.hex_31.hex_35.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_PowerBlockOldPartSurj_exists_chartForm_bd50ad1c3f13
-- name    : P2M_GroundTheory_Heights__Heights_HilbertSamuel_PowerBlockOldPartSurj_exists_chartForm_bd50ad1c3f13
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-29T12:10:07.449136+00:00
-- url     : https://prove2.me/theorems/31353536-19b1-5905-a5ee-eaae10f600ee
-- title:
--   P2 M Ground Theory Heights  Heights Hilbert Samuel Power Block Old Part Surj exists chart Form bd50ad1c3f13: P2 M Ground Theory Heights  Heights Hilbert Samuel Power Block Old Part Surj exists chart F
-- statement:
--   The P2 M Ground Theory Heights  Heights Hilbert Samuel Power Block Old Part Surj exists chart Form bd50ad1c3f13 construction uses the P2 M Ground Theory Heights  Heights Hilbert Samuel Power Block Old Part Surj exists chart Form bd50ad1c3f13 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HilbertSamuel/PPowerBlockOldPartSurj.lean#L190-L206
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HilbertSamuel/PPowerBlockOldPartSurj.lean#L190-L206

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

theorem P2M_GroundTheory_Heights__Heights_HilbertSamuel_PowerBlockOldPartSurj_exists_chartForm_bd50ad1c3f13 (y : (Σ k, ι k) → Ω) (c : ∀ k, ι k) (hc : ∀ k, y ⟨k, c k⟩ ≠ 0) (e : K → ℤ) {t : Ω}
    (ht : t * ∏ k, y ⟨k, c k⟩ ^ (-e k) ∈ chartRingZ y c) :
    ∃ (N δ : K → ℕ) (G : MRing ι), IsMultiHomog G δ ∧ (∀ k, (δ k : ℤ) = e k + N k) ∧
      aeval y G = t * ∏ k, y ⟨k, c k⟩ ^ N k := by sorry

alias «GroundTheory».«Heights₂».«Heights».«HilbertSamuel».«PowerBlockOldPartSurj».«exists_chartForm» := P2M_GroundTheory_Heights__Heights_HilbertSamuel_PowerBlockOldPartSurj_exists_chartForm_bd50ad1c3f13
