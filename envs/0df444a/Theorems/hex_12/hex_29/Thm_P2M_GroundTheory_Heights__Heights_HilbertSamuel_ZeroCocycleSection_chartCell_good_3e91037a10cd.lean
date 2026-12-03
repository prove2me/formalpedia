-- Prove2me | Theorems.hex_12.hex_29.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_ZeroCocycleSection_chartCell_good_3e91037a10cd
-- name    : P2M_GroundTheory_Heights__Heights_HilbertSamuel_ZeroCocycleSection_chartCell_good_3e91037a10cd
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-28T16:49:26.508047+00:00
-- url     : https://prove2.me/theorems/12293d6e-66f6-5225-832e-01ed1e87b660
-- title:
--   P2 M Ground Theory Heights  Heights Hilbert Samuel Zero Cocycle Section chart Cell good 3e91037a10cd: P2 M Ground Theory Heights  Heights Hilbert Samuel Zero Cocycle Section chart Cell good 3e91037a10
-- statement:
--   The P2 M Ground Theory Heights  Heights Hilbert Samuel Zero Cocycle Section chart Cell good 3e91037a10cd construction uses the P2 M Ground Theory Heights  Heights Hilbert Samuel Zero Cocycle Section chart Cell good 3e91037a10cd property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HilbertSamuel/PZeroCocycleSection.lean#L176-L178
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HilbertSamuel/PZeroCocycleSection.lean#L176-L178

import Mathlib
import Definitions.hex_70.hex_41.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_StatementsZeroCocycleSection
import Definitions.hex_93.hex_cd.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_PZeroCocycleSection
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
open GroundTheory.Heights₂.Heights.HilbertSamuel.ZeroCocycleSection
set_option linter.unusedSectionVars false
open GenOnFibres
variable {K : Type} [Fintype K] {ι : K → Type} [∀ k, Fintype (ι k)]
variable {Ω : Type} [Field Ω] {y : (Σ k, ι k) → Ω}

theorem P2M_GroundTheory_Heights__Heights_HilbertSamuel_ZeroCocycleSection_chartCell_good_3e91037a10cd {c : ∀ k, ι k} (hc : ∀ k, y ⟨k, c k⟩ ≠ 0) :
    ∀ k, ∀ i ∈ (chartCell c).1 k, y ⟨k, i⟩ ≠ 0 := by sorry

alias «GroundTheory».«Heights₂».«Heights».«HilbertSamuel».«ZeroCocycleSection».«chartCell_good» := P2M_GroundTheory_Heights__Heights_HilbertSamuel_ZeroCocycleSection_chartCell_good_3e91037a10cd
