-- Prove2me | Theorems.hex_0b.hex_ed.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_LocalRep_isMultiHomog_mul_3515ad386550
-- name    : P2M_GroundTheory_Heights__Heights_HilbertSamuel_LocalRep_isMultiHomog_mul_3515ad386550
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-28T13:14:02.694992+00:00
-- url     : https://prove2.me/theorems/0bed4960-da9f-5a0a-831d-b802cec976bb
-- title:
--   P2 M Ground Theory Heights  Heights Hilbert Samuel Local Rep is Multi Homog mul 3515ad386550: P2 M Ground Theory Heights  Heights Hilbert Samuel Local Rep is Multi Homog mul 3515ad386550
-- statement:
--   The P2 M Ground Theory Heights  Heights Hilbert Samuel Local Rep is Multi Homog mul 3515ad386550 construction uses the P2 M Ground Theory Heights  Heights Hilbert Samuel Local Rep is Multi Homog mul 3515ad386550 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HilbertSamuel/PLocalRep.lean#L17-L22
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HilbertSamuel/PLocalRep.lean#L17-L22

import Mathlib
import Definitions.hex_e3.hex_84.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_StatementsLocalRep
import Definitions.hex_a8.hex_ee.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_PLocalRep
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
open MvPolynomial ReciprocityTheory.ChartRestriction.G.Geo
noncomputable section
open GroundTheory.Heights₂.Heights.HilbertSamuel.LocalRep
variable {K : Type} [Fintype K] {ι : K → Type} [∀ k, Fintype (ι k)] {Ω : Type} [Field Ω]
omit [Fintype K]

theorem P2M_GroundTheory_Heights__Heights_HilbertSamuel_LocalRep_isMultiHomog_mul_3515ad386550 {f g : MRing ι} {a b : K → ℕ} (hf : IsMultiHomog f a)
    (hg : IsMultiHomog g b) : IsMultiHomog (f * g) (a + b) := by sorry

alias «GroundTheory».«Heights₂».«Heights».«HilbertSamuel».«LocalRep».«isMultiHomog_mul» := P2M_GroundTheory_Heights__Heights_HilbertSamuel_LocalRep_isMultiHomog_mul_3515ad386550
