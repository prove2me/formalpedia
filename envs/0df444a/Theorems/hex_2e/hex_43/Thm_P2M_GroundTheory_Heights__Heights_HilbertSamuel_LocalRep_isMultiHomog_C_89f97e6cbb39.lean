-- Prove2me | Theorems.hex_2e.hex_43.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_LocalRep_isMultiHomog_C_89f97e6cbb39
-- name    : P2M_GroundTheory_Heights__Heights_HilbertSamuel_LocalRep_isMultiHomog_C_89f97e6cbb39
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-28T13:12:31.531662+00:00
-- url     : https://prove2.me/theorems/2e4332bf-a4ad-5a4d-97a0-59b7434aa1ad
-- title:
--   P2 M Ground Theory Heights  Heights Hilbert Samuel Local Rep is Multi Homog C 89f97e6cbb39: P2 M Ground Theory Heights  Heights Hilbert Samuel Local Rep is Multi Homog C 89f97e6cbb39
-- statement:
--   The P2 M Ground Theory Heights  Heights Hilbert Samuel Local Rep is Multi Homog C 89f97e6cbb39 construction uses the P2 M Ground Theory Heights  Heights Hilbert Samuel Local Rep is Multi Homog C 89f97e6cbb39 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HilbertSamuel/PLocalRep.lean#L36-L43
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HilbertSamuel/PLocalRep.lean#L36-L43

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

theorem P2M_GroundTheory_Heights__Heights_HilbertSamuel_LocalRep_isMultiHomog_C_89f97e6cbb39 (r : ℤ) : IsMultiHomog (C r : MRing ι) 0 := by sorry

alias «GroundTheory».«Heights₂».«Heights».«HilbertSamuel».«LocalRep».«isMultiHomog_C» := P2M_GroundTheory_Heights__Heights_HilbertSamuel_LocalRep_isMultiHomog_C_89f97e6cbb39
