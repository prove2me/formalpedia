-- Prove2me | Theorems.hex_47.hex_5e.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_adjoin_isNoetherianRing_b01818f14851
-- name    : P2M_GroundTheory_Heights__Heights_HilbertSamuel_adjoin_isNoetherianRing_b01818f14851
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-29T04:26:45.024614+00:00
-- url     : https://prove2.me/theorems/475eeb7b-282f-5599-b28a-4311ed1adcef
-- title:
--   P2 M Ground Theory Heights  Heights Hilbert Samuel adjoin is Noetherian Ring b01818f14851: P2 M Ground Theory Heights  Heights Hilbert Samuel adjoin is Noetherian Ring b01818f14851
-- statement:
--   The P2 M Ground Theory Heights  Heights Hilbert Samuel adjoin is Noetherian Ring b01818f14851 construction uses the P2 M Ground Theory Heights  Heights Hilbert Samuel adjoin is Noetherian Ring b01818f14851 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HilbertSamuel/StatementsRelSecM.lean#L41-L44
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HilbertSamuel/StatementsRelSecM.lean#L41-L44

import Mathlib
import Definitions.hex_a9.hex_0f.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_StatementsRelLatticeFinite
import Definitions.hex_6a.hex_29.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_StatementsRelSecM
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
variable {K : Type*} [Fintype K] {ι : K → Type*} [∀ k, Fintype (ι k)] {Ω : Type*} [Field Ω]

theorem P2M_GroundTheory_Heights__Heights_HilbertSamuel_adjoin_isNoetherianRing_b01818f14851 {m : ℕ} (g : Fin m → Ω) : IsNoetherianRing (Algebra.adjoin ℤ (Set.range g)) := by sorry

alias «GroundTheory».«Heights₂».«Heights».«HilbertSamuel».«adjoin_isNoetherianRing» := P2M_GroundTheory_Heights__Heights_HilbertSamuel_adjoin_isNoetherianRing_b01818f14851
