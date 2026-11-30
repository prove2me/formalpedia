-- Prove2me | Theorems.hex_45.hex_a3.Thm_P2M_GroundTheory_Heights__Heights_Kleiman_KHCechSES_lmap_injective_c714ae827565
-- name    : P2M_GroundTheory_Heights__Heights_Kleiman_KHCechSES_lmap_injective_c714ae827565
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-29T12:29:54.61713+00:00
-- url     : https://prove2.me/theorems/45a32c25-e7cf-56b6-9e03-712f6503c605
-- title:
--   P2 M Ground Theory Heights  Heights Kleiman KHCech SES lmap injective c714ae827565: P2 M Ground Theory Heights  Heights Kleiman KHCech SES lmap injective c714ae827565
-- statement:
--   The P2 M Ground Theory Heights  Heights Kleiman KHCech SES lmap injective c714ae827565 construction uses the P2 M Ground Theory Heights  Heights Kleiman KHCech SES lmap injective c714ae827565 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/KleimanAmpleness/PKHCechSES.lean#L50-L60
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/KleimanAmpleness/PKHCechSES.lean#L50-L60

import Mathlib
import Definitions.hex_86.hex_09.Def_GroundTheory_HeightsAndTheta_Heights_KleimanAmpleness_PKHCechMapDeg
import Definitions.hex_22.hex_b5.Def_GroundTheory_HeightsAndTheta_Heights_KleimanAmpleness_PKHCechSES
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
open GroundTheory GroundTheory.Heights₂ GroundTheory.Heights₂.Heights GroundTheory.Heights₂.Heights.Kleiman
open MvPolynomial ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.ArakelovGeometry
open GroundTheory.Heights₂.Heights.HilbertSamuel
noncomputable section
open GroundTheory.Heights₂.Heights.Kleiman.KHCechSES
set_option linter.unusedSectionVars false
variable {S : Type} [CommRing S] {K : Type} [Fintype K] [LinearOrder K] {ι : K → Type}
  [∀ k, Fintype (ι k)] [∀ k, LinearOrder (ι k)]
variable {M N : Type} [AddCommGroup M] [Module (MRingOver S ι) M] [Module S M]
  [IsScalarTower S (MRingOver S ι) M] [AddCommGroup N] [Module (MRingOver S ι) N] [Module S N]
  [IsScalarTower S (MRingOver S ι) N]

theorem P2M_GroundTheory_Heights__Heights_Kleiman_KHCechSES_lmap_injective_c714ae827565 {T : Submonoid (MRingOver S ι)} {f : M →ₗ[MRingOver S ι] N}
    (hf : Function.Injective f) : Function.Injective (KHTheoremS.lmap T f) := by sorry

alias «GroundTheory».«Heights₂».«Heights».«Kleiman».«KHCechSES».«lmap_injective» := P2M_GroundTheory_Heights__Heights_Kleiman_KHCechSES_lmap_injective_c714ae827565
