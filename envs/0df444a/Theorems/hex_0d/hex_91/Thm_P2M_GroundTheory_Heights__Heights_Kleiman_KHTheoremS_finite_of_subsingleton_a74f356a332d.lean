-- Prove2me | Theorems.hex_0d.hex_91.Thm_P2M_GroundTheory_Heights__Heights_Kleiman_KHTheoremS_finite_of_subsingleton_a74f356a332d
-- name    : P2M_GroundTheory_Heights__Heights_Kleiman_KHTheoremS_finite_of_subsingleton_a74f356a332d
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-28T15:17:33.768992+00:00
-- url     : https://prove2.me/theorems/0d91fdbb-ba89-51d7-8743-9e2c16127655
-- title:
--   P2 M Ground Theory Heights  Heights Kleiman KHTheorem S finite of subsingleton a74f356a332d: P2 M Ground Theory Heights  Heights Kleiman KHTheorem S finite of subsingleton a74f356a332d
-- statement:
--   The P2 M Ground Theory Heights  Heights Kleiman KHTheorem S finite of subsingleton a74f356a332d construction uses the P2 M Ground Theory Heights  Heights Kleiman KHTheorem S finite of subsingleton a74f356a332d property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/KleimanAmpleness/PKHTheoremS.lean#L24-L26
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/KleimanAmpleness/PKHTheoremS.lean#L24-L26

import Mathlib
import Definitions.hex_fa.hex_80.Def_GroundTheory_HeightsAndTheta_Heights_KleimanAmpleness_PKHTheoremSAux
import Definitions.hex_39.hex_4c.Def_GroundTheory_HeightsAndTheta_Heights_KleimanAmpleness_PKHTheoremS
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
open GroundTheory.Heights₂.Heights.Kleiman.KHTheoremS
variable {S : Type} [CommRing S] {K : Type} [Fintype K] [LinearOrder K] {ι : K → Type}
  [∀ k, Fintype (ι k)] [∀ k, LinearOrder (ι k)]

theorem P2M_GroundTheory_Heights__Heights_Kleiman_KHTheoremS_finite_of_subsingleton_a74f356a332d (X : Type) [AddCommGroup X] [Module S X] (h : Subsingleton X) :
    Module.Finite S X := by sorry

alias «GroundTheory».«Heights₂».«Heights».«Kleiman».«KHTheoremS».«finite_of_subsingleton» := P2M_GroundTheory_Heights__Heights_Kleiman_KHTheoremS_finite_of_subsingleton_a74f356a332d
