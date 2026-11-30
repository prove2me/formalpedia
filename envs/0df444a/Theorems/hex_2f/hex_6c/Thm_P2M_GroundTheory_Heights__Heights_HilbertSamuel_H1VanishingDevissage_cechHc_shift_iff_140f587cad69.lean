-- Prove2me | Theorems.hex_2f.hex_6c.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_H1VanishingDevissage_cechHc_shift_iff_140f587cad69
-- name    : P2M_GroundTheory_Heights__Heights_HilbertSamuel_H1VanishingDevissage_cechHc_shift_iff_140f587cad69
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-29T04:21:37.503364+00:00
-- url     : https://prove2.me/theorems/2f6c1040-dea2-5497-a48f-26219126e827
-- title:
--   P2 M Ground Theory Heights  Heights Hilbert Samuel H1 Vanishing Devissage cech Hc shift iff 140f587cad69: P2 M Ground Theory Heights  Heights Hilbert Samuel H1 Vanishing Devissage cech Hc shift iff 14
-- statement:
--   The P2 M Ground Theory Heights  Heights Hilbert Samuel H1 Vanishing Devissage cech Hc shift iff 140f587cad69 construction uses the P2 M Ground Theory Heights  Heights Hilbert Samuel H1 Vanishing Devissage cech Hc shift iff 140f587cad69 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HilbertSamuel/CechHcSubsingletonOfBij.lean#L38-L41
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HilbertSamuel/CechHcSubsingletonOfBij.lean#L38-L41

import Mathlib
import Definitions.hex_24.hex_83.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_ImportsTail
import Definitions.hex_4a.hex_41.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_PQuotPartGraded
import Definitions.hex_9c.hex_4c.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_H1VanishGeneratedOfLocalizedSubsingleton
import Definitions.hex_a1.hex_b8.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_CechHcSubsingletonOfBij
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
open MvPolynomial ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.AI.I1 ReciprocityTheory.ChartRestriction.G.ArakelovGeometry
noncomputable section
open GroundTheory.Heights₂.Heights.HilbertSamuel.H1VanishingDevissage
variable {S : Type} [CommRing S] {K : Type} [Fintype K] [LinearOrder K] {ι : K → Type}
  [∀ k, Fintype (ι k)] [∀ k, LinearOrder (ι k)]
  {M : Type} [AddCommGroup M] [Module (MRingOver S ι) M] [Module S M] [IsScalarTower S (MRingOver S ι) M]

theorem P2M_GroundTheory_Heights__Heights_HilbertSamuel_H1VanishingDevissage_cechHc_shift_iff_140f587cad69 (𝓜 : (K → ℤ) → Submodule S M) (c x : K → ℤ) (n : ℕ) :
    Subsingleton (KH.cechHc ι (fun d => 𝓜 (d + c)) x n) ↔ Subsingleton (KH.cechHc ι 𝓜 (x + c) n) := by sorry

alias «GroundTheory».«Heights₂».«Heights».«HilbertSamuel».«H1VanishingDevissage».«cechHc_shift_iff» := P2M_GroundTheory_Heights__Heights_HilbertSamuel_H1VanishingDevissage_cechHc_shift_iff_140f587cad69
