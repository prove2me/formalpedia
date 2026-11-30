-- Prove2me | Theorems.hex_12.hex_b9.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_KoszulCechComplex_kosExt_of_card_5ad46d83e60e
-- name    : P2M_GroundTheory_Heights__Heights_HilbertSamuel_KoszulCechComplex_kosExt_of_card_5ad46d83e60e
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-29T12:03:26.030141+00:00
-- url     : https://prove2.me/theorems/12b996a4-c260-5f34-8257-1cb08e69cc46
-- title:
--   P2 M Ground Theory Heights  Heights Hilbert Samuel Koszul Cech Complex kos Ext of card 5ad46d83e60e: P2 M Ground Theory Heights  Heights Hilbert Samuel Koszul Cech Complex kos Ext of card 5ad46d83e60e
-- statement:
--   The P2 M Ground Theory Heights  Heights Hilbert Samuel Koszul Cech Complex kos Ext of card 5ad46d83e60e construction uses the P2 M Ground Theory Heights  Heights Hilbert Samuel Koszul Cech Complex kos Ext of card 5ad46d83e60e property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HilbertSamuel/PKoszulCechComplex.lean#L243-L245
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HilbertSamuel/PKoszulCechComplex.lean#L243-L245

import Mathlib
import Definitions.hex_f3.hex_64.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_StatementsKoszulCech
import Definitions.hex_4f.hex_c7.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_PGenTwistGenerated
import Definitions.hex_04.hex_1b.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_PKoszulCechComplex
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
open GroundTheory.Heights₂.Heights.HilbertSamuel.KoszulCechComplex
set_option linter.unusedSectionVars false
open KoszulCech GenTwistGenerated
variable {S : Type} [CommRing S] {K : Type} [Fintype K] [LinearOrder K] {ι : K → Type}
  [∀ k, Fintype (ι k)] [∀ k, LinearOrder (ι k)]

theorem P2M_GroundTheory_Heights__Heights_HilbertSamuel_KoszulCechComplex_kosExt_of_card_5ad46d83e60e {V : Ideal (MRingOver S ι)} {R q n : ℕ} (φ : KosC S ι V R q n) {T : Finset (Fin R)}
    (h : T.card = q) : kosExt φ T = φ ⟨T, h⟩ := by sorry

alias «GroundTheory».«Heights₂».«Heights».«HilbertSamuel».«KoszulCechComplex».«kosExt_of_card» := P2M_GroundTheory_Heights__Heights_HilbertSamuel_KoszulCechComplex_kosExt_of_card_5ad46d83e60e
