-- Prove2me | Theorems.hex_03.hex_2a.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_KoszulCechExact_eq_of_coeffs_473b6327c71f
-- name    : P2M_GroundTheory_Heights__Heights_HilbertSamuel_KoszulCechExact_eq_of_coeffs_473b6327c71f
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-29T12:10:00.130505+00:00
-- url     : https://prove2.me/theorems/032a05e0-f913-5d3f-af83-1ce3cc5457b9
-- title:
--   P2 M Ground Theory Heights  Heights Hilbert Samuel Koszul Cech Exact eq of coeffs 473b6327c71f: P2 M Ground Theory Heights  Heights Hilbert Samuel Koszul Cech Exact eq of coeffs 473b6327c71f
-- statement:
--   The P2 M Ground Theory Heights  Heights Hilbert Samuel Koszul Cech Exact eq of coeffs 473b6327c71f construction uses the P2 M Ground Theory Heights  Heights Hilbert Samuel Koszul Cech Exact eq of coeffs 473b6327c71f property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HilbertSamuel/PKoszulCechExact.lean#L125-L130
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HilbertSamuel/PKoszulCechExact.lean#L125-L130

import Mathlib
import Definitions.hex_bd.hex_e5.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_StatementsKoszulCechExact
import Definitions.hex_4f.hex_c7.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_PGenTwistGenerated
import Definitions.hex_29.hex_66.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_PKoszulCechExact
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
open MvPolynomial ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.ArakelovGeometry KoszulCech
noncomputable section
open GroundTheory.Heights₂.Heights.HilbertSamuel.KoszulCechExact
set_option linter.unusedSectionVars false
variable {S : Type} [CommRing S] {K : Type} [Fintype K] [LinearOrder K] {ι : K → Type}
  [∀ k, Fintype (ι k)] [∀ k, LinearOrder (ι k)] {V : Ideal (MRingOver S ι)} {R : ℕ}

theorem P2M_GroundTheory_Heights__Heights_HilbertSamuel_KoszulCechExact_eq_of_coeffs_473b6327c71f {p n : ℕ} {φ ψ : KosC S ι V R p n} (h : ∀ I, coeffs φ I = coeffs ψ I) : φ = ψ := by sorry

alias «GroundTheory».«Heights₂».«Heights».«HilbertSamuel».«KoszulCechExact».«eq_of_coeffs» := P2M_GroundTheory_Heights__Heights_HilbertSamuel_KoszulCechExact_eq_of_coeffs_473b6327c71f
