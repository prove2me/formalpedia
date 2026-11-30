-- Prove2me | Theorems.hex_2c.hex_94.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_QuotPartGraded_span_eq_22b553e405b2
-- name    : P2M_GroundTheory_Heights__Heights_HilbertSamuel_QuotPartGraded_span_eq_22b553e405b2
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-28T15:16:29.457241+00:00
-- url     : https://prove2.me/theorems/2c943cc7-5cc6-5b5a-bb6e-e12ec3624ee1
-- title:
--   P2 M Ground Theory Heights  Heights Hilbert Samuel Quot Part Graded span eq 22b553e405b2: P2 M Ground Theory Heights  Heights Hilbert Samuel Quot Part Graded span eq 22b553e405b2
-- statement:
--   The P2 M Ground Theory Heights  Heights Hilbert Samuel Quot Part Graded span eq 22b553e405b2 construction uses the P2 M Ground Theory Heights  Heights Hilbert Samuel Quot Part Graded span eq 22b553e405b2 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HilbertSamuel/PQuotPartGraded.lean#L47-L65
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HilbertSamuel/PQuotPartGraded.lean#L47-L65

import Mathlib
import Definitions.hex_67.hex_7b.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_StatementsQuotPartGraded
import Definitions.hex_4a.hex_41.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_PQuotPartGraded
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
open GroundTheory.Heights₂.Heights.HilbertSamuel.QuotPartGraded
variable {S : Type} [CommRing S] {K : Type} [Fintype K] {ι : K → Type} [∀ k, Fintype (ι k)]

theorem P2M_GroundTheory_Heights__Heights_HilbertSamuel_QuotPartGraded_span_eq_22b553e405b2 (c : K → ℤ) :
    Submodule.span S {p : MRingOver S ι | (∀ k, 0 ≤ c k) ∧ IsMultiHomog p (fun k => (c k).toNat)} =
      weightedHomogeneousSubmodule S (blockWeight ι) c := by sorry

alias «GroundTheory».«Heights₂».«Heights».«HilbertSamuel».«QuotPartGraded».«span_eq» := P2M_GroundTheory_Heights__Heights_HilbertSamuel_QuotPartGraded_span_eq_22b553e405b2
