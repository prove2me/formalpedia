-- Prove2me | Theorems.hex_35.hex_ee.Thm_GlobalTheory_CompanionTheory_Ar_Giv_LeadForm_unif
-- name    : GlobalTheory.CompanionTheory.Ar.Giv.LeadForm.unif
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-29T09:20:54.337154+00:00
-- url     : https://prove2.me/theorems/35eec5c0-eccf-53e8-b5e3-e4e647104780
-- title:
--   Lead Form: unif
-- statement:
--   The Lead Form construction uses the unif property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/AlgebraProofs/DualStackedExceptionalLeadingForm.lean#L272-L274
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/AlgebraProofs/DualStackedExceptionalLeadingForm.lean#L272-L274

import Mathlib
import Definitions.hex_73.hex_65.Def_GroundTheory_HeightsAndTheta_Heights_HeightKernels_StatementsDualStackedExcLead
import Definitions.hex_69.hex_f1.Def_Development_AutomorphicArithmetic_IntegralCasts_CapelliIdentities_DenominatorOfSpan
import Definitions.hex_29.hex_d0.Def_Development_AutomorphicArithmetic_IntegralCasts_CapelliIdentities_ImportsExtraLast
import Definitions.hex_0e.hex_f3.Def_Development_AutomorphicSpectrum_Proofs_AlgebraProofs_DualStackedExceptionalLeadingForm
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
open GroundTheory.Heights₂.Heights ReciprocityTheory.ChartRestriction.G.Geo MvPolynomial NumberField
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Giv GlobalTheory.CompanionTheory.Ar.Giv.LeadForm
noncomputable section

theorem GlobalTheory.CompanionTheory.Ar.Giv.LeadForm.unif {R : Type} [CommRing R] [IsDedekindDomain R] (P : Ideal R) (hP : P.IsMaximal) (h0 : P ≠ ⊥) :
    ∃ π : R, π ≠ 0 ∧ π ∈ P ∧ ∃ s : R, s ∉ P ∧ ∀ y ∈ P, ∃ c, s * y = π * c := by sorry
