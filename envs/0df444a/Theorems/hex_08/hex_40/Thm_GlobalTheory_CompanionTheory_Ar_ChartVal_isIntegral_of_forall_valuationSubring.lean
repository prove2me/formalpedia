-- Prove2me | Theorems.hex_08.hex_40.Thm_GlobalTheory_CompanionTheory_Ar_ChartVal_isIntegral_of_forall_valuationSubring
-- name    : GlobalTheory.CompanionTheory.Ar.ChartVal.isIntegral_of_forall_valuationSubring
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-27T09:31:15.254536+00:00
-- url     : https://prove2.me/theorems/084067f6-c1f4-48f6-a675-5a1b6c3bee2a
-- title:
--   Chart Val: is Integral of forall valuation Subring
-- statement:
--   The Chart Val construction uses the is Integral of forall valuation Subring property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/GeometryProofs/ChartLatticeNormMembership.lean#L7-L94
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/GeometryProofs/ChartLatticeNormMembership.lean#L7-L94

import Mathlib
import Definitions.hex_0e.hex_c1.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ArithmeticHilbertSamuelLowerBound
import Definitions.hex_67.hex_ff.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_ChartLatticeNormMembership
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open ReciprocityTheory.ChartRestriction.G.Geo
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.ChartVal

theorem GlobalTheory.CompanionTheory.Ar.ChartVal.isIntegral_of_forall_valuationSubring {R Ω : Type} [CommRing R] [Field Ω] [Algebra R Ω]
    (hf : Function.Injective (algebraMap R Ω)) (a : Ω)
    (H : ∀ V : ValuationSubring Ω, (∀ r : R, algebraMap R Ω r ∈ V) → a ∈ V) : IsIntegral R a := by sorry
