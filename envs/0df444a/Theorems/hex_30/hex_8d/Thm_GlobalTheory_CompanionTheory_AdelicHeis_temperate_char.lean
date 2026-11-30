-- Prove2me | Theorems.hex_30.hex_8d.Thm_GlobalTheory_CompanionTheory_AdelicHeis_temperate_char
-- name    : GlobalTheory.CompanionTheory.AdelicHeis.temperate_char
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-28T13:45:07.871464+00:00
-- url     : https://prove2.me/theorems/308dc99b-1604-599e-b499-b9c83ce267bc
-- title:
--   Adelic Heis: temperate char
-- statement:
--   The Adelic Heis construction uses the temperate char property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/MembershipProofs/ThetaDistributionNonzeroAdmissible.lean#L32-L54
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/MembershipProofs/ThetaDistributionNonzeroAdmissible.lean#L32-L54

import Mathlib
import Definitions.hex_b9.hex_37.Def_Development_AbelianVarietyTheory_Definitions_Divisors_HilbertNinetyQuotientHomEqIff
import Definitions.hex_1a.hex_7c.Def_GroundTheory_GlobalFields_TateThesis_AdelicCharDual
import Definitions.hex_34.hex_6d.Def_Development_AutomorphicSpectrum_Proofs_MembershipProofs_ThetaDistributionNonzeroAdmissible
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix NumberField IsDedekindDomain GlobalTheory.WeilM MeasureTheory
open scoped TensorProduct Topology Classical
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.AdelicHeis

theorem GlobalTheory.CompanionTheory.AdelicHeis.temperate_char {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V] (g : V → ℂ) (hc : Continuous g)
    (hn : ∀ t, ‖g t‖ = 1) (h0 : g 0 = 1) (hadd : ∀ s t, g (s + t) = g s * g t) : g.HasTemperateGrowth := by sorry
