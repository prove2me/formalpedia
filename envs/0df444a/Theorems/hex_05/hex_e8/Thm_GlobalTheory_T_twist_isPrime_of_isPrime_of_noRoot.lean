-- Prove2me | Theorems.hex_05.hex_e8.Thm_GlobalTheory_T_twist_isPrime_of_isPrime_of_noRoot
-- name    : GlobalTheory.T.twist_isPrime_of_isPrime_of_noRoot
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-28T01:38:24.289138+00:00
-- url     : https://prove2.me/theorems/05e8c548-d138-59de-ad50-f3d3110c8796
-- title:
--   T: twist is Prime of is Prime of no Root
-- statement:
--   The T construction uses the twist is Prime of is Prime of no Root property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/MetricProofs/TwistIsPrimeStatement.lean#L7-L8
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/MetricProofs/TwistIsPrimeStatement.lean#L7-L8

import Mathlib
import Definitions.hex_5b.hex_7b.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_TwistIsPrime
import Mathlib
import Definitions.hex_32.hex_b8.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_IsHorizontalTwist
import Definitions.hex_16.hex_59.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_TwistIsPrimeStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MvPolynomial ReciprocityTheory.ChartRestriction.G.Geo MeasureTheory GlobalTheory.CompanionTheory.Ar.Tw
set_option maxHeartbeats 1000000

theorem GlobalTheory.T.twist_isPrime_of_isPrime_of_noRoot : ∀ (K : Type) [Fintype K] (ι : K → Type) [∀ k, Fintype (ι k)] (p : ℕ) (W : Ideal (MRing ι)), W.IsPrime → NoRoot p W → (twist p W).IsPrime := by sorry
