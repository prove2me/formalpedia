-- Prove2me | Theorems.hex_25.hex_f3.Thm_GlobalTheory_CompanionTheory_Ar_Num_orbit_map_pow
-- name    : GlobalTheory.CompanionTheory.Ar.Num.orbit_map_pow
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-29T09:11:49.334592+00:00
-- url     : https://prove2.me/theorems/25f3c065-331a-406f-9c06-eed213620e26
-- title:
--   Num: orbit map pow
-- statement:
--   The Num construction uses the orbit map pow property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/AlgebraProofs/LocalComparisonOfOrbitsHolds.lean#L11-L15
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/AlgebraProofs/LocalComparisonOfOrbitsHolds.lean#L11-L15

import Mathlib
import Definitions.hex_53.hex_d7.Def_Development_AutomorphicSpectrum_Definitions_DivisibilityTowers_BundleChernComparison
import Definitions.hex_4b.hex_5f.Def_Development_AutomorphicSpectrum_Definitions_CommutativeAlgebra_LieLatticeData
import Definitions.hex_1c.hex_40.Def_GroundTheory_HeightsAndTheta_Heights_DiscreteValuationNumbers_StatementsFlagIndependence
import Definitions.hex_f6.hex_bb.Def_Development_AutomorphicSpectrum_Proofs_DivisibilityProofs_CoSeriesThreeStep
import Definitions.hex_3e.hex_ea.Def_Development_AutomorphicSpectrum_Proofs_AlgebraProofs_LocalComparisonOfOrbitsHolds
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MvPolynomial GroundTheory.Heights₂.Heights.NumbersDVR GlobalTheory.CompanionTheory.Ar.Num NumberField
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Num

theorem GlobalTheory.CompanionTheory.Ar.Num.orbit_map_pow {A B : Type} (e : A → B) (a : Equiv.Perm A) (b : Equiv.Perm B)
    (he : ∀ t, e (a t) = b (e t)) (n : ℕ) (t : A) : e ((a ^ n) t) = (b ^ n) (e t) := by sorry
