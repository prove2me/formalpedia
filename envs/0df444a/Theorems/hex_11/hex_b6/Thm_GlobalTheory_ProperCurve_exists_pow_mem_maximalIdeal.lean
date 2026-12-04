-- Prove2me | Theorems.hex_11.hex_b6.Thm_GlobalTheory_ProperCurve_exists_pow_mem_maximalIdeal
-- name    : GlobalTheory.ProperCurve.exists_pow_mem_maximalIdeal
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-04T09:25:47.977494+00:00
-- url     : https://prove2.me/theorems/11b6cdc4-9fa9-5858-a7a8-3843b880f4c6
-- title:
--   Proper Curve: exists pow mem maximal Ideal
-- statement:
--   The Proper Curve construction uses the exists pow mem maximal Ideal property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/MemLocalSubringGenericPoint.lean#L59-L112
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/MemLocalSubringGenericPoint.lean#L59-L112

import Mathlib
import Definitions.hex_d5.hex_cb.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsTorsionFreeOfForallExists
import Definitions.hex_ef.hex_8f.Def_Development_AbelianVarietyTheory_Proofs_CovolumeBounds_IsProjOverIffIsProperAndExistsIsAmpleLB
import Definitions.hex_13.hex_f1.Def_Development_AbelianVarietyTheory_Proofs_AbelianSchemeLawProofs_ExistsLineBundleExtension
import Definitions.hex_82.hex_47.Def_Development_AbelianVarietyTheory_Proofs_CoherentCohomologyProofs_RingKrullDimQuotientEqOfMemMinimalPrimes
import Definitions.hex_9a.hex_cd.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MemLocalSubringGenericPoint
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open CategoryTheory AlgebraicGeometry TopologicalSpace Opposite Limits Polynomial
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open GlobalTheory GlobalTheory.ProperCurve
variable {k K : Type} [Field k] [Field K]

theorem GlobalTheory.ProperCurve.exists_pow_mem_maximalIdeal {R : Type} [CommRing R] [IsDomain R] [IsLocalRing R]
    [Ring.KrullDimLE 1 R] [Algebra R K] [IsFractionRing R K] {a : R}
    (ha : a ∈ IsLocalRing.maximalIdeal R) (ha0 : a ≠ 0) {t : K} (ht : t ≠ 0)
    (H : ∀ V : ValuationSubring K, (∀ r, algebraMap R K r ∈ V) → V.valuation (algebraMap R K a) < 1 →
      V.valuation t < 1) :
    ∃ N : ℕ, ∀ n, N ≤ n → ∃ r ∈ IsLocalRing.maximalIdeal R, algebraMap R K r = t ^ n := by sorry
