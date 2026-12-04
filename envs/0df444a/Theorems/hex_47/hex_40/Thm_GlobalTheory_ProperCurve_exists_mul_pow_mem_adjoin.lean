-- Prove2me | Theorems.hex_47.hex_40.Thm_GlobalTheory_ProperCurve_exists_mul_pow_mem_adjoin
-- name    : GlobalTheory.ProperCurve.exists_mul_pow_mem_adjoin
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-04T09:25:27.502739+00:00
-- url     : https://prove2.me/theorems/47409754-da21-5c1d-a2ba-2c6fb1156207
-- title:
--   Proper Curve: exists mul pow mem adjoin
-- statement:
--   The Proper Curve construction uses the exists mul pow mem adjoin property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/MemLocalSubringGenericPoint.lean#L20-L44
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/MemLocalSubringGenericPoint.lean#L20-L44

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

theorem GlobalTheory.ProperCurve.exists_mul_pow_mem_adjoin {R : Type} [CommRing R] [Algebra R K] {t y : K} (ht : t ≠ 0)
    (hy : y ∈ Algebra.adjoin R {t⁻¹}) : ∃ n : ℕ, ∀ m, n ≤ m → y * t ^ m ∈ Algebra.adjoin R {t} := by sorry
