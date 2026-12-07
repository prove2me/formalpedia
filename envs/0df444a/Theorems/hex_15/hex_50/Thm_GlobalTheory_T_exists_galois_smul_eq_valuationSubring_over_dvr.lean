-- Prove2me | Theorems.hex_15.hex_50.Thm_GlobalTheory_T_exists_galois_smul_eq_valuationSubring_over_dvr
-- name    : GlobalTheory.T.exists_galois_smul_eq_valuationSubring_over_dvr
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T02:05:33.279359+00:00
-- url     : https://prove2.me/theorems/15508e91-5342-5a0c-a7b4-bed84d9f2653
-- title:
--   T: exists galois smul eq valuation Subring over dvr
-- statement:
--   The T construction uses the exists galois smul eq valuation Subring over dvr property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsGaloisSmulEqValuationSubringOverDvrStatement.lean#L10-L11
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsGaloisSmulEqValuationSubringOverDvrStatement.lean#L10-L11

import Mathlib
import Definitions.hex_fe.hex_cd.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsGaloisSmulEqValuationSubringOverDvr
import Definitions.hex_dd.hex_9c.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__TateUnramifiedOfTorsionUnramified_0b5d84df6035189c
import Definitions.hex_8c.hex_90.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsGaloisSmulEqValuationSubringOverDvrStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj AlgebraicGeometry
open scoped CategoryTheory.Obj CategoryTheory.MonObj Pointwise
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open GlobalTheory.HTLat GlobalTheory.Published GlobalTheory.Published.AbVarRed IsLocalRing
attribute [local instance] Over.cartesianMonoidalCategory
set_option maxHeartbeats 1000000

theorem GlobalTheory.T.exists_galois_smul_eq_valuationSubring_over_dvr : ∀ (R K : Type) [CommRing R] [IsDomain R] [IsDiscreteValuationRing R] [Field K] [Algebra R K] [IsFractionRing R K] (Ω : Type) [Field Ω] [Algebra K Ω] [IsGalois K Ω] (V V' : ValuationSubring Ω), IsAbove R K V.toSubring → IsAbove R K V'.toSubring → ∃ g : Ω ≃ₐ[K] Ω, g • V = V' := by sorry
