-- Prove2me | Theorems.hex_02.hex_21.Thm_GlobalTheory_heightOne_prime_locallyPrincipal_of_factorial_localization
-- name    : GlobalTheory.heightOne_prime_locallyPrincipal_of_factorial_localization
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-17T04:47:24.142658+00:00
-- url     : https://prove2.me/theorems/02216e93-0644-5baf-90e4-ed87aaef9360
-- title:
--   Global Theory: height One prime locally Principal of factorial localization
-- statement:
--   The Global Theory construction uses the height One prime locally Principal of factorial localization property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/HeightOnePrimePrincipalLocal.lean#L13-L93
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/HeightOnePrimePrincipalLocal.lean#L13-L93

import Mathlib
import Definitions.hex_d8.hex_d1.Def_Development_AbelianVarietyTheory_Definitions_Divisors_ExistsIsLogMult
import Definitions.hex_13.hex_7e.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsEtCoord
import Definitions.hex_f3.hex_6e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SumOrdSubOneLeOrdWedgeDifferentials
import Definitions.hex_3d.hex_a3.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IntersectionNumberPullbackProportionalOfProporti
import Definitions.hex_c0.hex_48.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HeightOnePrimePrincipalLocal
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory Limits AlgebraicGeometry TopologicalSpace Filter
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.AnForm.R
open ReciprocityTheory.ChartRestriction.G.Out (nonzeroLocus)
open GlobalTheory GlobalTheory.Cartier GlobalTheory.TopForm GlobalTheory.CechPic GlobalTheory.QCoh GlobalTheory.Discrepancy GlobalTheory.LogPair
open GlobalTheory

theorem GlobalTheory.heightOne_prime_locallyPrincipal_of_factorial_localization : ∀ (R S : Type) [CommRing R] [IsDomain R] [IsNoetherianRing R] [CommRing S] [IsDomain S] [Algebra R S] (p P : Ideal R) [p.IsPrime] [IsLocalization.AtPrime S p] [UniqueFactorizationMonoid S], P.IsPrime → P ≤ p → P ≠ ⊥ → (∀ Q : Ideal R, Q.IsPrime → Q ≠ ⊥ → Q ≤ P → Q = P) → ∃ a ∈ P, a ≠ 0 ∧ ∃ t ∉ p, ∀ g ∈ P, ∃ r, t * g = a * r := by sorry
