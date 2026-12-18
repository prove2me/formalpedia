-- Prove2me | Theorems.hex_44.hex_b7.Thm_UpperTheory_lattice_saturated_at_p_and_prime_to_p
-- name    : UpperTheory.lattice_saturated_at_p_and_prime_to_p
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-17T20:30:40.457698+00:00
-- url     : https://prove2.me/theorems/44b7fc4c-419c-5558-abe5-3e50616a0f9b
-- title:
--   Upper Theory: lattice saturated at p and prime to p
-- statement:
--   The Upper Theory construction uses the lattice saturated at p and prime to p property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/PAdicLatticeApproximation/LatticeSaturatedAtPAndPrimeToP.lean#L7-L28
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/PAdicLatticeApproximation/LatticeSaturatedAtPAndPrimeToP.lean#L7-L28

import Definitions.hex_50.hex_20.Def_Development_AutomorphicArithmetic_Foundations_GaloisRepresentations_SphericalCoordinates_WitSys
import Definitions.hex_e1.hex_3c.Def_Development_AutomorphicArithmetic_PAdicLatticeApproximation_PLatticeSaturatedAndCofinite
import Definitions.hex_0b.hex_a7.Def_Development_AutomorphicArithmetic_PAdicLatticeApproximation_LatticeSaturatedAtPAndPrimeToP
import Theorems.hex_03.hex_1a.Thm_Formalism_BaseCaseIdentities_OrdGE_X

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField
open GlobalTheory GlobalTheory.PELU GlobalTheory.UPel.HT GlobalTheory.LKTrip GlobalTheory.LKRes GlobalTheory.LKMid GlobalTheory.LKGeo UpperTheory.Gal.W2.Wit
open scoped TensorProduct

theorem UpperTheory.lattice_saturated_at_p_and_prime_to_p :
    ∀ (p : ℕ) [Fact p.Prime] (D : Datum p) (X : UpperTheory.Gal.W2.Wit.Sys D), (∀ w : VQ D, X.r w ∈ LaHat D → ∃ k : ℕ, p ^ k • w ∈ X.lat) ∧ (∀ w ∈ X.M, ∃ m : ℕ, 0 < m ∧ m.Coprime p ∧ m • w ∈ X.lat) ∧ ∀ w : VQ D, ∃ m : ℕ, m ≠ 0 ∧ m • w ∈ X.lat := by sorry
