-- Prove2me | Theorems.hex_09.hex_a3.Thm_UpperTheory_exists_lattice_lift_congr_mod_coprime
-- name    : UpperTheory.exists_lattice_lift_congr_mod_coprime
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-17T20:42:29.579505+00:00
-- url     : https://prove2.me/theorems/09a3a0ea-e15b-51b2-b7ed-5578b73f6444
-- title:
--   Upper Theory: exists lattice lift congr mod coprime
-- statement:
--   The Upper Theory construction uses the exists lattice lift congr mod coprime property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/PAdicLatticeApproximation/ExistsLatticeLiftCongrModCoprime.lean#L8-L51
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/PAdicLatticeApproximation/ExistsLatticeLiftCongrModCoprime.lean#L8-L51

import Definitions.hex_50.hex_20.Def_Development_AutomorphicArithmetic_Foundations_GaloisRepresentations_SphericalCoordinates_WitSys
import Definitions.hex_79.hex_5f.Def_Development_AutomorphicArithmetic_PAdicLatticeApproximation_ExistsLatticeApproxModNCompletedLattice
import Definitions.hex_8e.hex_55.Def_Development_AutomorphicArithmetic_PAdicLatticeApproximation_ExistsLatticeLiftCongrModCoprime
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

theorem UpperTheory.exists_lattice_lift_congr_mod_coprime :
    ∀ (p : ℕ) [Fact p.Prime] (D : Datum p) (X : UpperTheory.Gal.W2.Wit.Sys D), ∃ f : ℕ → D.La →+ X.lat, ∀ n : ℕ, 0 < n → n.Coprime p → ∀ a : D.La, ∃ e ∈ LaHat D, X.r (f n a : VQ D) = inAf D a + n • e := by sorry
