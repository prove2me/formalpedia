-- Prove2me | solution 2 for GlobalTheory.GenericFreeness.exists_hasBasisAway_of_finiteType
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-29T02:23:24.744159+00:00
-- url     : https://prove2.me/submissions/8e30afd3-cc91-449f-a874-7f63c44062f1

import Mathlib
import Definitions.hex_8c.hex_ba.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ExistsPowSmulMemRangeOfSurjectiveBaseChange
import Theorems.hex_de.hex_87.Thm_GlobalTheory_GenericFreeness_quotientsFreeAway_of_finiteType
import Theorems.hex_a3.hex_39.Thm_GlobalTheory_GenericFreeness_exists_hasBasisAway_of_finite_algebra

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Submodule TensorProduct
open GlobalTheory
open GlobalTheory.GenericFreeness
universe u v
variable (R : Type*) [CommRing R] [IsDomain R] (A : Type*) [CommRing A] [Algebra R A]
variable {R A}
namespace GlobalTheory.GenericFreeness
theorem _root_.solution [IsNoetherianRing R] [Algebra.FiniteType R A]
    (M : Type v) [AddCommGroup M] [Module R M] [Module A M] [IsScalarTower R A M]
    [Module.Finite A M] : ∃ a : R, a ≠ 0 ∧ HasBasisAway a (⊥ : Submodule R M) ⊤ := by
  simpa using quotientsFreeAway_of_finiteType (R := R) (A := R)
    exists_hasBasisAway_of_finite_algebra A M ⊥ fg_bot
end GlobalTheory.GenericFreeness
