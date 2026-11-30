-- Prove2me | Theorems.hex_2f.hex_44.Thm_LateralTheory_EtaleFoundations_etale_semilinear_cohomology_operation_image_spec_of_hyp
-- name    : LateralTheory.EtaleFoundations.etale_semilinear_cohomology_operation_image_spec_of_hyp
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-29T19:34:34.577163+00:00
-- url     : https://prove2.me/theorems/2f44235d-ec85-598b-a5ae-b3e8e5b79139
-- title:
--   Etale Foundations: etale semilinear cohomology operation image spec of hyp
-- statement:
--   The Etale Foundations construction uses the etale semilinear cohomology operation image spec of hyp property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/TateTwists/EtaleSemilinearCohomologyOperationImageSpecOfHyp.lean#L7-L13
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/TateTwists/EtaleSemilinearCohomologyOperationImageSpecOfHyp.lean#L7-L13

import Definitions.hex_db.hex_b3.Def_Development_EtaleCohomology_TateTwists_EtaleCohomologyOperationCompOfImageSpec
import Definitions.hex_33.hex_b2.Def_Development_EtaleCohomology_TateTwists_EtaleSemilinearCohomologyOperationImageSpecOfHyp
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory Limits AlgebraicGeometry Opposite CochainComplex CochainComplex.HomComplex GlobalTheory.EtC
open LateralTheory LateralTheory.EtaleFoundations

theorem LateralTheory.EtaleFoundations.etale_semilinear_cohomology_operation_image_spec_of_hyp
    (hImage₂ : ∀ (S R : Type) [CommRing S] [CommRing R] {I : Cx S} {J : Cx R} (ρ : SemiMap I J),
      (∀ (E : Spc) (n : ℤ) (α : Cocycle ((chains S).obj E) I n), ∃ β : Cocycle ((chains R).obj E) J n, ρ.IsImage α.1 β.1) ∧
      ∀ (E : Spc) (n : ℤ) (α : Cocycle ((chains S).obj E) I n) (β : Cocycle ((chains R).obj E) J n),
        ρ.IsImage α.1 β.1 → ρ.op.app E n (CohomologyClass.mk α) = CohomologyClass.mk β) :
    EtaleSemilinearCohomologyOperationImageSpec := by sorry
