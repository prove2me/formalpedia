-- Prove2me | solution 1 for GlobalTheory.T.exists_place_isPrimeOf_of_height_one_normal_localModel
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-12-04T13:51:42.119749+00:00
-- url     : https://prove2.me/submissions/43ae637d-e1e2-4923-a91d-033ad31b14cb

import Mathlib
import Definitions.hex_de.hex_44.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsPlaceIsPrimeOfOfHeightOneNormalLocalModel
import Mathlib
import Definitions.hex_a4.hex_56.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__GeometricallyConnectedOfIsIsoRestrict_f3ea578707b0384e
import Definitions.hex_10.hex_5c.Def_Development_AbelianVarietyTheory_Definitions_Divisors_ExistsIsLocModelIsPrimeOf
import Definitions.hex_1d.hex_13.Def_Development_AbelianVarietyTheory_Proofs_CoherentCohomologyProofs_MemRangeOfForallHeightEqOneOfIsReflexive
import Definitions.hex_05.hex_90.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsPlaceIsPrimeOfOfHeightOneNormalLocalModelStatement
import Theorems.hex_9e.hex_d6.Thm_GlobalTheory_FieldPair_exists_place_isPrimeOf_of_height_eq_one


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory GlobalTheory.FieldPair
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : ∀ {K : Type} [Field K] (cK : ℂ →+* K) (R : Subring K), IsLocModel cK R → IsIntegrallyClosed R →
    ∀ p : Ideal R, p.IsPrime → p.height = 1 →
    ∃ P0 : Place cK, P0.IsPrimeOf R ∧ ∀ g : R, g ≠ 0 → (P0.ord (g : K) = 0 ↔ g ∉ p) := by
  first | exact @GlobalTheory.FieldPair.exists_place_isPrimeOf_of_height_eq_one | exact GlobalTheory.FieldPair.exists_place_isPrimeOf_of_height_eq_one | (intros; apply GlobalTheory.FieldPair.exists_place_isPrimeOf_of_height_eq_one <;> assumption)
end _root_.GlobalTheory.T
