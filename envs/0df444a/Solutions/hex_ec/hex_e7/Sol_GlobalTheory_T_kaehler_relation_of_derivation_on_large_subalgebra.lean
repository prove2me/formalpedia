-- Prove2me | solution 1 for GlobalTheory.T.kaehler_relation_of_derivation_on_large_subalgebra
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-28T01:41:35.980908+00:00
-- url     : https://prove2.me/submissions/a9c4da14-c937-4be8-9491-d2417b1de59b

import Mathlib
import Definitions.hex_30.hex_5f.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_KaehlerRelationOfDerivationOnLargeSubalgebra
import Definitions.hex_07.hex_ee.Def_Development_AbelianVarietyTheory_Definitions_Foundations_NotIsTrDataGaussianIntOne
import Definitions.hex_33.hex_f5.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_KaehlerRelationOfDerivationOnLargeSubalgebraStatement
import Theorems.hex_1d.hex_9c.Thm_GlobalTheory_AlmostEt_kaehler_rel_local


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory.AlmostEt
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : ∀ (A S : Type) [CommRing A] [CommRing S] [Algebra A S] (n : ℕ) (x y : Fin n → S), ∑ i, x i • KaehlerDifferential.D A S (y i) = 0 → ∃ T : Finset S, ∀ C : Subalgebra A S, (↑T : Set S) ⊆ C → (∀ i, y i ∈ C) → ∀ (M : Type) [AddCommGroup M] [Module S M] (D : S → M), IsDerOn C D → ∑ i, x i • D (y i) = 0 := by
  first | exact @GlobalTheory.AlmostEt.kaehler_rel_local | exact GlobalTheory.AlmostEt.kaehler_rel_local | (intros; apply GlobalTheory.AlmostEt.kaehler_rel_local <;> assumption)
end _root_.GlobalTheory.T
