-- Prove2me | solution 1 for GlobalTheory.T.isProper_of_represents_hilbertFunctor_of_local
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-29T19:16:04.065187+00:00
-- url     : https://prove2.me/submissions/7ef70577-242d-4f84-8653-32d55ed034d7

import Mathlib
import Definitions.hex_36.hex_44.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsProperOfRepresentsHilbertFunctorOfLocal
import Mathlib
import Definitions.hex_d6.hex_04.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsHilbRep
import Definitions.hex_f0.hex_67.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ComapEqKerIff
import Definitions.hex_81.hex_dc.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsProperOfRepresentsHilbertFunctorOfLocalStatement
import Theorems.hex_4a.hex_c0.Thm_GlobalTheory_HilbGlue_isProper_of_represents_of_local_proper


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits GlobalTheory.HilbertSch GlobalTheory.HilbGlue
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : ∀ {S Z : Scheme.{0}} (z : Z ⟶ S) (r : ℕ) (H : Scheme.{0}) (u : GlobalTheory.HilbGlue.HPt z r H), (∀ (T : Scheme.{0}) (x : GlobalTheory.HilbGlue.HPt z r T), ∃! c : T ⟶ H, GlobalTheory.HilbGlue.HPt.map c u = x) → (∀ s : S, ∃ W : S.Opens, s ∈ W ∧ ∃ (T : Scheme.{0}) (y : GlobalTheory.HilbGlue.HPt z r T) (π : T ⟶ W.toScheme), IsProper π ∧ y.1 = π ≫ W.ι ∧ ∀ (Y : Scheme.{0}) (x : GlobalTheory.HilbGlue.HPt z r Y) (b : Y ⟶ W.toScheme), x.1 = b ≫ W.ι → ∃! c : Y ⟶ T, GlobalTheory.HilbGlue.HPt.map c y = x) → IsProper u.1 := by
  first | (exact @GlobalTheory.HilbGlue.isProper_of_represents_of_local_proper) | (exact GlobalTheory.HilbGlue.isProper_of_represents_of_local_proper) | (intros; apply GlobalTheory.HilbGlue.isProper_of_represents_of_local_proper  <;> assumption)
end _root_.GlobalTheory.T
