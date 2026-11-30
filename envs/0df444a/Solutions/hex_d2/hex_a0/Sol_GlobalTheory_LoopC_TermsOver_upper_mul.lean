-- Prove2me | solution 1 for GlobalTheory.LoopC.TermsOver.upper_mul
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-29T02:32:26.884049+00:00
-- url     : https://prove2.me/submissions/1fc78b49-a05e-4d17-b94c-f1df920d3372

import Mathlib
import Definitions.hex_70.hex_37.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_RowMinor
import Definitions.hex_93.hex_91.Def_Formalism_SharpRestriction_CuspSpanNormBounds_CongruenceAtSplitFrobeniusHolds
import Definitions.hex_3f.hex_c5.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_StandardBaseFlagComplementIntegralLatticeStatement
import Definitions.hex_47.hex_d9.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_DefiniteLatticeDiscriminantModuleCardDetSqStatement
import Definitions.hex_00.hex_4e.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_FrameTermCountSublatticeBoundStatement
import Definitions.hex_40.hex_3d.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_ExistsGramRepresentativeSizeLeHHSqStatement
import Definitions.hex_f9.hex_db.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_CountTermsGramClassOverSublattice
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
section
open NumberField Module Matrix Formalism.BasicNotions Formalism.MainNotions.S Formalism.MainNotions.S.Lat Formalism.MainNotions.S.Cnt GlobalTheory.LoopC
open scoped ENNReal Classical
attribute [local instance] Formalism.BasicNotions.Host.cmStar
namespace GlobalTheory.LoopC.TermsOver
private theorem upperTriangular_mul_and_diag {R : Type} [CommRing R] {n : ℕ} (B B' : Matrix (Fin n) (Fin n) R)
    (h0 : ∀ a b, b < a → B a b = 0) (h0' : ∀ a b, b < a → B' a b = 0) :
    (∀ a b, b < a → (B * B') a b = 0) ∧ ∀ a, (B * B') a a = B a a * B' a a := by
  refine ⟨fun a b hab => ?_, fun a => ?_⟩
  · rw [Matrix.mul_apply]
    refine Finset.sum_eq_zero fun k _ => ?_
    rcases lt_or_ge k a with hk | hk
    · rw [h0 a k hk, zero_mul]
    · rw [h0' k b (lt_of_lt_of_le hab hk), mul_zero]
  · rw [Matrix.mul_apply, Finset.sum_eq_single a]
    · intro k _ hka
      rcases lt_or_gt_of_ne hka with hk | hk
      · rw [h0 a k hk, zero_mul]
      · rw [h0' k a hk, mul_zero]
    · intro h
      exact absurd (Finset.mem_univ a) h
section ZE
variable {E : Type} [Field E] {n : ℕ}
end ZE
end GlobalTheory.LoopC.TermsOver
end

set_option autoImplicit false
open NumberField Module Matrix Formalism.BasicNotions Formalism.MainNotions.S Formalism.MainNotions.S.Lat Formalism.MainNotions.S.Cnt GlobalTheory.LoopC
open scoped ENNReal Classical
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory GlobalTheory.LoopC GlobalTheory.LoopC.TermsOver
namespace GlobalTheory.LoopC.TermsOver
theorem _root_.solution {R : Type} [CommRing R] {n : ℕ} (B B' : Matrix (Fin n) (Fin n) R)
    (h0 : ∀ a b, b < a → B a b = 0) (h1 : ∀ a, B a a = 1)
    (h0' : ∀ a b, b < a → B' a b = 0) (h1' : ∀ a, B' a a = 1) :
    (∀ a b, b < a → (B * B') a b = 0) ∧ (∀ a, (B * B') a a = 1) := by
  obtain ⟨hz, hd⟩ := upperTriangular_mul_and_diag B B' h0 h0'
  exact ⟨hz, fun a => by rw [hd, h1, h1', one_mul]⟩
end GlobalTheory.LoopC.TermsOver
