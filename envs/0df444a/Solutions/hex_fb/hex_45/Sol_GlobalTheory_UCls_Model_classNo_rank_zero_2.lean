-- Prove2me | solution 2 for GlobalTheory.UCls.Model.classNo_rank_zero
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-12-03T15:39:06.288517+00:00
-- url     : https://prove2.me/submissions/dfa3fafa-85a9-422f-8492-0f8e279d2d1a

import Mathlib
import Definitions.hex_26.hex_c7.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsKMOne
import Definitions.hex_94.hex_81.Def_Development_AbelianVarietyTheory_Definitions_Divisors_TorusNoLeClassNoRankOne
import Theorems.hex_b1.hex_3b.Thm_GlobalTheory_UCls_Model_one_le_classNo

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.UCls GlobalTheory.UCls.Model
open NumberField IsDedekindDomain Matrix GlobalTheory.AdLat GlobalTheory.UCls
open scoped TensorProduct
variable {F E : Type} [Field F] [NumberField F] [Field E] [Algebra F E] {n : ℕ}
variable (c : E ≃ₐ[F] E) (G : Matrix (Fin n) (Fin n) E) (L : Set (Fin n → E)) (M : ℕ)
namespace GlobalTheory.UCls.Model
theorem _root_.solution (G : Matrix (Fin 0) (Fin 0) E) (L : Set (Fin 0 → E)) : classNo c G L M = 1 := by
  refine le_antisymm ?_ (one_le_classNo c G L M)
  unfold classNo
  rw [ENat.card_le_one_iff_subsingleton]
  constructor
  rintro ⟨a⟩ ⟨b⟩
  exact congrArg (Quot.mk _) (Subtype.ext (Subsingleton.elim _ _))
end GlobalTheory.UCls.Model
