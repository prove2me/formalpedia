-- Prove2me | solution 1 for GlobalTheory.T.isKummerCharacterAtLevel_integral_matrix_conj
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-27T13:23:58.110856+00:00
-- url     : https://prove2.me/submissions/cc691d80-2c81-492a-86ba-b2d9c0d0262d

import Mathlib
import Definitions.hex_b8.hex_38.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_IsKummerCharacterAtLevelIntegralMatrixConj
import Definitions.hex_62.hex_2a.Def_Development_AbelianVarietyTheory_Definitions_Foundations_IsRootOne
import Definitions.hex_2f.hex_a0.Def_Development_AbelianVarietyTheory_Definitions_Foundations_EigenOfTwoStep
import Definitions.hex_26.hex_6e.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_IsKummerCharacterAtLevelIntegralMatrixConjStatement
import Theorems.hex_9e.hex_1a.Thm_GlobalTheory_KZ_H3_kum_kmap_sl


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory.KZ GlobalTheory.KZ.H3 Matrix
open scoped MatrixGroups TensorProduct
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : ∀ (Ω : Type) [Field Ω] [Algebra ℚ Ω] (ε : Ω →+* ℂ) (X : Tower Ω ε) (l : ℕ) [Fact l.Prime], ∀ n : ℕ, ∀ (m : Matrix (Fin 2) (Fin 2) ℤ) (x : X.Khat l) (χ : SL(2, ℤ) → ZMod (l ^ n)), 0 < m.det → Kum X l n x χ → Kum X l n (X.kmap l (X.sl (toGQ m)).toRingEquiv x) (fun δ => χ (cj m δ)) := by
  first | exact @GlobalTheory.KZ.H3.kum_kmap_sl | exact GlobalTheory.KZ.H3.kum_kmap_sl | (intros; apply GlobalTheory.KZ.H3.kum_kmap_sl <;> assumption)
end _root_.GlobalTheory.T
