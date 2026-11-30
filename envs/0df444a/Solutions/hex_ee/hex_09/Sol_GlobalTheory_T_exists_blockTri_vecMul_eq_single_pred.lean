-- Prove2me | solution 1 for GlobalTheory.T.exists_blockTri_vecMul_eq_single_pred
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-29T04:50:20.194505+00:00
-- url     : https://prove2.me/submissions/cd491db8-15d8-4ad8-97f7-fc3dd9adec18

import Mathlib
import Definitions.hex_e5.hex_2c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsBlockTriVecMulEqSinglePred
import Definitions.hex_db.hex_df.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_EigCongr
import Definitions.hex_41.hex_f0.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsBlockTriVecMulEqSinglePredStatement
import Theorems.hex_a0.hex_eb.Thm_GlobalTheory_FinGL_LeviWh_exists_blockTri_vecMul_eq_single


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory.FinGL GlobalTheory.FinGL.LeviWh Formalism.L2.DIV Module
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : ∀ (F : Type) [Field F] (r : ℕ) (b : Fin r → ℕ), Monotone b → ∀ (k k' : Fin r), k'.val + 1 = k.val → ∀ l : Fin r → F, l ≠ 0 → (∀ i, l i ≠ 0 → i < k ∧ b i = b k) → ∃ h : blockTri (κ := F) b, (∀ i j, ((h : GL (Fin r) F) : Matrix (Fin r) (Fin r) F) i j ≠ (1 : Matrix (Fin r) (Fin r) F) i j → i < k ∧ j < k) ∧ Matrix.vecMul l ((h : GL (Fin r) F) : Matrix (Fin r) (Fin r) F) = Pi.single k' 1 := by
  first | exact @GlobalTheory.FinGL.LeviWh.exists_blockTri_vecMul_eq_single | exact GlobalTheory.FinGL.LeviWh.exists_blockTri_vecMul_eq_single | (intros; apply GlobalTheory.FinGL.LeviWh.exists_blockTri_vecMul_eq_single <;> assumption)
end _root_.GlobalTheory.T
