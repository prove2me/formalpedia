-- Prove2me | solution 1 for GlobalTheory.T.leviWhittakerColumnCharacter_eigen_vecMul_ne_bot
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-29T04:57:19.157766+00:00
-- url     : https://prove2.me/submissions/5df6f53d-8713-4112-ae56-dd6bb202d5d9

import Mathlib
import Definitions.hex_fc.hex_ba.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LeviWhittakerColumnCharacterEigenVecMulNeBot
import Definitions.hex_db.hex_df.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_EigCongr
import Definitions.hex_14.hex_37.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LeviWhittakerColumnCharacterEigenVecMulNeBotStatement
import Theorems.hex_3d.hex_b6.Thm_GlobalTheory_FinGL_LeviWh_eig_colChar_vecMul_ne_bot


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
theorem _root_.solution : ∀ (F : Type) [Field F] (ψ : AddChar F ℂ) (r : ℕ) (V : Type) [AddCommGroup V] [Module ℂ V] (b : Fin r → ℕ) (σ : Representation ℂ (blockTri (κ := F) b) V) (k : Fin r) (l : Fin r → F) (h : blockTri (κ := F) b), (∀ i j, ((h : GL (Fin r) F) : Matrix (Fin r) (Fin r) F) i j ≠ (1 : Matrix (Fin r) (Fin r) F) i j → i < k ∧ j < k) → eig σ (colSet F b k.val) (colChar ψ b k l) ≠ ⊥ → eig σ (colSet F b k.val) (colChar ψ b k (Matrix.vecMul l ((h : GL (Fin r) F) : Matrix (Fin r) (Fin r) F))) ≠ ⊥ := by
  first | exact @GlobalTheory.FinGL.LeviWh.eig_colChar_vecMul_ne_bot | exact GlobalTheory.FinGL.LeviWh.eig_colChar_vecMul_ne_bot | (intros; apply GlobalTheory.FinGL.LeviWh.eig_colChar_vecMul_ne_bot <;> assumption)
end _root_.GlobalTheory.T
