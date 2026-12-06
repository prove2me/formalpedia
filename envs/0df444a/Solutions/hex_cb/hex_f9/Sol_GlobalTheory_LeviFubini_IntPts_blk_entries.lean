-- Prove2me | solution 1 for GlobalTheory.LeviFubini.IntPts.blk_entries
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-12-05T19:48:22.845414+00:00
-- url     : https://prove2.me/submissions/f58d08e0-b70b-460c-979b-23a29838c96d

import Mathlib
import Definitions.hex_66.hex_9f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_UNInjective
import Definitions.hex_32.hex_3b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HasCompactSupportTwistedConstantTermSplitPlace
import Definitions.hex_af.hex_7c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MaximalCompactParabolicUnipotentEq
import Theorems.hex_3a.hex_23.Thm_Formalism_DivisionValues_W5_blk
import Theorems.hex_5f.hex_b0.Thm_GlobalTheory_BCT_CtLevel_blk_val
import Theorems.hex_eb.hex_10.Thm_GlobalTheory_LocalData_isLocalField


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Matrix Polynomial Filter GlobalTheory.CuspRep GlobalTheory.PRep Formalism.UG Formalism.BasicNotions GlobalTheory.UnitaryBC Formalism.L2.Host GlobalTheory.BCT
open scoped Classical TensorProduct
attribute [local instance] GlobalTheory.LocalData.complRel GlobalTheory.LocalData.isLocalField
noncomputable section
open GlobalTheory GlobalTheory.LeviFubini GlobalTheory.LeviFubini.IntPts
variable {E : Type} [Field E] [NumberField E] [IsCMField E]
namespace GlobalTheory.LeviFubini.IntPts
theorem _root_.solution {a b n : ℕ} (h : a + b = n) (w : Pl E) (O : Subring (w.adicCompletion E))
    (m : GLw a w × GLw b w) (X : Matrix (Fin a) (Fin b) (w.adicCompletion E))
    (h1 : ∀ i j, m.1.val i j ∈ O) (h2 : ∀ i j, m.2.val i j ∈ O) (hX : ∀ i j, X i j ∈ O) (i j : Fin n) :
    (blk h w m X).val i j ∈ O := by
  rw [CtLevel.blk_val]
  obtain ⟨i, rfl⟩ := (CtLevel.blkEq h).surjective i
  obtain ⟨j, rfl⟩ := (CtLevel.blkEq h).surjective j
  rw [reindex_apply, submatrix_apply, Equiv.symm_apply_apply, Equiv.symm_apply_apply]
  rcases i with i | i <;> rcases j with j | j
  · rw [fromBlocks_apply₁₁]; exact h1 i j
  · rw [fromBlocks_apply₁₂, Matrix.mul_apply]
    exact Subring.sum_mem _ fun k _ => Subring.mul_mem _ (h1 i k) (hX k j)
  · rw [fromBlocks_apply₂₁]; exact Subring.zero_mem _
  · rw [fromBlocks_apply₂₂]; exact h2 i j
end GlobalTheory.LeviFubini.IntPts
