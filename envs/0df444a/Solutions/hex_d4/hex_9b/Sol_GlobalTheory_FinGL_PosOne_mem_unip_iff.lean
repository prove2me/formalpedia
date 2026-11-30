-- Prove2me | solution 1 for GlobalTheory.FinGL.PosOne.mem_unip_iff
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-29T01:04:16.956045+00:00
-- url     : https://prove2.me/submissions/9ca95e50-4802-428b-830d-782c4077d10f

import Mathlib
import Definitions.hex_d4.hex_0f.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SplitDoublingNBlock
import Definitions.hex_9b.hex_e3.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FinrankMirabolicWhittakerEigenspaceStatement
import Definitions.hex_d8.hex_9c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SymmetricPositionCharMultiplicityEqSumDegenerate
import Theorems.hex_fe.hex_36.Thm_GlobalTheory_FinGL_PosOne_mem_unip
import Theorems.hex_30.hex_5f.Thm_GlobalTheory_FinGL_PosOne_corner_apply
import Theorems.hex_af.hex_a0.Thm_GlobalTheory_FinGL_Mir_mem_unip


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.FinGL GlobalTheory.FinGL.PosOne
open GlobalTheory.FinGL Formalism.L2.DIV Module Matrix
variable {F : Type} [Field F] {r : ℕ}
namespace GlobalTheory.FinGL.PosOne
theorem _root_.solution {k : ℕ} (h : k + 1 ≤ r) (g : GL (Fin r) F) : g ∈ unip F r ↔
    ∃ hg : g ∈ tailUnip F r k, (corner h ⟨g, hg⟩ : GL (Fin (k + 1)) F) ∈ unip F (k + 1) := by
  constructor
  · intro hg
    refine ⟨mem_tailUnip.2 fun i j _ hj => mem_unip.1 hg i j hj, mem_unip.2 fun i j hj => ?_⟩
    rw [corner_apply, ← one_castLE h]
    exact mem_unip.1 hg _ _ hj
  · rintro ⟨hg, hc⟩
    refine mem_unip.2 fun i j hj => ?_
    by_cases hi : k ≤ i.val
    · exact mem_tailUnip.1 hg i j hi hj
    · have := mem_unip.1 hc ⟨i.val, by omega⟩ ⟨j.val, by omega⟩ hj
      rw [corner_apply, ← one_castLE h] at this
      exact this
end GlobalTheory.FinGL.PosOne
