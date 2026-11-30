-- Prove2me | solution 1 for GlobalTheory.FinGL.GGFree.sg_mem
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-29T00:47:47.302592+00:00
-- url     : https://prove2.me/submissions/5d31b2d1-1580-463f-b0ba-3b401a31ddb5

import Mathlib
import Definitions.hex_d4.hex_0f.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SplitDoublingNBlock
import Definitions.hex_81.hex_a8.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsColReduced
import Definitions.hex_75.hex_3c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_WhittakerSpaceDimFiniteGLLeOne
import Theorems.hex_ff.hex_36.Thm_GlobalTheory_FinGL_GGFree_sg_apply

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.FinGL GlobalTheory.FinGL.GGFree
open GlobalTheory.FinGL Formalism.L2.DIV Module
variable {F : Type} [Field F] {r : ℕ}
namespace GlobalTheory.FinGL.GGFree
theorem _root_.solution {u : GL (Fin r) F} (hu : u ∈ unip F r) : sg u ∈ unip F r := by
  refine ⟨fun i j hij => ?_, fun i => ?_⟩
  · rw [sg_apply]
    exact unip_lower hu (Fin.rev_lt_rev.2 hij)
  · rw [sg_apply]
    exact unip_diag hu _
end GlobalTheory.FinGL.GGFree
