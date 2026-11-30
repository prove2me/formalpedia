-- Prove2me | solution 1 for GlobalTheory.FinGL.PosOne.mem_unip
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-29T00:50:00.780905+00:00
-- url     : https://prove2.me/submissions/09b039d1-5e5c-4fd5-b3e3-3b099d19e74c

import Mathlib
import Definitions.hex_d4.hex_0f.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SplitDoublingNBlock
import Definitions.hex_9b.hex_e3.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FinrankMirabolicWhittakerEigenspaceStatement
import Definitions.hex_d8.hex_9c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SymmetricPositionCharMultiplicityEqSumDegenerate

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
theorem _root_.solution {g : GL (Fin r) F} : g ∈ unip F r ↔
    ∀ i j : Fin r, j.val ≤ i.val → (g : Matrix (Fin r) (Fin r) F) i j = (1 : Matrix (Fin r) (Fin r) F) i j := by
  constructor
  · intro hg i j hj
    rcases hj.lt_or_eq with h | h
    · rw [unip_lower hg (show j < i from h), one_apply_ne (fun e => by rw [e] at h; omega)]
    · obtain rfl : j = i := Fin.ext h
      rw [unip_diag hg, one_apply_eq]
  · intro h
    refine ⟨fun i j hij => ?_, fun i => by rw [h i i le_rfl, one_apply_eq]⟩
    have hij' : j.val < i.val := hij
    rw [h i j hij'.le, one_apply_ne (fun e => by rw [e] at hij'; omega)]
end GlobalTheory.FinGL.PosOne
