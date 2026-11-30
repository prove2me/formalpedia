-- Prove2me | solution 1 for GlobalTheory.HcIrr.blockExt_out
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-28T05:54:00.252937+00:00
-- url     : https://prove2.me/submissions/1da4eeaf-7e74-4a4a-b896-30eca567137c

import Mathlib
import Definitions.hex_ef.hex_d8.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ParabLeBlockTri
import Definitions.hex_ef.hex_e9.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LeviTensorBlockExt

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.HcIrr
open Formalism.IrreducibleCountingLemmas.TYPES Formalism.L2.DIV
variable {K : Type} [Field K] [Fintype K] [DecidableEq K] {r s : ℕ}
namespace GlobalTheory.HcIrr
theorem _root_.solution (b : Fin r → Fin s) (c : Fin s) (g : GL {i // b i = c} K) (i j : Fin r)
    (h : ¬ (b i = c ∧ b j = c)) :
    (((blockExt b c g : blockTri (κ := K) (natBlocks b)) : GL (Fin r) K) : Matrix (Fin r) (Fin r) K) i j =
      (1 : Matrix (Fin r) (Fin r) K) i j :=
  extMat_out b c _ i j h
end GlobalTheory.HcIrr
