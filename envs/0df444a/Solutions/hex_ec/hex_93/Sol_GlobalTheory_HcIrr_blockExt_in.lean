-- Prove2me | solution 1 for GlobalTheory.HcIrr.blockExt_in
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-29T01:47:21.393137+00:00
-- url     : https://prove2.me/submissions/22a51e8f-51bf-4e13-81aa-f167a17c33b9

import Mathlib
import Definitions.hex_ef.hex_d8.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ParabLeBlockTri
import Definitions.hex_ef.hex_e9.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LeviTensorBlockExt
import Theorems.hex_53.hex_15.Thm_GlobalTheory_HcIrr_extMat_in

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
theorem _root_.solution (b : Fin r → Fin s) (c : Fin s) (g : GL {i // b i = c} K) (i j : {i // b i = c}) :
    (((blockExt b c g : blockTri (κ := K) (natBlocks b)) : GL (Fin r) K) : Matrix (Fin r) (Fin r) K) i.1 j.1 =
      (g : Matrix _ _ K) i j :=
  extMat_in b c _ i j
end GlobalTheory.HcIrr
