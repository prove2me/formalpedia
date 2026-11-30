-- Prove2me | solution 1 for GlobalTheory.Eis.Conv.blk_rat
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-29T19:20:37.63867+00:00
-- url     : https://prove2.me/submissions/7f5ed55d-c0fc-4cb0-aaf8-0079957c31b0

import Mathlib
import Definitions.hex_56.hex_8d.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ValHalfInf
import Definitions.hex_28.hex_ce.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_OneMemEntries
import Theorems.hex_fa.hex_77.Thm_GlobalTheory_Eis_Conv_mem_rat
import Theorems.hex_d7.hex_f8.Thm_GlobalTheory_Eis_Conv_blocks_mem

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.Eis GlobalTheory.Eis.Conv
open Matrix Formalism.UG GlobalTheory.Doubling
open scoped NNReal
variable {E A : Type} [Field E] [CommRing A] [Nontrivial A] (j : E →+* A) {n ι : Type} [Fintype n] [DecidableEq n]
  [Fintype ι] [DecidableEq ι] (e : n ⊕ n ≃ ι)
namespace GlobalTheory.Eis.Conv
theorem _root_.solution {a d : GL n A} (ha : a ∈ (bc j).range) (hd : d ∈ (bc j).range) : blkGL e (a, d) ∈ (bc j).range :=
  (mem_rat j).2 (blocks_mem e ((mem_rat j).1 ha) (fun _ _ => zero_mem _) (fun _ _ => zero_mem _) ((mem_rat j).1 hd))
end GlobalTheory.Eis.Conv
