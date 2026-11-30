-- Prove2me | solution 1 for GlobalTheory.T.moduleFree_of_regular_of_free_quotient_local
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-29T18:49:54.155825+00:00
-- url     : https://prove2.me/submissions/192ae50a-f522-475c-a1d8-4dd5a72efcb3

import Mathlib
import Definitions.hex_46.hex_4e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ModuleFreeOfRegularOfFreeQuotientLocal
import Mathlib
import Definitions.hex_e0.hex_9b.Def_ReciprocityTheory_CommutativeAlgebra_CohenMacaulay_ModDepthGE
import Definitions.hex_9c.hex_86.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PurityFree
import Definitions.hex_fb.hex_ce.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ModuleFreeOfRegularOfFreeQuotientLocalStatement
import Theorems.hex_3b.hex_f2.Thm_GlobalTheory_AnnRegSeq_free_of_free_quotient_map


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open IsLocalRing
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : ∀ (R A : Type) [CommRing R] [IsLocalRing R] [IsNoetherianRing R] [CommRing A] [Algebra R A] [Module.Finite R A] (f : R), f ∈ maximalIdeal R → IsSMulRegular A f → Module.Free (R ⧸ Ideal.span {f}) (A ⧸ (Ideal.span {f}).map (algebraMap R A)) → Module.Free R A := by
  first | exact @GlobalTheory.AnnRegSeq.free_of_free_quotient_map | exact GlobalTheory.AnnRegSeq.free_of_free_quotient_map | (intros; apply GlobalTheory.AnnRegSeq.free_of_free_quotient_map <;> assumption)
end _root_.GlobalTheory.T
