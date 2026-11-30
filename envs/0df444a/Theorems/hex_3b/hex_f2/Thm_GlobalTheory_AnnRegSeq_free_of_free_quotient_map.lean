-- Prove2me | Theorems.hex_3b.hex_f2.Thm_GlobalTheory_AnnRegSeq_free_of_free_quotient_map
-- name    : GlobalTheory.AnnRegSeq.free_of_free_quotient_map
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-29T18:45:31.02903+00:00
-- url     : https://prove2.me/theorems/3bf2bb70-5c52-52c2-9c82-8a6827a5e737
-- title:
--   Ann Reg Seq: free of free quotient map
-- statement:
--   The Ann Reg Seq construction uses the free of free quotient map property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ModuleFreeOfRegularOfFreeQuotientLocal.lean#L9-L30
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ModuleFreeOfRegularOfFreeQuotientLocal.lean#L9-L30

import Mathlib
import Definitions.hex_e0.hex_9b.Def_ReciprocityTheory_CommutativeAlgebra_CohenMacaulay_ModDepthGE
import Definitions.hex_9c.hex_86.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PurityFree
import Definitions.hex_ed.hex_61.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AnnihilatorQuotientSmulTopOfFree
import Definitions.hex_46.hex_4e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ModuleFreeOfRegularOfFreeQuotientLocal
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open IsLocalRing
open GlobalTheory GlobalTheory.AnnRegSeq

theorem GlobalTheory.AnnRegSeq.free_of_free_quotient_map (R A : Type) [CommRing R] [IsLocalRing R] [IsNoetherianRing R]
    [CommRing A] [Algebra R A] [Module.Finite R A] (f : R) (hf : f ∈ maximalIdeal R)
    (reg : IsSMulRegular A f)
    (hfree : Module.Free (R ⧸ Ideal.span {f}) (A ⧸ (Ideal.span {f}).map (algebraMap R A))) :
    Module.Free R A := by sorry
