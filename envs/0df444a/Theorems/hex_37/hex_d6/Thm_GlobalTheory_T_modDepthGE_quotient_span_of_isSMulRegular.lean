-- Prove2me | Theorems.hex_37.hex_d6.Thm_GlobalTheory_T_modDepthGE_quotient_span_of_isSMulRegular
-- name    : GlobalTheory.T.modDepthGE_quotient_span_of_isSMulRegular
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-29T18:47:13.765682+00:00
-- url     : https://prove2.me/theorems/37d66a2d-5df9-4b90-a7de-a7aa3c0d6a75
-- title:
--   T: mod Depth GE quotient span of is SMul Regular
-- statement:
--   The T construction uses the mod Depth GE quotient span of is SMul Regular property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ModDepthGEQuotientMapSpanSingletonStatement.lean#L8-L9
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ModDepthGEQuotientMapSpanSingletonStatement.lean#L8-L9

import Mathlib
import Definitions.hex_ba.hex_04.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ModDepthGEQuotientMapSpanSingleton
import Mathlib
import Definitions.hex_e0.hex_9b.Def_ReciprocityTheory_CommutativeAlgebra_CohenMacaulay_ModDepthGE
import Definitions.hex_9c.hex_86.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PurityFree
import Definitions.hex_b5.hex_af.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ModDepthGEQuotientMapSpanSingletonStatement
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

theorem GlobalTheory.T.modDepthGE_quotient_span_of_isSMulRegular : ∀ (R A : Type) [CommRing R] [IsLocalRing R] [IsNoetherianRing R] [CommRing A] [Algebra R A] [Module.Finite R A] (f : R), f ∈ maximalIdeal R → ∀ [IsLocalRing (R ⧸ Ideal.span {f})], IsSMulRegular A f → ∀ n : ℕ, ReciprocityTheory.CA.ModDepthGE R A (n + 1) → ReciprocityTheory.CA.ModDepthGE (R ⧸ Ideal.span {f}) (A ⧸ (Ideal.span {f}).map (algebraMap R A)) n := by sorry
