-- Prove2me | Theorems.hex_2d.hex_fd.Thm_GlobalTheory_PrincDvr_pow_not_mem_span_succ
-- name    : GlobalTheory.PrincDvr.pow_not_mem_span_succ
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-12T07:30:19.310871+00:00
-- url     : https://prove2.me/theorems/2dfd41cd-af32-5c1e-9fd2-e55d1bc47c78
-- title:
--   Princ Dvr: pow not mem span succ
-- statement:
--   The Princ Dvr construction uses the pow not mem span succ property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsLocalHomCompleteDVRPrincipalMaximalIdeal.lean#L12-L20
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsLocalHomCompleteDVRPrincipalMaximalIdeal.lean#L12-L20

import Mathlib
import Definitions.hex_d6.hex_b9.Def_Development_AbelianVarietyTheory_Definitions_Degenerations_AdmissiblePadicIntMaximalIdeal
import Definitions.hex_51.hex_4a.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsCompleteDvrInjectiveLocal
import Definitions.hex_cb.hex_5e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsLocalHomCompleteDVRPrincipalMaximalIdeal
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open IsLocalRing
open GlobalTheory GlobalTheory.PrincDvr
variable {B : Type} [CommRing B] [IsLocalRing B] {ϖ : B}

theorem GlobalTheory.PrincDvr.pow_not_mem_span_succ (hm : maximalIdeal B = Ideal.span {ϖ}) (hϖ : ϖ ∈ nonZeroDivisors B) (n : ℕ) :
    ϖ ^ n ∉ Ideal.span {ϖ ^ (n + 1)} := by sorry
