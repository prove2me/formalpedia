-- Prove2me | solution 1 for GlobalTheory.InvolutionTraceUnit.mem_of_invol
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-12-04T18:29:20.921705+00:00
-- url     : https://prove2.me/submissions/c6ddfc19-60c3-4a84-8537-21b5ccfaf67b

import Mathlib
import Definitions.hex_0a.hex_02.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsUnifAt
import Definitions.hex_20.hex_d0.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_UnitLemmaGroup
import Definitions.hex_f1.hex_fa.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsUnitLength
import Theorems.hex_e0.hex_2e.Thm_GlobalTheory_LFun_IsSatVecU_map


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory GlobalTheory.InvolutionTraceUnit
open Polynomial IsLocalRing
variable {O : Type} [CommRing O] [IsDomain O] [IsLocalRing O]
namespace GlobalTheory.InvolutionTraceUnit
theorem _root_.solution (s : O →+* O) (hs : ∀ x, s (s x) = x) {a : O} (ha : a ∈ maximalIdeal O) :
    s a ∈ maximalIdeal O := by
  rw [mem_maximalIdeal, mem_nonunits_iff] at ha ⊢
  intro h
  exact ha (hs a ▸ h.map s)
end GlobalTheory.InvolutionTraceUnit
