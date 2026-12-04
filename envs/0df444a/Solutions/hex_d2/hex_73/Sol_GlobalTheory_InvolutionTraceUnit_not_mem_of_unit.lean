-- Prove2me | solution 1 for GlobalTheory.InvolutionTraceUnit.not_mem_of_unit
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-12-04T18:29:24.553102+00:00
-- url     : https://prove2.me/submissions/ff5c93c6-ff37-4dac-ae78-41db6d91e974

import Mathlib
import Definitions.hex_0a.hex_02.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsUnifAt
import Definitions.hex_20.hex_d0.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_UnitLemmaGroup
import Definitions.hex_f1.hex_fa.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsUnitLength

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
theorem _root_.solution {a : O} (ha : IsUnit a) : a ∉ maximalIdeal O := by
  rw [mem_maximalIdeal, mem_nonunits_iff]
  exact not_not.2 ha
end GlobalTheory.InvolutionTraceUnit
