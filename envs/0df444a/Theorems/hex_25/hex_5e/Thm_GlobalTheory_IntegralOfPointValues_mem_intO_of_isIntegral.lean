-- Prove2me | Theorems.hex_25.hex_5e.Thm_GlobalTheory_IntegralOfPointValues_mem_intO_of_isIntegral
-- name    : GlobalTheory.IntegralOfPointValues.mem_intO_of_isIntegral
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-29T00:08:54.654131+00:00
-- url     : https://prove2.me/theorems/255e7d9e-b443-5f3d-a273-8a892eff8d62
-- title:
--   Integral Of Point Values: mem int O of is Integral
-- statement:
--   The Integral Of Point Values construction uses the mem int O of is Integral property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/IsIntegralOfDivisibleCharacters.lean#L9-L20
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/IsIntegralOfDivisibleCharacters.lean#L9-L20

import Mathlib
import Definitions.hex_65.hex_54.Def_Formalism_SharpRestriction_Divisibility_AbelianOpenPart_IsOpenPart
import Definitions.hex_69.hex_a6.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_IsIntegralOfDivisibleCharacters
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.MainNotions.DIV.Cons (intO)
open Polynomial
open GlobalTheory GlobalTheory.IntegralOfPointValues

theorem GlobalTheory.IntegralOfPointValues.mem_intO_of_isIntegral {C : Type} [NormedField C] [IsUltrametricDist C] {z : C}
    (hz : IsIntegral ↥(intO C) z) : z ∈ intO C := by sorry
