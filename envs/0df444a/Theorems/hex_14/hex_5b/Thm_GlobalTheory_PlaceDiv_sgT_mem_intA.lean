-- Prove2me | Theorems.hex_14.hex_5b.Thm_GlobalTheory_PlaceDiv_sgT_mem_intA
-- name    : GlobalTheory.PlaceDiv.sgT_mem_intA
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-12-03T09:14:02.17495+00:00
-- url     : https://prove2.me/theorems/145b4031-2ee9-552b-ac9d-af91c89e427e
-- title:
--   Place Div: sg T mem int A
-- statement:
--   The Place Div construction uses the sg T mem int A property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SatakeParameters/LocalMatrixDoubleCosetOfElementaryDivisors.lean#L67-L72
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SatakeParameters/LocalMatrixDoubleCosetOfElementaryDivisors.lean#L67-L72

import Mathlib
import Definitions.hex_b8.hex_15.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_IsIdemOfAlgebraMap
import Definitions.hex_c4.hex_54.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_MemIntegralFiniteAdelesTensorIffLocalOrders
import Definitions.hex_bb.hex_ec.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_LocalMatrixDoubleCosetOfElementaryDivisors
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice IsDedekindDomain NumberField GlobalTheory.PlaceComp
open scoped TensorProduct Matrix
open GlobalTheory GlobalTheory.PlaceDiv
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E]

theorem GlobalTheory.PlaceDiv.sgT_mem_intA (v : HeightOneSpectrum (𝓞 F)) {y : Fv F v ⊗[F] E} (hy : y ∈ ordAt E v) :
    sgT E v y ∈ intA F E := by sorry
