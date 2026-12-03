-- Prove2me | Theorems.hex_1a.hex_1c.Thm_GlobalTheory_EtC_PrHomotopy_aw_zero_eq_wa_zero
-- name    : GlobalTheory.EtC.PrHomotopy.aw_zero_eq_wa_zero
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-12-03T01:30:18.548679+00:00
-- url     : https://prove2.me/theorems/1a1cf4af-9b68-59ba-a845-baaaa9907178
-- title:
--   Pr Homotopy: aw zero eq wa zero
-- statement:
--   The Pr Homotopy construction uses the aw zero eq wa zero property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsAlexanderWhitneyDiagonalSwapHomotopy.lean#L23-L24
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsAlexanderWhitneyDiagonalSwapHomotopy.lean#L23-L24

import Mathlib
import Definitions.hex_e0.hex_e8.Def_Development_AbelianVarietyTheory_Definitions_Divisors_DivisorSupportCondition
import Definitions.hex_47.hex_fc.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SecClass
import Definitions.hex_41.hex_a0.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PrismChainComplexBoundaryIdentitiesStatement
import Definitions.hex_bd.hex_b7.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AlexanderWhitneyDiagonalAndSwapChainMapsStatement
import Definitions.hex_a1.hex_3b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_StandardSimplexFacePairsAcyclicPositiveDegreeStatement
import Definitions.hex_b1.hex_b9.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsAlexanderWhitneyDiagonalSwapHomotopy
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory Limits AlgebraicGeometry Opposite CochainComplex CochainComplex.HomComplex GlobalTheory.EtC
open GlobalTheory GlobalTheory.EtC GlobalTheory.EtC.PrHomotopy

theorem GlobalTheory.EtC.PrHomotopy.aw_zero_eq_wa_zero : Pr.aw 0 = Pr.wa 0 := by sorry
