-- Prove2me | Theorems.hex_18.hex_7a.Thm_P2M_GlobalTheory_CMVal_TrivAbove_one_coord__97fc0ed23e6e
-- name    : P2M_GlobalTheory_CMVal_TrivAbove_one_coord__97fc0ed23e6e
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-02T18:04:08.571639+00:00
-- url     : https://prove2.me/theorems/187a3029-41e6-5047-b71d-12394218bc3c
-- title:
--   P2 M Global Theory CMVal Triv Above one coord  97fc0ed23e6e: P2 M Global Theory CMVal Triv Above one coord  97fc0ed23e6e
-- statement:
--   The P2 M Global Theory CMVal Triv Above one coord  97fc0ed23e6e construction uses the P2 M Global Theory CMVal Triv Above one coord  97fc0ed23e6e property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsRepTrivialAbove.lean#L15-L15
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsRepTrivialAbove.lean#L15-L15

import Mathlib
import Definitions.hex_18.hex_06.Def_Formalism_PairingDivisors_StatementA
import Definitions.hex_cc.hex_9c.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsFinSetSplitPlacesCoprimeConductor
import Definitions.hex_19.hex_2b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MemCompletedOrderIffPlacewiseStatement
import Definitions.hex_7b.hex_b1.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_FiniteOrderValuation_WeakApprox
import Definitions.hex_b2.hex_d0.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsRepTrivialAbove
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain GlobalTheory.CMVal
open GlobalTheory GlobalTheory.CMVal GlobalTheory.CMVal.TrivAbove
variable {E : Type} [Field E] [NumberField E]

theorem P2M_GlobalTheory_CMVal_TrivAbove_one_coord__97fc0ed23e6e (w : HeightOneSpectrum (𝓞 E)) : (1 : Af E) w = 1 := by sorry

alias «GlobalTheory».«CMVal».«TrivAbove».«one_coord'» := P2M_GlobalTheory_CMVal_TrivAbove_one_coord__97fc0ed23e6e
