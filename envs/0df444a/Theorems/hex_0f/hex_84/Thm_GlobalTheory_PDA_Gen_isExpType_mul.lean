-- Prove2me | Theorems.hex_0f.hex_84.Thm_GlobalTheory_PDA_Gen_isExpType_mul
-- name    : GlobalTheory.PDA.Gen.isExpType_mul
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-29T01:09:23.123166+00:00
-- url     : https://prove2.me/theorems/0f849cfe-13b7-5772-aebe-fe1f93ee38a9
-- title:
--   Gen: is Exp Type mul
-- statement:
--   The Gen construction uses the is Exp Type mul property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsIsPreDividedPowersOfGenerators.lean#L25-L73
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsIsPreDividedPowersOfGenerators.lean#L25-L73

import Mathlib
import Definitions.hex_f0.hex_22.Def_Development_AbelianVarietyTheory_Definitions_Divisors_RatBasisLinearIndependentInt
import Definitions.hex_d0.hex_6f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsIsPreDividedPowersOfGenerators
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open DividedPowers GlobalTheory.Cris GlobalTheory.PDA PowerSeries
open GlobalTheory GlobalTheory.PDA GlobalTheory.PDA.Gen
variable {B : Type} [CommRing B]

theorem GlobalTheory.PDA.Gen.isExpType_mul {f g : PowerSeries B} (hf : IsExpType f) (hg : IsExpType g) :
    IsExpType (f * g) := by sorry
