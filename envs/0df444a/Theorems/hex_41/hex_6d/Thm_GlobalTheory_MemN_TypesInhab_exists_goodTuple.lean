-- Prove2me | Theorems.hex_41.hex_6d.Thm_GlobalTheory_MemN_TypesInhab_exists_goodTuple
-- name    : GlobalTheory.MemN.TypesInhab.exists_goodTuple
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-03T20:08:23.351768+00:00
-- url     : https://prove2.me/theorems/416dfa7a-1aca-5846-9391-02757f38569a
-- title:
--   Types Inhab: exists good Tuple
-- statement:
--   The Types Inhab construction uses the exists good Tuple property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/ExistsTypesIdempotentCoefficients.lean#L315-L327
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/ExistsTypesIdempotentCoefficients.lean#L315-L327

import Mathlib
import Definitions.hex_e6.hex_50.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_GoodChi
import Definitions.hex_c1.hex_8a.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsCharpoly
import Definitions.hex_70.hex_8b.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_GoodTupleConditionOfIdempotentZero
import Definitions.hex_8c.hex_ff.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ExistsTameGenAtOfValuationSubring
import Definitions.hex_0f.hex_29.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsTypesIdempotentCoefficients
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions GlobalTheory.Mem GlobalTheory.MemN NumberField IsDedekindDomain Formalism.ConjugateSelfDual ReciprocityTheory.Gal Polynomial
open GlobalTheory GlobalTheory.MemN GlobalTheory.MemN.TypesInhab

theorem GlobalTheory.MemN.TypesInhab.exists_goodTuple {B : Base} {C : Cols B} {W : RowsRest B C} {χ : Chi B.toPre}
    {nd : NData B.R B.host W.what₂} {A : NAut nd} (T : NTypes A) (hχ : HasChi nd χ) (hg : GoodChi B.toPre χ) :
    ∃ f, T.goodTuple f := by sorry
