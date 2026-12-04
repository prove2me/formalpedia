-- Prove2me | Theorems.hex_1b.hex_9e.Thm_GlobalTheory_MemN_TypesInhab_isGood_comp
-- name    : GlobalTheory.MemN.TypesInhab.isGood_comp
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-03T10:08:53.907975+00:00
-- url     : https://prove2.me/theorems/1b9ee7c4-d024-5434-b09a-90d26641b543
-- title:
--   Types Inhab: is Good comp
-- statement:
--   The Types Inhab construction uses the is Good comp property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/ExistsTypesIdempotentCoefficients.lean#L296-L303
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/ExistsTypesIdempotentCoefficients.lean#L296-L303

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

theorem GlobalTheory.MemN.TypesInhab.isGood_comp {n g : ℕ} [Fact g.Prime] {P Q J : Type} (e : P ≃ Q) {f : Q → (ZMod g)[X]}
    {χ : Q → J → (ZMod g)ˣ} (h : Formalism.CyclotomicNorms.IsGood n g f χ) :
    Formalism.CyclotomicNorms.IsGood n g (fun v => f (e v)) (fun v => χ (e v)) := by sorry
