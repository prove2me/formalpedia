-- Prove2me | Theorems.hex_3f.hex_b8.Thm_GlobalTheory_MemN_TypesInhab_twoChar_apply
-- name    : GlobalTheory.MemN.TypesInhab.twoChar_apply
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-03T20:07:17.070146+00:00
-- url     : https://prove2.me/theorems/3fb8281a-83cc-5612-9166-4129e6c40d2e
-- title:
--   Types Inhab: two Char apply
-- statement:
--   The Types Inhab construction uses the two Char apply property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/ExistsTypesIdempotentCoefficients.lean#L109-L110
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/ExistsTypesIdempotentCoefficients.lean#L109-L110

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

theorem GlobalTheory.MemN.TypesInhab.twoChar_apply {Z A : Type} [Ring Z] [Algebra ℂ Z] [Ring A] [Algebra ℂ A] (ω₁ ω₀ : Z →ₐ[ℂ] ℂ) (e : A)
    (he : e * e = e) (z : Z) : twoChar ω₁ ω₀ e he z = ω₁ z • e + ω₀ z • (1 - e) := by sorry
