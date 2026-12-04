-- Prove2me | Theorems.hex_41.hex_c5.Thm_GlobalTheory_Mem_FieldsEx_mem_pow_of_span
-- name    : GlobalTheory.Mem.FieldsEx.mem_pow_of_span
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-12-04T07:57:35.285586+00:00
-- url     : https://prove2.me/theorems/41c515d9-c7e0-51a9-b6fd-d7433f50ee92
-- title:
--   Fields Ex: mem pow of span
-- statement:
--   The Fields Ex construction uses the mem pow of span property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/TypeNormOfKummer.lean#L56-L59
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/TypeNormOfKummer.lean#L56-L59

import Mathlib
import Definitions.hex_cd.hex_ca.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_FixedCoefficientFieldInComplex
import Definitions.hex_e4.hex_44.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ConjugateEmbApply
import Definitions.hex_ad.hex_9e.Def_Development_AbelianVarietyTheory_Proofs_HeightProofs_HeckeIdealEqOfRay
import Definitions.hex_65.hex_26.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_TypeNormOfKummer
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain GlobalTheory.Mem GlobalTheory.Mem.Fld
open scoped nonZeroDivisors
open GlobalTheory GlobalTheory.Mem GlobalTheory.Mem.FieldsEx
variable {E : Type} [Field E] [NumberField E] {h : ℕ}

theorem GlobalTheory.Mem.FieldsEx.mem_pow_of_span {𝔞 : Ideal (𝓞 E)} {γ : 𝓞 E} (h0 : γ ≠ 0) (hγ : 𝔞 ^ h = Ideal.span {γ}) :
    (γ : E) ∈ powIdealElts E h := by sorry
