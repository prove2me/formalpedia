-- Prove2me | Theorems.hex_09.hex_98.Thm_GlobalTheory_FrobRestrict_toOm_apply
-- name    : GlobalTheory.FrobRestrict.toOm_apply
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-28T13:37:56.154146+00:00
-- url     : https://prove2.me/theorems/0998686f-b626-5eb4-b722-e3f0d21947da
-- title:
--   Frob Restrict: to Om apply
-- statement:
--   The Frob Restrict construction uses the to Om apply property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/IsFrobAtRestrictFiniteAbelianSubextension.lean#L17-L18
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/IsFrobAtRestrictFiniteAbelianSubextension.lean#L17-L18

import Definitions.hex_6f.hex_69.Def_Development_AbelianVarietyTheory_Definitions_Divisors_TorsTransport
import Definitions.hex_5d.hex_19.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__ExistsEqOfNatCastMulMem_7c3df9e4aa44986b
import Definitions.hex_85.hex_75.Def_ReciprocityTheory_ClassFieldTheory_GlobalClassField_IsFrobAtMulOfMemInertiaGroup
import Definitions.hex_38.hex_d9.Def_ReciprocityTheory_GaloisValuations_Global
import Definitions.hex_51.hex_5e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsFrobAtRestrictFiniteAbelianSubextension
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain GlobalTheory.CMVal GlobalTheory.LatVal Neutral.B1
open scoped nonZeroDivisors
noncomputable section
open GlobalTheory GlobalTheory.FrobRestrict
variable {K : Type} [Field K] [NumberField K] {Ω : Type} [Field Ω] [Algebra K Ω]

theorem GlobalTheory.FrobRestrict.toOm_apply (e : Ω ≃ₐ[K] AlgebraicClosure K) (L : IntermediateField K (AlgebraicClosure K)) (y : 𝓞 L) :
    toOm e L y = e.symm ((y : L) : AlgebraicClosure K) := by sorry
