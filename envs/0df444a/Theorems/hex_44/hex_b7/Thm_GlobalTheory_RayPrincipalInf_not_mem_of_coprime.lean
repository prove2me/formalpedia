-- Prove2me | Theorems.hex_44.hex_b7.Thm_GlobalTheory_RayPrincipalInf_not_mem_of_coprime
-- name    : GlobalTheory.RayPrincipalInf.not_mem_of_coprime
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-29T07:59:18.070539+00:00
-- url     : https://prove2.me/theorems/44b7d1f8-8fce-5f65-b384-77768c56c7a0
-- title:
--   Ray Principal Inf: not mem of coprime
-- statement:
--   The Ray Principal Inf construction uses the not mem of coprime property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/MemRayPrincipalIdealsInfOfUnitsPmOne.lean#L14-L20
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/MemRayPrincipalIdealsInfOfUnitsPmOne.lean#L14-L20

import Mathlib
import Definitions.hex_4f.hex_4a.Def_Development_AbelianVarietyTheory_BlockTheory_GlobalSignature_RayPrincipalIdeals
import Definitions.hex_83.hex_74.Def_Development_AbelianVarietyTheory_Definitions_HeightFunctions_FiniteDimensionalOfSz
import Definitions.hex_c8.hex_d2.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_MemRayPrincipalIdealsInfOfUnitsPmOne
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain
open scoped nonZeroDivisors
open GlobalTheory GlobalTheory.RayPrincipalInf
open GlobalTheory.IndefiniteRowSideFullHecke.RayPrincipalIdeals
variable {K : Type} [Field K] [NumberField K]

theorem GlobalTheory.RayPrincipalInf.not_mem_of_coprime {𝔞 𝔭 : Ideal (𝓞 K)} {b : 𝓞 K} (h : IsCoprime (Ideal.span {b}) 𝔞) (hle : 𝔞 ≤ 𝔭)
    (hp : 𝔭 ≠ ⊤) : b ∉ 𝔭 := by sorry
