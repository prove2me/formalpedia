-- Prove2me | Theorems.hex_1a.hex_2d.Thm_GroundTheory_Global_ideleSymbol_eq_one_of_isUnramifiedEverywhere
-- name    : GroundTheory.Global.ideleSymbol_eq_one_of_isUnramifiedEverywhere
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-06T07:48:56.020941+00:00
-- url     : https://prove2.me/theorems/1a2d0389-b702-5b59-b342-024fe2096137
-- title:
--   Global: idele Symbol eq one of is Unramified Everywhere
-- statement:
--   The Global construction uses the idele Symbol eq one of is Unramified Everywhere property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/GlobalFields/ClassFieldConsequences/TrivialModulus.lean#L74-L85
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/GlobalFields/ClassFieldConsequences/TrivialModulus.lean#L74-L85

import Mathlib
import Definitions.hex_3b.hex_9e.Def_GroundTheory_GlobalFields_ClassFieldConsequences_RayClassField
import Definitions.hex_de.hex_a0.Def_GroundTheory_ProfiniteCohomology_RestrictedRamification_Unramified
import Definitions.hex_f5.hex_f5.Def_GroundTheory_GlobalFields_ClassFieldConsequences_TrivialModulus
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
set_option synthInstance.maxHeartbeats 400000
-- END pinned source Lake options
set_option autoImplicit false
open GroundTheory GroundTheory.Global
open IsDedekindDomain NumberField IntermediateField IdeleGroup SemiLocal
open GroundTheory.LocalField (restrictAb le_maximalAbelianExtension)
open scoped nonZeroDivisors
noncomputable section
universe u
variable (K : Type*) [Field K] [NumberField K] (L : Type*) [Field L] [Algebra K L]
variable [NumberField L]
variable [IsGalois K L] [IsMulCommutative (L ≃ₐ[K] L)]

theorem GroundTheory.Global.ideleSymbol_eq_one_of_isUnramifiedEverywhere (h : IsUnramifiedEverywhere K L)
    {x : IdeleGroup K} (hx : ∀ v, finiteProj v x ∈ (Submonoid.ofClass (v.adicCompletionIntegers K)).units) :
    ideleSymbol K L x = 1 := by sorry
