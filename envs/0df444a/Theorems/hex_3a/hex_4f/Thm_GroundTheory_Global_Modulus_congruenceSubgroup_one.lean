-- Prove2me | Theorems.hex_3a.hex_4f.Thm_GroundTheory_Global_Modulus_congruenceSubgroup_one
-- name    : GroundTheory.Global.Modulus.congruenceSubgroup_one
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T07:48:40.034931+00:00
-- url     : https://prove2.me/theorems/3a4f438a-424c-5291-bf20-a3f6c092a6ff
-- title:
--   Modulus: congruence Subgroup one
-- statement:
--   The Modulus construction uses the congruence Subgroup one property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/GlobalFields/ClassFieldConsequences/TrivialModulus.lean#L131-L132
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/GlobalFields/ClassFieldConsequences/TrivialModulus.lean#L131-L132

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
variable {K : Type u} [Field K] [NumberField K]
open GroundTheory.Global.Modulus

theorem GroundTheory.Global.Modulus.congruenceSubgroup_one : (one : Modulus K).congruenceSubgroup = standardOpenSubgroup K := by sorry
