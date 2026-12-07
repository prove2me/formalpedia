-- Prove2me | Theorems.hex_07.hex_c1.Thm_GroundTheory_Global_isUnramifiedIn_iff_ramificationIdx
-- name    : GroundTheory.Global.isUnramifiedIn_iff_ramificationIdx
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T07:48:18.432123+00:00
-- url     : https://prove2.me/theorems/07c19241-f1ed-566e-b8bb-bee8d09be363
-- title:
--   Global: is Unramified In iff ramification Idx
-- statement:
--   The Global construction uses the is Unramified In iff ramification Idx property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/GlobalFields/ClassFieldConsequences/TrivialModulus.lean#L25-L34
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/GlobalFields/ClassFieldConsequences/TrivialModulus.lean#L25-L34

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

theorem GroundTheory.Global.isUnramifiedIn_iff_ramificationIdx (v : HeightOneSpectrum (𝓞 K)) :
    Algebra.IsUnramifiedIn (𝓞 L) v.asIdeal ↔
      ∀ w : HeightOneSpectrum (𝓞 L), w.asIdeal.LiesOver v.asIdeal →
        w.asIdeal.ramificationIdx (𝓞 K) = 1 := by sorry
