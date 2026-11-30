-- Prove2me | Theorems.hex_33.hex_86.Thm_Formalism_MainNotions_G_GLWeightTheory_casimirConjugation_apply
-- name    : Formalism.MainNotions.G.GLWeightTheory.casimirConjugation_apply
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-28T19:37:00.309441+00:00
-- url     : https://prove2.me/theorems/33866748-826f-5f7a-b838-570cd68a2b1a
-- title:
--   GLWeight Theory: casimir Conjugation apply
-- statement:
--   The GLWeight Theory construction uses the casimir Conjugation apply property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/RootWeights/CommutatorTripleProductLeibniz.lean#L13-L16
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/RootWeights/CommutatorTripleProductLeibniz.lean#L13-L16

import Definitions.hex_64.hex_46.Def_Formalism_SharpRestriction_GrowthBounds_RootWeights_DegreeZeroWeightsBounded
import Definitions.hex_5c.hex_24.Def_Formalism_SharpRestriction_GrowthBounds_RootWeights_CommutatorTripleProductLeibniz
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Finset
open Formalism Formalism.MainNotions Formalism.MainNotions.G Formalism.MainNotions.G.GLWeightTheory
open Formalism.MainNotions.G Formalism.MainNotions.CovariantDegrees
variable {n : ℕ} {K V : Type*} [Field K] [AddCommGroup V] [Module K V]

theorem Formalism.MainNotions.G.GLWeightTheory.casimirConjugation_apply (E : GLOps n K V) (c : Fin n) (s : Finset (Fin n)) (X : Module.End K V) :
    casimirConjugation E c s X = ∑ i ∈ s, E c i * X * E i c := by sorry
