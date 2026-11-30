-- Prove2me | Theorems.hex_08.hex_b0.Thm_Formalism_MainNotions_G_GLWeightTheory_casimirPowerW_succ
-- name    : Formalism.MainNotions.G.GLWeightTheory.casimirPowerW_succ
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-28T11:39:28.469134+00:00
-- url     : https://prove2.me/theorems/08b0f28d-5c0e-56a4-be4f-208ed445bfe1
-- title:
--   GLWeight Theory: casimir Power W succ
-- statement:
--   The GLWeight Theory construction uses the casimir Power W succ property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/RootWeights/CommutatorTripleProductLeibniz.lean#L25-L30
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/RootWeights/CommutatorTripleProductLeibniz.lean#L25-L30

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

theorem Formalism.MainNotions.G.GLWeightTheory.casimirPowerW_succ (E : GLOps n K V) (c : Fin n) (s : Finset (Fin n)) (q : ℕ) :
    casimirPower E c s (q + 1) = ∑ i ∈ s, E c i * casimirPower E c s q * E i c := by sorry
