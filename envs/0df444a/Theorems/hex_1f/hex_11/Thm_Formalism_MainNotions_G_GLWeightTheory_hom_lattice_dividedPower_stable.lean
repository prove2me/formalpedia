-- Prove2me | Theorems.hex_1f.hex_11.Thm_Formalism_MainNotions_G_GLWeightTheory_hom_lattice_dividedPower_stable
-- name    : Formalism.MainNotions.G.GLWeightTheory.hom_lattice_dividedPower_stable
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-28T12:47:53.231791+00:00
-- url     : https://prove2.me/theorems/1f112622-db4a-5b34-a933-75ff3ec6047b
-- title:
--   GLWeight Theory: hom lattice divided Power stable
-- statement:
--   The GLWeight Theory construction uses the hom lattice divided Power stable property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/RootWeights/HomLatticeDividedPowerStable.lean#L82-L117
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/RootWeights/HomLatticeDividedPowerStable.lean#L82-L117

import Definitions.hex_a0.hex_d8.Def_Formalism_SharpRestriction_GrowthBounds_RootWeights_WeightProjectionPreservesLattice
import Definitions.hex_6f.hex_44.Def_Formalism_SharpRestriction_GrowthBounds_RootWeights_HomLatticeDividedPowerStable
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

theorem Formalism.MainNotions.G.GLWeightTheory.hom_lattice_dividedPower_stable : HomLatticeDividedPowerStable := by sorry
