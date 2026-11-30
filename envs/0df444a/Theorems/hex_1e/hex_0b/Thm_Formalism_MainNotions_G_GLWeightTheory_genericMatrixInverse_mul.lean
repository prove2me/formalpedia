-- Prove2me | Theorems.hex_1e.hex_0b.Thm_Formalism_MainNotions_G_GLWeightTheory_genericMatrixInverse_mul
-- name    : Formalism.MainNotions.G.GLWeightTheory.genericMatrixInverse_mul
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-28T19:40:32.227343+00:00
-- url     : https://prove2.me/theorems/1e0bf02c-1c83-4ba7-8fa9-31a16e48f0b8
-- title:
--   GLWeight Theory: generic Matrix Inverse mul
-- statement:
--   The GLWeight Theory construction uses the generic Matrix Inverse mul property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/RootWeights/GeneratedModuleWeightLemmaOfInterfaces.lean#L17-L24
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/RootWeights/GeneratedModuleWeightLemmaOfInterfaces.lean#L17-L24

import Definitions.hex_e2.hex_24.Def_Formalism_SharpRestriction_GrowthBounds_RootWeights_SubstitutionPreservesOfGenerators
import Definitions.hex_d6.hex_6b.Def_Formalism_SharpRestriction_GrowthBounds_RootWeights_GeneratedModuleWeightLemmaOfInterfaces
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MvPolynomial Finset
open Formalism Formalism.MainNotions Formalism.MainNotions.G Formalism.MainNotions.G.GLWeightTheory
open Formalism.MainNotions.G Formalism.MainNotions.CovariantDegrees

theorem Formalism.MainNotions.G.GLWeightTheory.genericMatrixInverse_mul (R : Type*) [CommRing R] (n : ℕ) : genericMatrixInverse R n * genericMatrixRootWeights R n = 1 := by sorry
