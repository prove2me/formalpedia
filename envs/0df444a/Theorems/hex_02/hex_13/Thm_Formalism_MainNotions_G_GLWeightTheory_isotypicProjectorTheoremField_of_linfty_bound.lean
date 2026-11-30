-- Prove2me | Theorems.hex_02.hex_13.Thm_Formalism_MainNotions_G_GLWeightTheory_isotypicProjectorTheoremField_of_linfty_bound
-- name    : Formalism.MainNotions.G.GLWeightTheory.isotypicProjectorTheoremField_of_linfty_bound
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-28T19:38:26.453903+00:00
-- url     : https://prove2.me/theorems/0213874c-0342-5076-9a4a-042710c5dbbf
-- title:
--   GLWeight Theory: isotypic Projector Theorem Field of linfty bound
-- statement:
--   The GLWeight Theory construction uses the isotypic Projector Theorem Field of linfty bound property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/RootWeights/LatticeTheoremSingleRepLinf.lean#L61-L68
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/RootWeights/LatticeTheoremSingleRepLinf.lean#L61-L68

import Definitions.hex_46.hex_99.Def_Formalism_SharpRestriction_GrowthBounds_RootWeights_WeightMemWeightsOfNeZero
import Definitions.hex_01.hex_fe.Def_Formalism_SharpRestriction_GrowthBounds_RootWeights_LatticeTheoremSingleRepLinf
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

theorem Formalism.MainNotions.G.GLWeightTheory.isotypicProjectorTheoremField_of_linfty_bound (D : Formalism.BasicNotions.D7) (h2 : adm2 D) (h : InvariantDenominatorLinftyBound) : IsotypicProjectorTheoremField D := by sorry
