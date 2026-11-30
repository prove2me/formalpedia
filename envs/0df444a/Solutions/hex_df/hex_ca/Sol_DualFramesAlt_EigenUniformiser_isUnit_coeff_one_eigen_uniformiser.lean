-- Prove2me | solution 1 for DualFramesAlt.EigenUniformiser.isUnit_coeff_one_eigen_uniformiser
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-27T11:37:48.307938+00:00
-- url     : https://prove2.me/submissions/ce0c8c4c-4a82-4c2c-9ccc-92c4e9692c2a

import Mathlib
import Definitions.hex_27.hex_ea.Def_Formalism_SharpRestriction_LevelLetterCocycles_DvrLatticeRank_DvdOfCoeffSubstXPowNeZero
import Definitions.hex_cf.hex_f2.Def_Formalism_SharpRestriction_LevelLetterCocycles_DvrLatticeRank_EigenUniformiser
import Theorems.hex_a3.hex_1c.Thm_DualFramesAlt_EigenUniformiser_coeff_one_eigen_uniformiser

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open DualFramesAlt DualFramesAlt.EigenUniformiser
open PowerSeries
variable {O : Type*} [CommRing O] [IsDomain O] {Δ : Type*} [Group Δ] [Fintype Δ] [IsCyclic Δ]
variable (D : Data O Δ)
variable (hs : IsUnit (Fintype.card Δ : O))
namespace DualFramesAlt.EigenUniformiser
theorem _root_.solution : IsUnit (coeff 1 (pi1 D hs)) := by
  rw [coeff_one_eigen_uniformiser]; exact isUnit_one
end DualFramesAlt.EigenUniformiser
