-- Prove2me | solution 1 for DualFramesAlt.EigenUniformiser.constantCoeff_rho_X
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-27T11:23:55.634908+00:00
-- url     : https://prove2.me/submissions/f29abb2e-909e-4fff-977a-95b7264ace82

import Mathlib
import Definitions.hex_27.hex_ea.Def_Formalism_SharpRestriction_LevelLetterCocycles_DvrLatticeRank_DvdOfCoeffSubstXPowNeZero
import Definitions.hex_cf.hex_f2.Def_Formalism_SharpRestriction_LevelLetterCocycles_DvrLatticeRank_EigenUniformiser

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
namespace DualFramesAlt.EigenUniformiser
theorem _root_.solution (δ : Δ) : constantCoeff (D.ρ δ X) = 0 := by
  rw [D.hv, map_mul, constantCoeff_X, zero_mul]
end DualFramesAlt.EigenUniformiser
