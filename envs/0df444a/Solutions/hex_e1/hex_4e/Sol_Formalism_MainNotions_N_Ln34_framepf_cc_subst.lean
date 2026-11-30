-- Prove2me | solution 1 for Formalism.MainNotions.N.Ln34.framepf_cc_subst
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-28T21:31:23.447146+00:00
-- url     : https://prove2.me/submissions/29a35f3a-cf25-48b8-b765-f089f92f0157

import Definitions.hex_8e.hex_16.Def_Formalism_SharpRestriction_LevelLetterCocycles_DvrLatticeRank_FrameAbs
import Definitions.hex_27.hex_ea.Def_Formalism_SharpRestriction_LevelLetterCocycles_DvrLatticeRank_DvdOfCoeffSubstXPowNeZero
import Definitions.hex_fe.hex_6e.Def_Formalism_SharpRestriction_LevelLetterCocycles_DvrLatticeRank_FramePfMat

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.N Formalism.MainNotions.N.Ln34
open PowerSeries DualFramesAlt.FrameAbs
variable {O : Type} [CommRing O] [IsDomain O] {d : ℕ}
namespace Formalism.MainNotions.N.Ln34
theorem _root_.solution (Fs g : PowerSeries O) :
    constantCoeff (subst ((X : PowerSeries O) * Fs) g) = constantCoeff g := by
  have h0 : PowerSeries.constantCoeff ((X : PowerSeries O) * Fs) = 0 := by simp
  have ha : PowerSeries.HasSubst ((X : PowerSeries O) * Fs) :=
    PowerSeries.HasSubst.of_constantCoeff_zero h0
  refine (PowerSeries.constantCoeff_subst (R := O) ha g).trans ?_
  rw [finsum_eq_single _ 0]
  · simp
  · intro n hn
    rw [map_pow]
    change coeff n g • (PowerSeries.constantCoeff ((X : PowerSeries O) * Fs)) ^ n = 0
    rw [h0, zero_pow hn, smul_zero]
end Formalism.MainNotions.N.Ln34
