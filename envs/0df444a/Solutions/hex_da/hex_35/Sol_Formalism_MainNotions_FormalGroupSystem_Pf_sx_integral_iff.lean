-- Prove2me | solution 1 for Formalism.MainNotions.FormalGroupSystem.Pf.sx_integral_iff
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-28T12:36:56.293234+00:00
-- url     : https://prove2.me/submissions/0cf65cdc-d773-4eed-a89f-06e9572e205e

import Definitions.hex_1b.hex_09.Def_Formalism_SharpRestriction_GrowthBounds_FormalGroupSystem
import Definitions.hex_95.hex_cd.Def_Formalism_ThetaLogCoordinates_UniformThetaSubstitution_FrobeniusLiftNorms_WModel
import Definitions.hex_b3.hex_c7.Def_Formalism_ThetaLogCoordinates_UniformThetaSubstitution_FrobeniusLiftNorms_LocalComponentGL
import Definitions.hex_da.hex_79.Def_Formalism_SharpRestriction_GrowthBounds_MultisetValuation_PositivityConditionHolds
import Theorems.hex_b8.hex_78.Thm_Formalism_MainNotions_FormalGroupSystem_Pf_sx_norm_le_one_iff
import Theorems.hex_86.hex_ed.Thm_Formalism_InvariantFactorPaths_G7_WModel_abv_le_one_iff
import Theorems.hex_7c.hex_2d.Thm_Formalism_InvariantFactorPaths_G7_WModel_abv_le_pow_iff
import Theorems.hex_11.hex_4a.Thm_Formalism_InvariantFactorPaths_G7_WModel_norm_def


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.FormalGroupSystem Formalism.MainNotions.FormalGroupSystem.Pf
open Formalism.MainNotions.G Formalism.BasicNotions Finset
open Formalism.DworkPowerSeriesWeights (Integral mvExp)
open Formalism.InvariantFactorPaths.G7 (WModel.nf WModel.norm_def WModel.abv_le_one_iff WModel.abv_le_pow_iff)
attribute [local instance] Formalism.InvariantFactorPaths.G7.WModel.nf
variable (p : ℕ) [hp : Fact p.Prime]
attribute [local instance] sx_charZero
namespace Formalism.MainNotions.FormalGroupSystem.Pf
theorem _root_.solution {ι : Type} (f : MvPowerSeries ι (K0 p)) : Integral f ↔ IntS p f := by
  constructor
  · intro h
    choose g hg using fun n => (sx_norm_le_one_iff p (MvPowerSeries.coeff n f)).mp (h n)
    refine ⟨fun n => g n, ?_⟩
    ext n
    exact (hg n).symm
  · rintro ⟨g, rfl⟩ n
    exact (sx_norm_le_one_iff p _).mpr ⟨_, rfl⟩
end Formalism.MainNotions.FormalGroupSystem.Pf
