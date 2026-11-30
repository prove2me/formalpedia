-- Prove2me | solution 1 for DualFramesAlt.EigenUniformiser.rho_subst_uniformiser
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-27T11:46:27.472924+00:00
-- url     : https://prove2.me/submissions/272425a0-cc04-4324-a446-7f77f8463243

import Mathlib
import Definitions.hex_27.hex_ea.Def_Formalism_SharpRestriction_LevelLetterCocycles_DvrLatticeRank_DvdOfCoeffSubstXPowNeZero
import Definitions.hex_cf.hex_f2.Def_Formalism_SharpRestriction_LevelLetterCocycles_DvrLatticeRank_EigenUniformiser
import Theorems.hex_22.hex_1f.Thm_DualFramesAlt_EigenUniformiser_rho_subst
import Theorems.hex_2d.hex_42.Thm_DualFramesAlt_EigenUniformiser_constantCoeff_eigen_uniformiser
import Theorems.hex_21.hex_e3.Thm_DualFramesAlt_EigenUniformiser_rho_eigen_uniformiser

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
theorem _root_.solution (δ : Δ) (g : PowerSeries O) :
    D.ρ δ (PowerSeries.subst (pi1 D hs) g) =
      PowerSeries.subst (pi1 D hs) (rescale (D.ω δ : O) g) := by
  have hp := HasSubst.of_constantCoeff_zero' (constantCoeff_eigen_uniformiser D hs)
  rw [rho_subst D δ (constantCoeff_eigen_uniformiser D hs), rho_eigen_uniformiser, rescale_eq_subst,
    subst_comp_subst_apply (HasSubst.smul_X' _) hp, subst_smul hp, subst_X hp]
end DualFramesAlt.EigenUniformiser
