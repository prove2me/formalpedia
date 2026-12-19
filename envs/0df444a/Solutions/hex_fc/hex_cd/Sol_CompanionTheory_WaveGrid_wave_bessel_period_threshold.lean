-- Prove2me | solution 1 for CompanionTheory.WaveGrid.wave_bessel_period_threshold
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-12-19T00:15:30.794924+00:00
-- url     : https://prove2.me/submissions/13de0900-be40-4162-b37d-b69054105314

import Definitions.hex_d6.hex_07.Def_CompanionTheory_AutomorphicTheory_BesselWaveGrids_WeightedUniformRotatedOfExpansion
import Definitions.hex_fd.hex_fe.Def_CompanionTheory_AutomorphicTheory_BesselWaveGrids_EndpointDifferentTypesThreshold
import Definitions.hex_04.hex_af.Def_CompanionTheory_HarishChandraModules_LowKTypeMultiplicity_DiscreteSeriesCharacters_DiscreteSeriesInfinitesimalCharacter
import Definitions.hex_c6.hex_c1.Def_CompanionTheory_AutomorphicTheory_ZuckermanCommutation_ZuckermanFunctors_ZuckDualTThrS
import Definitions.hex_a4.hex_df.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_DiscreteSeriesExistence_DiscreteSeriesUniqueLargeGap
import Definitions.hex_a0.hex_29.Def_CompanionTheory_AutomorphicTheory_BesselWaveGrids_WeightedBoundRotatedUniformOfCubicThreshold
import Theorems.hex_68.hex_71.Thm_CompanionTheory_WaveGrid_uniqueness_global
import Theorems.hex_3d.hex_5a.Thm_CompanionTheory_D_DSIC_discrete_series_infinitesimal_character
import Theorems.hex_06.hex_3b.Thm_CompanionTheory_D_gk_admitted_k_finite_smooth
import Theorems.hex_4f.hex_a9.Thm_CompanionTheory_WaveGrid_Coef_smooth_coefficient_bessel
import Theorems.hex_f1.hex_3c.Thm_CompanionTheory_WaveGrid_WEnd_wBp_of
import Theorems.hex_a9.hex_e0.Thm_CompanionTheory_WaveGrid_asymptotic_different_types
import Theorems.hex_63.hex_58.Thm_CompanionTheory_WaveGrid_asymptotic_equal_types
import Theorems.hex_7c.hex_98.Thm_CompanionTheory_WaveGrid_endDiffW_of
import Theorems.hex_91.hex_6d.Thm_CompanionTheory_WaveGrid_endEqW_of
import Theorems.hex_40.hex_e2.Thm_CompanionTheory_WaveGrid_limSteps_of
import Theorems.hex_bb.hex_d0.Thm_GlobalTheory_CompanionTheory_WignerShift_wigExists


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CompanionTheory CompanionTheory.WaveGrid
open Formalism.FourierDecayAlt Formalism.BasicNotions CompanionTheory.LimBd.Main
namespace CompanionTheory.WaveGrid
theorem _root_.solution {t : ∀ n : ℕ, (Fin n → Bool) → ℝ} {Ct : ℝ} (hCt : 0 ≤ Ct) (ht : ∀ n ε, 1 ≤ n → t n ε ≤ Ct * (n : ℝ) ^ 3)
    (hZ : ZuckT t) (hZd : ZuckDualT t) (H : WEnd.In91) (Cb : ℝ) : WEnd.WBp Cb :=
  have hS := limSteps_of CompanionTheory.D.DSIC.discrete_series_infinitesimal_character
  have hK := CompanionTheory.D.gk.admitted.k_finite_smooth
  WEnd.wBp_of hCt ht hZ hZd hS (endDiffW_of asymptotic_different_types hS Coef.smooth_coefficient_bessel hK hZ hZd)
    (endEqW_of asymptotic_equal_types GlobalTheory.CompanionTheory.WignerShift.wigExists hS Coef.smooth_coefficient_bessel hK hZ hZd) hK H uniqueness_global Cb
end CompanionTheory.WaveGrid
