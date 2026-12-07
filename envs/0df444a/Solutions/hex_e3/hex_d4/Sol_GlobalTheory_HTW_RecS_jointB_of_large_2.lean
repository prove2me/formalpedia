-- Prove2me | solution 2 for GlobalTheory.HTW.RecS.jointB_of_large
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T20:15:08.345163+00:00
-- url     : https://prove2.me/submissions/b9979139-24c7-4b1c-a12a-f8dfaeb1fc7f

import Mathlib
import Definitions.hex_69.hex_5c.Def_Development_AbelianVarietyTheory_Definitions_GaloisGeometry_ThickLetterWordLatticeSurjectionHypotheses
import Definitions.hex_46.hex_2c.Def_Development_AbelianVarietyTheory_Definitions_GaloisGeometry_HodgeTateJumpsAtModulesForSign
import Definitions.hex_4d.hex_6a.Def_Formalism_LocalRingCardinality_RankBoundMonotoneInDimension
import Definitions.hex_50.hex_24.Def_Formalism_FrobeniusOrbits_HostCorollaries
import Definitions.hex_b8.hex_f5.Def_Formalism_SharpRestriction_ParConsts
import Definitions.hex_ed.hex_0e.Def_Formalism_SharpRestriction_LevelLetterCocycles_JointConditionsZpowers_LiftingConditionOfWindows
import Definitions.hex_57.hex_08.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_ElevenLeInertOddPrimeImagQuadraticLargeScale
import Definitions.hex_6b.hex_6d.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_PageLargeScaleBoundsOfLargeScale
import Definitions.hex_49.hex_7b.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_PlaceCompletionLeMaxUnramifiedAway2qdStatement
import Definitions.hex_b1.hex_95.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_TwistedDualSizeWordLongOrbitSmallPrimeStatement
import Definitions.hex_6b.hex_14.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_CyclicWordMarkedClustersLetterwiseStatement
import Definitions.hex_13.hex_33.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_WordConditionsCommonNaturalRepresentationStatement
import Definitions.hex_39.hex_4c.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_ThickLetterWordHypothesesOfCommonConditionsStatement
import Definitions.hex_3a.hex_c4.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_InertLongOrbitWordConditionsOfLargeScale
import Theorems.hex_d1.hex_b2.Thm_Formalism_MainNotions_SizesAt_eleven_le
import Theorems.hex_53.hex_2e.Thm_GlobalTheory_HTW_Rec_InertUnr_ne_two
import Theorems.hex_a0.hex_97.Thm_GlobalTheory_HTW_Rec_IsRowB_lt_orderOf
import Theorems.hex_ec.hex_df.Thm_GlobalTheory_HTW_roomy_of_large
import Theorems.hex_91.hex_0b.Thm_GlobalTheory_InertPrimeEleven_eleven_le
import Theorems.hex_f2.hex_4d.Thm_GlobalTheory_T_cyclicWordMarkedClusters_letterwise
import Theorems.hex_03.hex_64.Thm_GlobalTheory_T_placeCompletion_le_maxUnramified_away_2qd
import Theorems.hex_cc.hex_9a.Thm_GlobalTheory_T_thickLetterWord_hypotheses_of_common_conditions
import Theorems.hex_95.hex_84.Thm_GlobalTheory_T_twistedDualSizeWord_long_orbit_small_prime
import Theorems.hex_c7.hex_dd.Thm_GlobalTheory_T_wordConditions_common_natural_representation
import Theorems.hex_20.hex_3e.Thm_UpperTheory_Small_ne_two


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain GlobalTheory.HTW GlobalTheory.HTW.Rec Formalism.WeaklyAdmissibleFiltrations Formalism.MainNotions Formalism.MainNotions.N Formalism.BasicNotions Formalism.BasicNotions.Loc Formalism.FrobeniusOrbits
open GlobalTheory GlobalTheory.HTW GlobalTheory.HTW.RecS
namespace GlobalTheory.HTW.RecS
theorem _root_.solution : ∀ eps ez C₂ A : ℝ, 0 < eps → 0 < ez → ∃ x0 : ℝ, ∀ (D : D7) (L : SizeData₂ D) (Pm : ParameterChoice' D L)
    (HW : HWOf D.loc), L.sc.eps = eps → L.sc.ez = ez → Pm.CLw ≤ A → x0 ≤ L.sc.x → LocalSituation.adm7 D →
    (∀ i, TruncatedSeriesCountingIdentities.FontaineAtPlacesOverL (D := D) i) → LJ.ConclusionJa D → RecS.JointB L HW C₂ := by
  intro eps ez C₂ A heps hez
  obtain ⟨x1, h1⟩ := GlobalTheory.HTW.roomy_of_large eps (max 100 (2 * C₂)) A heps (le_max_left _ _)
  obtain ⟨x2, h2⟩ := GlobalTheory.InertPrimeEleven.eleven_le ez hez
  refine ⟨max x1 x2, ?_⟩
  intro D L Pm HW hE hZ hA hx hadm hfont hJ i hin hrow r ρ π hPt w hw
  have hR : Roomy L (max 100 (2 * C₂)) := h1 D L Pm hE hA (le_trans (le_max_left _ _) hx)
  have h11 : 11 ≤ D.nd.l i :=
    h2 D L (D.nd.l i) hZ (le_trans (le_max_right _ _) hx) Fact.out hin
  refine ⟨GlobalTheory.T.placeCompletion_le_maxUnramified_away_2qd D.nbr i w hw hin.1 hin.2.1 hin.2.2.1, ?_⟩
  intro Cx hG
  obtain ⟨ε, g, hg, hB⟩ := GlobalTheory.T.wordConditions_common_natural_representation L _ HW i r ρ π w hw Cx hG hR hadm hfont hJ hPt hin.1 hin.2.1 hin.2.2.1
  have hWB : WordsB L (D.nd.l i) C₂ (recWord L (liftIdx D i) ε g) := by
    refine GlobalTheory.T.twistedDualSizeWord_long_orbit_small_prime L Pm _ C₂ _ ε g _ (D.nd.l i) hR hg (le_max_right _ _) h11 hrow.1 ?_
    rw [Prod.snd_inv, orderOf_inv]
    exact hrow.lt_orderOf
  refine ⟨_, hB, GlobalTheory.T.thickLetterWord_hypotheses_of_common_conditions L HW i r ρ π w hw Cx hG _ hin.ne_two hB, h11, hWB.j_lt, hWB.par, ?_⟩
  intro t ht
  exact GlobalTheory.T.cyclicWordMarkedClusters_letterwise _ _ hWB.clusters t ht
end GlobalTheory.HTW.RecS
