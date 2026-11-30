-- Prove2me | solution 1 for Formalism.MainNotions.LeviCoordinates.regular_rep_algebraic_measurable_continuous
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-29T16:33:51.012304+00:00
-- url     : https://prove2.me/submissions/f6b5960a-8e73-4a51-babc-e7c90f7d3c5d

import Definitions.hex_8c.hex_36.Def_Formalism_SharpRestriction_CuspSpanNormBounds_UnimodularSchurMeasures_ProjectionCountCuspOfTrivialIdempotent
import Definitions.hex_66.hex_56.Def_Formalism_SharpRestriction_CuspSpanNormBounds_UnimodularSchurMeasures_ArchimedeanRestrictionStronglyContinuous
import Definitions.hex_84.hex_4c.Def_Formalism_SharpRestriction_CuspSpanNormBounds_UnimodularSchurMeasures_RegularRepAlgebraicMeasurableContinuous
import Theorems.hex_ce.hex_7e.Thm_Formalism_MainNotions_LeviCoordinates_RegData_of_HypB
import Theorems.hex_6b.hex_e5.Thm_Formalism_MainNotions_LeviCoordinates_UnimodA_of_UnimodF
import Theorems.hex_3a.hex_e9.Thm_Formalism_MainNotions_LeviCoordinates_archimedean_restriction_strongly_continuous
import Theorems.hex_80.hex_e7.Thm_Formalism_MainNotions_LeviCoordinates_regular_rep_coeff_measurable
import Theorems.hex_f4.hex_5e.Thm_Formalism_MainNotions_LeviCoordinates_rightRegular_isometric_multiplicative


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.LeviCoordinates
open MeasureTheory NumberField Set Topology
open scoped InnerProductSpace ENNReal
open Formalism.MainNotions.S Formalism.MainNotions.PlaceDegreeData Formalism.MainNotions.BridgeLemma
namespace Formalism.MainNotions.LeviCoordinates
theorem _root_.solution (X : CData) {n₀ : ℕ} {A : ℝ} (hX : X.HypB n₀ A) (hu : UnimodF X) :
    RepAlg X ∧ (∀ x y : X.L2, StronglyMeasurable fun g => ⟪x, X.R g y⟫_ℂ) ∧ RepInf X :=
  have hd := RegData_of_HypB X hX
  have ha := UnimodA_of_UnimodF X hu
  ⟨rightRegular_isometric_multiplicative X hd ha, regular_rep_coeff_measurable X hd ha, archimedean_restriction_strongly_continuous X hd ha⟩
end Formalism.MainNotions.LeviCoordinates
