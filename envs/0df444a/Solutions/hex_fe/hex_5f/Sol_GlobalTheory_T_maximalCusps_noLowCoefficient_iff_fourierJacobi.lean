-- Prove2me | solution 1 for GlobalTheory.T.maximalCusps_noLowCoefficient_iff_fourierJacobi
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-12-02T18:33:24.92716+00:00
-- url     : https://prove2.me/submissions/c55f9aeb-417a-43f8-8429-5f6c7fbb867e

import Mathlib
import Definitions.hex_75.hex_08.Def_Development_AbelianVarietyTheory_Proofs_ThetaShiftProofs_MaximalCuspsNoLowCoefficientIffFourierJacobi
import Definitions.hex_25.hex_64.Def_Development_AbelianVarietyTheory_Definitions_ArchimedeanThetaValues_CarchAt
import Definitions.hex_8d.hex_da.Def_Development_AbelianVarietyTheory_Definitions_ThetaValues_Generic
import Definitions.hex_7f.hex_8a.Def_Development_AbelianVarietyTheory_Proofs_ThetaShiftProofs_MaximalCuspsNoLowCoefficientIffFourierJacobiStatement
import Theorems.hex_94.hex_2c.Thm_GlobalTheory_MaxCuspRecord_tieMaxCusp


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.FD Formalism.L2.Pj Formalism.L2.Pj.QAt Formalism.MainNotions Formalism.MainNotions.WeightAlgebra Formalism.BasicNotions GlobalTheory.ArcCM GlobalTheory.Shares
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : ∀ (D : D7) (T : Top D) (h : LawsP T) (j : ℕ), InR D j → ∀ (ka : WeightFamilies.Wt D j) (CR Tt cc : ℝ), TieMaxCuspSt h j CR Tt cc ka := by
  first | exact @GlobalTheory.MaxCuspRecord.tieMaxCusp | exact GlobalTheory.MaxCuspRecord.tieMaxCusp | (intros; apply GlobalTheory.MaxCuspRecord.tieMaxCusp <;> assumption)
end _root_.GlobalTheory.T
