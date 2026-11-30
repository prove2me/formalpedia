-- Prove2me | solution 1 for P2M_GroundTheory_Heights__Heights_ChartFracSeparable_applies_line_5cb5c7d40dbc
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-29T17:40:19.72333+00:00
-- url     : https://prove2.me/submissions/0a358e30-cfac-450a-a909-35d7c430a144

import Mathlib
import Definitions.hex_e4.hex_df.Def_GroundTheory_HeightsAndTheta_Heights_ChowForms_Assembly
import Definitions.hex_00.hex_d5.Def_GroundTheory_HeightsAndTheta_Heights_ChowForms_PIncIdealBelow
import Definitions.hex_1a.hex_e3.Def_GroundTheory_HeightsAndTheta_Heights_ChowForms_PChartLocDomain
import Definitions.hex_ad.hex_2e.Def_GroundTheory_HeightsAndTheta_Heights_ChowForms_PChartKernel
import Definitions.hex_80.hex_a7.Def_GroundTheory_HeightsAndTheta_Heights_ChowForms_PChartIncDomain
import Definitions.hex_de.hex_64.Def_GroundTheory_HeightsAndTheta_Heights_ArithmeticBezout_StatementsChartNormSep
import Definitions.hex_a2.hex_0a.Def_GroundTheory_HeightsAndTheta_Heights_ArithmeticBezout_InhabitedChartFracSeparable
import Theorems.hex_79.hex_42.Thm_P2M_GroundTheory_Heights__Heights_LineChowForm_isChowForm_line_d0d771512121
import Theorems.hex_3f.hex_90.Thm_P2M_GroundTheory_Heights__Heights_LineChowForm_isProjPrime_line_6c88d2fbf567
import Theorems.hex_2d.hex_61.Thm_P2M_GroundTheory_Heights__Heights_SectionLine_linearFormX1_ne_zero_7f7180d46aac


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
open GroundTheory GroundTheory.Heights₂ GroundTheory.Heights₂.Heights
open MvPolynomial LineChowForm SectionLine
noncomputable section
set_option synthInstance.maxHeartbeats 400000
open ChartFracSeparableInhabited
namespace GroundTheory.Heights₂.Heights
namespace ChartFracSeparable
theorem _root_.solution (h : ChartFracSeparable.Statement) (F : Type) [Field F] [PerfectField F]
    (p : Ideal (MvPolynomial (Fin 1 × Fin 2) F)) [p.IsPrime] :
    letI := FractionRing.liftAlgebra (Localization.AtPrime p)
      (FractionRing (ChartLoc (⊥ : Ideal (MvPolynomial (Fin 2) F)) (coeffX1 F) 1 p))
    Algebra.IsSeparable (FractionRing (Localization.AtPrime p))
      (FractionRing (ChartLoc (⊥ : Ideal (MvPolynomial (Fin 2) F)) (coeffX1 F) 1 p)) := by
  let _ := FractionRing.liftAlgebra (Localization.AtPrime p)
    (FractionRing (ChartLoc (⊥ : Ideal (MvPolynomial (Fin 2) F)) (coeffX1 F) 1 p))
  have hs : Algebra.IsSeparable (FractionRing (Localization.AtPrime p))
      (FractionRing (ChartLoc (⊥ : Ideal (MvPolynomial (Fin 2) F)) (coeffX1 F) 1 p)) :=
    @h F _ _ 2 1 ⊥ D2 (coeffX1 F) p _ _ _ _ _ OreLocalization.instAlgebra Localization.isLocalization _
      Localization.isLocalization _ _ (FractionRing.isScalarTower_liftAlgebra _ _) _ isProjPrime_line
      isChowForm_line (linearFormX1_ne_zero F)
  exact hs
end ChartFracSeparable
end GroundTheory.Heights₂.Heights
