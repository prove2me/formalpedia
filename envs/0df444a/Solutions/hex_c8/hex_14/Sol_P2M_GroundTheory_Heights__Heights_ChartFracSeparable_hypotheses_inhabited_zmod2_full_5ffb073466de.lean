-- Prove2me | solution 1 for P2M_GroundTheory_Heights__Heights_ChartFracSeparable_hypotheses_inhabited_zmod2_full_5ffb073466de
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-29T17:40:21.447598+00:00
-- url     : https://prove2.me/submissions/ed968e5d-3e89-4bd4-a3c6-6ee61ba3e876

import Mathlib
import Definitions.hex_e4.hex_df.Def_GroundTheory_HeightsAndTheta_Heights_ChowForms_Assembly
import Definitions.hex_00.hex_d5.Def_GroundTheory_HeightsAndTheta_Heights_ChowForms_PIncIdealBelow
import Definitions.hex_1a.hex_e3.Def_GroundTheory_HeightsAndTheta_Heights_ChowForms_PChartLocDomain
import Definitions.hex_ad.hex_2e.Def_GroundTheory_HeightsAndTheta_Heights_ChowForms_PChartKernel
import Definitions.hex_80.hex_a7.Def_GroundTheory_HeightsAndTheta_Heights_ChowForms_PChartIncDomain
import Definitions.hex_de.hex_64.Def_GroundTheory_HeightsAndTheta_Heights_ArithmeticBezout_StatementsChartNormSep
import Definitions.hex_a2.hex_0a.Def_GroundTheory_HeightsAndTheta_Heights_ArithmeticBezout_InhabitedChartFracSeparable
import Theorems.hex_84.hex_de.Thm_P2M_GroundTheory_Heights__Heights_ChartFracSeparable_hypotheses_inhabited_full_653807377711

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
namespace GroundTheory.Heights₂.Heights
namespace ChartFracSeparable
theorem _root_.solution :
    IsProjPrime (⊥ : Ideal (MvPolynomial (Fin 2) (ZMod 2))) ∧
      IsChowForm (⊥ : Ideal (MvPolynomial (Fin 2) (ZMod 2))) (1 + 1)
        (D2 : MvPolynomial (Fin (1 + 1) × Fin 2) (ZMod 2)) ∧
      linForm (coeffX1 (ZMod 2)) ∉ (⊥ : Ideal (MvPolynomial (Fin 2) (ZMod 2))) ∧
      IsDomain (ChartLoc (⊥ : Ideal (MvPolynomial (Fin 2) (ZMod 2))) (coeffX1 (ZMod 2)) 1 ⊥) ∧
      Function.Injective (algebraMap (Localization.AtPrime (⊥ : Ideal (MvPolynomial (Fin 1 × Fin 2) (ZMod 2))))
        (ChartLoc (⊥ : Ideal (MvPolynomial (Fin 2) (ZMod 2))) (coeffX1 (ZMod 2)) 1 ⊥)) :=
  ChartFracSeparable.hypotheses_inhabited_full (ZMod 2) ⊥
end ChartFracSeparable
end GroundTheory.Heights₂.Heights
