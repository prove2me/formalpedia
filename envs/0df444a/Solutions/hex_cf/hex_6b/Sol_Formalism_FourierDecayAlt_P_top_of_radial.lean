-- Prove2me | solution 1 for Formalism.FourierDecayAlt.P.top_of_radial
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-03T05:12:10.440606+00:00
-- url     : https://prove2.me/submissions/06017c20-adaa-4eef-9364-51fd3c9587d2

import Definitions.hex_b4.hex_bd.Def_Formalism_HermitianCurvature_StatementTop
import Definitions.hex_28.hex_bc.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_RealInputsBuiltClosedForm
import Definitions.hex_f4.hex_38.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_UnipotentCoordinatesMeasurePreserving
import Definitions.hex_33.hex_3a.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_DifferentialOperatorBracket
import Definitions.hex_66.hex_d3.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_HighestWeightPolynomials
import Definitions.hex_33.hex_81.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_FrameCompletion
import Definitions.hex_a8.hex_4b.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_ParametersUPrimeForULower
import Theorems.hex_96.hex_33.Thm_Formalism_FourierDecayAlt_P_Topx1_hsInner_sum_smul_left
import Theorems.hex_30.hex_d4.Thm_Formalism_FourierDecayAlt_P_Topx1_hsInner_proj
import Theorems.hex_b5.hex_ef.Thm_Formalism_FourierDecayAlt_P_Topx1_act_mul

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Finset MeasureTheory NumberField Formalism.FourierDecayAlt
open scoped Matrix
open Formalism Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P Formalism.FourierDecayAlt.P.Topx1
noncomputable section
namespace Formalism.FourierDecayAlt.P.Topx1
namespace _root_.Formalism.FourierDecayAlt.P
theorem _root_.solution : Top.TopOfRadial := by
  intro Wp Wq _ _ _ _ _ _ P l0 T ν' m₀ Θ TP X μ L st hD hTL w A ε F hA hcl Φ hΦ p c g e' TP' τ hp hcg hτ hint
    hV hex hd
  unfold Top.topOf P5.topDens
  refine Finset.sum_congr rfl fun e _ => ?_
  set x := P5.act (P5.bTall L (D.positionted w)) (Top.firstStateVector Φ) with hx
  set y := P5.act (Fr.ofWord L st (D.positionted w)).F x with hy
  have hVe : D.vecV T.base ν' m₀ (Θ.Θ w e F) p = τ ((y e : Q.Fn P.k P.r (Wq →L[ℂ] Wp)) c g) := by
    rw [hV e, act_mul]
  rw [hVe, act_mul, hd y e, hsInner_sum_smul_left]
  refine Finset.sum_congr rfl fun ρ _ => ?_
  rw [hint, hτ, hsInner_proj (TP'.E ρ) (TP'.idem ρ) (TP'.selfAdj ρ)]
  push_cast
  ring
end _root_.Formalism.FourierDecayAlt.P
end Formalism.FourierDecayAlt.P.Topx1
