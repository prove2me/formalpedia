-- Prove2me | Theorems.hex_30.hex_d4.Thm_Formalism_FourierDecayAlt_P_Topx1_hsInner_proj
-- name    : Formalism.FourierDecayAlt.P.Topx1.hsInner_proj
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-28T10:29:32.283685+00:00
-- url     : https://prove2.me/theorems/30d4940d-0634-5655-acbb-efa21f2bd44e
-- title:
--   Topx1: hs Inner proj
-- statement:
--   The Topx1 construction uses the hs Inner proj property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/ParametersUPrimeForULower.lean#L38-L44
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/ParametersUPrimeForULower.lean#L38-L44

import Definitions.hex_b4.hex_bd.Def_Formalism_HermitianCurvature_StatementTop
import Definitions.hex_28.hex_bc.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_RealInputsBuiltClosedForm
import Definitions.hex_f4.hex_38.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_UnipotentCoordinatesMeasurePreserving
import Definitions.hex_33.hex_3a.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_DifferentialOperatorBracket
import Definitions.hex_66.hex_d3.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_HighestWeightPolynomials
import Definitions.hex_33.hex_81.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_FrameCompletion
import Definitions.hex_a8.hex_4b.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_ParametersUPrimeForULower
import Theorems.hex_93.hex_38.Thm_Formalism_FourierDecayAlt_P_Qx2_Good_comp
import Theorems.hex_58.hex_ec.Thm_Formalism_FourierDecayAlt_P_Qx6_HatData_Good_comp
import Theorems.hex_ab.hex_22.Thm_PI_UnitaryGroupMassFormula_QmBorderFull_Four_inner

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
variable {Wp Wq : Type} [NormedAddCommGroup Wp] [InnerProductSpace ℂ Wp] [NormedAddCommGroup Wq]
  [InnerProductSpace ℂ Wq]

theorem Formalism.FourierDecayAlt.P.Topx1.hsInner_proj (E : Wp →L[ℂ] Wp) (hidem : E.comp E = E) (hsa : ∀ v v' : Wp, inner ℂ (E v) v' = inner ℂ v (E v'))
    [FiniteDimensional ℂ Wq] (X Y : Wq →L[ℂ] Wp) :
    Formalism.FourierDecayAlt.B.hsInner (E.comp X) (E.comp Y) = Formalism.FourierDecayAlt.B.hsInner (E.comp X) Y := by sorry
