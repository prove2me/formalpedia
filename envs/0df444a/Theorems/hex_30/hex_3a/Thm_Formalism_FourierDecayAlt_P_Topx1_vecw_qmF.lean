-- Prove2me | Theorems.hex_30.hex_3a.Thm_Formalism_FourierDecayAlt_P_Topx1_vecw_qmF
-- name    : Formalism.FourierDecayAlt.P.Topx1.vecw_qmF
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-28T11:46:14.381053+00:00
-- url     : https://prove2.me/theorems/303afddf-a01b-4d0a-8d31-6005169609a4
-- title:
--   Topx1: vecw qm F
-- statement:
--   The Topx1 construction uses the vecw qm F property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/ParametersUPrimeForULower.lean#L778-L787
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/ParametersUPrimeForULower.lean#L778-L787

import Definitions.hex_b4.hex_bd.Def_Formalism_HermitianCurvature_StatementTop
import Definitions.hex_28.hex_bc.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_RealInputsBuiltClosedForm
import Definitions.hex_f4.hex_38.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_UnipotentCoordinatesMeasurePreserving
import Definitions.hex_33.hex_3a.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_DifferentialOperatorBracket
import Definitions.hex_66.hex_d3.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_HighestWeightPolynomials
import Definitions.hex_33.hex_81.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_FrameCompletion
import Definitions.hex_a8.hex_4b.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_ParametersUPrimeForULower
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Matrix MeasureTheory Formalism.REAL Formalism.QuantumDeterminants Formalism.FourierDecayAlt
open Formalism Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P Formalism.FourierDecayAlt.P.Topx1

theorem Formalism.FourierDecayAlt.P.Topx1.vecw_qmF {X Y : Type*} [AddCommGroup X] [Module ℂ X] [AddCommGroup Y] [Module ℂ Y] (V : X →ₗ[ℂ] Y)
    {n t : ℕ} (E : Fin n → Fin n → X → X) (E' : Fin n → Fin n → Y → Y)
    (hE : ∀ i j x, E' i j (V x) = V (E i j x)) (a b : Fin t → Fin n) (u : ℂ) (x : X) :
    Q.qmF E' a b u (V x) = V (Q.qmF E a b u x) := by sorry
