-- Prove2me | Theorems.hex_13.hex_82.Thm_Formalism_FourierDecayAlt_P_Topx1_vecw_base_parts
-- name    : Formalism.FourierDecayAlt.P.Topx1.vecw_base_parts
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-28T09:46:54.605973+00:00
-- url     : https://prove2.me/theorems/138239bd-47d4-5133-aee1-9ef735cc0a79
-- title:
--   Topx1: vecw base parts
-- statement:
--   The Topx1 construction uses the vecw base parts property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/ParametersUPrimeForULower.lean#L673-L696
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/ParametersUPrimeForULower.lean#L673-L696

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
variable {k r : ℕ}
variable {Wp Wq : Type} [NormedAddCommGroup Wp] [InnerProductSpace ℂ Wp]
  [NormedAddCommGroup Wq] [InnerProductSpace ℂ Wq]

theorem Formalism.FourierDecayAlt.P.Topx1.vecw_base_parts (S : B.RealPlaceData k r Wp Wq) {ν' : Fin (2 * r + k + 1) → ℂ} {m₀ : B.Mat k r}
    (hbase : D.IsBaseFrame S ν' m₀) :
    m₀ ∈ UH (Hpk k r) ∧ (∀ w, inWb k r w → inWb k r (m₀ *ᵥ w)) ∧
    m₀⁻¹ ∈ UH (Hpk k r) ∧ (∀ w, inWb k r w → inWb k r (m₀⁻¹ *ᵥ w)) ∧ IsUnit m₀.det ∧
    S.z = (((√(Tz k r S.z' / Tz k r S.z) : ℝ) : ℂ))⁻¹ • (m₀ *ᵥ S.z') ∧
    S.z' = (((√(Tz k r S.z' / Tz k r S.z) : ℝ) : ℂ)) • (m₀⁻¹ *ᵥ S.z) := by sorry
