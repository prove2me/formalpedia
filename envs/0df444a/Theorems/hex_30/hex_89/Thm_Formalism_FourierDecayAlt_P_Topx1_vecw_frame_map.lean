-- Prove2me | Theorems.hex_30.hex_89.Thm_Formalism_FourierDecayAlt_P_Topx1_vecw_frame_map
-- name    : Formalism.FourierDecayAlt.P.Topx1.vecw_frame_map
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-28T18:41:14.447131+00:00
-- url     : https://prove2.me/theorems/3089cf92-cbf1-5667-a684-c8e04ba27e65
-- title:
--   Topx1: vecw frame map
-- statement:
--   The Topx1 construction uses the vecw frame map property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/ParametersUPrimeForULower.lean#L654-L663
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/ParametersUPrimeForULower.lean#L654-L663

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

theorem Formalism.FourierDecayAlt.P.Topx1.vecw_frame_map {g : B.Mat k r} (hgU : g ∈ UH (Hpk k r))
    (hgW : ∀ w, inWb k r w → inWb k r (g *ᵥ w)) {m : ℕ} {vs vs' : List (Fin (2 * r + k + 1) → ℂ)}
    (hvs : ∀ v ∈ vs', ∃ c : ℂ, ∃ v0 ∈ vs, v = c • (g *ᵥ v0))
    {Bs : Fin m → Fin (2 * r + k + 1) → ℂ} (hB : Q.IsFrameOf k r vs Bs) :
    Q.IsFrameOf k r vs' (fun a => g *ᵥ Bs a) := by sorry
