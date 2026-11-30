-- Prove2me | Theorems.hex_21.hex_85.Thm_Formalism_FourierDecayAlt_P_Topx1_vecw_conj_eq
-- name    : Formalism.FourierDecayAlt.P.Topx1.vecw_conj_eq
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-28T11:47:50.774862+00:00
-- url     : https://prove2.me/theorems/21851ef2-5566-4703-91cf-cd2271a1729c
-- title:
--   Topx1: vecw conj eq
-- statement:
--   The Topx1 construction uses the vecw conj eq property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/ParametersUPrimeForULower.lean#L708-L719
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/ParametersUPrimeForULower.lean#L708-L719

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

theorem Formalism.FourierDecayAlt.P.Topx1.vecw_conj_eq {m₀ : B.Mat k r} (hmU : m₀ ∈ UH (Hpk k r)) (um : IsUnit m₀.det) {m : ℕ}
    (Bs' : Fin m → Fin (2 * r + k + 1) → ℂ) (a b : Fin m) :
    Q.unitB (Hpk k r) (fun a => m₀ *ᵥ Bs' a) a b = m₀ * Q.unitB (Hpk k r) Bs' a b * m₀⁻¹ ∧
    hpart1 (Hpk k r) (m₀ * Q.unitB (Hpk k r) Bs' a b * m₀⁻¹) = m₀ * hpart1 (Hpk k r) (Q.unitB (Hpk k r) Bs' a b) * m₀⁻¹ ∧
    hpart2 (Hpk k r) (m₀ * Q.unitB (Hpk k r) Bs' a b * m₀⁻¹) = m₀ * hpart2 (Hpk k r) (Q.unitB (Hpk k r) Bs' a b) * m₀⁻¹ := by sorry
