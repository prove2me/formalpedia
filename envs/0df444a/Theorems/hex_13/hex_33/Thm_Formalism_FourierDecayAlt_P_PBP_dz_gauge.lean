-- Prove2me | Theorems.hex_13.hex_33.Thm_Formalism_FourierDecayAlt_P_PBP_dz_gauge
-- name    : Formalism.FourierDecayAlt.P.PBP.dz_gauge
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-03T20:34:51.723428+00:00
-- url     : https://prove2.me/theorems/13336521-f2fa-5a9c-9774-2aaf6155681e
-- title:
--   PBP: dz gauge
-- statement:
--   The PBP construction uses the dz gauge property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/BasePointInChart.lean#L68-L82
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/BasePointInChart.lean#L68-L82

import Definitions.hex_97.hex_99.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_HeadPictureEmptyWord
import Definitions.hex_f7.hex_f4.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_BasePointInChart
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix MeasureTheory
open scoped ComplexConjugate
noncomputable section
open Formalism Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P Formalism.FourierDecayAlt.P.PBP
open Formalism.REAL Formalism.QuantumDeterminants Formalism.FourierDecayAlt Formalism.FourierDecayAlt.Q
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]

theorem Formalism.FourierDecayAlt.P.PBP.dz_gauge {τ : ℂ} (hτ : τ ≠ 0) (n : ℕ) {f : ℂ → E} (hf : DifferentiableAt ℝ f τ) :
    τ • dz (fun σ => ((‖σ‖ ^ n : ℝ) : ℂ) • f σ) τ =
      ((‖τ‖ ^ n : ℝ) : ℂ) • (τ • dz f τ + ((n : ℂ) / 2) • f τ) := by sorry
