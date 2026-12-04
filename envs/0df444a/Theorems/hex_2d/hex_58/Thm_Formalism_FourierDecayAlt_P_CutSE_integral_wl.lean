-- Prove2me | Theorems.hex_2d.hex_58.Thm_Formalism_FourierDecayAlt_P_CutSE_integral_wl
-- name    : Formalism.FourierDecayAlt.P.CutSE.integral_wl
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-04T06:31:25.391321+00:00
-- url     : https://prove2.me/theorems/2d586b90-d739-51b1-a7f4-99cbedba5a4f
-- title:
--   Cut SE: integral wl
-- statement:
--   The Cut SE construction uses the integral wl property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/CutSEOuterLeib.lean#L25-L28
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/CutSEOuterLeib.lean#L25-L28

import Definitions.hex_df.hex_a5.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutSELeib
import Definitions.hex_1e.hex_20.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutSEOuterLeib
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory Filter Topology
open scoped ComplexConjugate
noncomputable section
open Formalism Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P Formalism.FourierDecayAlt.P.CutSE
open Formalism.REAL Formalism.QuantumDeterminants Formalism.FourierDecayAlt.Q Formalism.FourierDecayAlt.Wd Formalism.FourierDecayAlt.P5 Formalism.FourierDecayAlt.P5.HerA Formalism.FourierDecayAlt.P5.HerB Formalism.FourierDecayAlt.P5.HerC
  Formalism.FourierDecayAlt.P5.HerD

theorem Formalism.FourierDecayAlt.P.CutSE.integral_wl {α : Type*} [MeasurableSpace α] {ν : Measure α} {f g : α → ℂ} (hf : Integrable f ν)
    (hg : Integrable g ν) : ∫ x, wl (f x) (g x) ∂ν = wl (∫ x, f x ∂ν) (∫ x, g x ∂ν) := by sorry
