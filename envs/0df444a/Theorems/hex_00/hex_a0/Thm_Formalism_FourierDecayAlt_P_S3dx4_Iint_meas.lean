-- Prove2me | Theorems.hex_00.hex_a0.Thm_Formalism_FourierDecayAlt_P_S3dx4_Iint_meas
-- name    : Formalism.FourierDecayAlt.P.S3dx4.Iint_meas
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-27T08:55:59.62695+00:00
-- url     : https://prove2.me/theorems/00a07b16-ef4d-430f-a433-9288deb0ee17
-- title:
--   S3dx4: Iint meas
-- statement:
--   The S3dx4 construction uses the Iint meas property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/UnfoldIint.lean#L69-L75
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/UnfoldIint.lean#L69-L75

import Definitions.hex_bd.hex_90.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_QuadInner1
import Definitions.hex_e1.hex_cd.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_UnfoldIint
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MeasureTheory Matrix
open scoped InnerProductSpace ENNReal NNReal
open Formalism Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P Formalism.FourierDecayAlt.P.S3dx4
attribute [local instance] Matrix.normedAddCommGroup Matrix.normedSpace
open Formalism.FourierDecayAlt Formalism.FourierDecayAlt.ThreeDimData
variable {k r : ℕ}

theorem Formalism.FourierDecayAlt.P.S3dx4.Iint_meas {A : Formalism.QuantumDeterminants.Mt k r → ℝ≥0∞} (hA : Measurable A)
    (μ : Measure (Formalism.QuantumDeterminants.Mt k r × Formalism.QuantumDeterminants.Mt k r)) [SFinite μ] : Measurable (Iint A μ) := by sorry
