-- Prove2me | Theorems.hex_27.hex_cc.Thm_Formalism_FourierDecayAlt_P_CutMP_SmoothTransferRegularity_UnitInverseArithmetic_mul_inv_of_isUnit
-- name    : Formalism.FourierDecayAlt.P.CutMP.SmoothTransferRegularity.UnitInverseArithmetic.mul_inv_of_isUnit
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-12-04T00:51:35.924626+00:00
-- url     : https://prove2.me/theorems/27cc90d7-9a99-5040-9e0b-ca8a07ffd565
-- title:
--   Unit Inverse Arithmetic: mul inv of is Unit
-- statement:
--   The Unit Inverse Arithmetic construction uses the mul inv of is Unit property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/CayleyAlgebraicHolds.lean#L16-L17
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/CayleyAlgebraicHolds.lean#L16-L17

import Definitions.hex_83.hex_8c.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_RightTypeAction0
import Definitions.hex_d4.hex_63.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CayleyAlgebraicHolds
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.REAL Formalism.QuantumDeterminants Formalism.FourierDecayAlt NumberField Matrix
open scoped ContDiff
open Formalism Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P Formalism.FourierDecayAlt.P.CutMP Formalism.FourierDecayAlt.P.CutMP.SmoothTransferRegularity
noncomputable section
attribute [local instance] Matrix.normedAddCommGroup Matrix.normedSpace
open Formalism.FourierDecayAlt.P.CutMP.SmoothTransferRegularity.UnitInverseArithmetic
variable {n : Type*} [Fintype n] [DecidableEq n]

theorem Formalism.FourierDecayAlt.P.CutMP.SmoothTransferRegularity.UnitInverseArithmetic.mul_inv_of_isUnit {A : Matrix n n ℂ} (h : IsUnit A) : A * A⁻¹ = 1 := by sorry
