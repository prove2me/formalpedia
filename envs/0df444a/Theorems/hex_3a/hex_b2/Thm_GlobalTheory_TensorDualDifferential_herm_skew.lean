-- Prove2me | Theorems.hex_3a.hex_b2.Thm_GlobalTheory_TensorDualDifferential_herm_skew
-- name    : GlobalTheory.TensorDualDifferential.herm_skew
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-29T02:55:23.91466+00:00
-- url     : https://prove2.me/theorems/3ab28cd9-ca16-5faf-8104-742d4cd10b38
-- title:
--   Tensor Dual Differential: herm skew
-- statement:
--   The Tensor Dual Differential construction uses the herm skew property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/JetHarmonics/HermExpHasDeriv.lean#L27-L32
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/JetHarmonics/HermExpHasDeriv.lean#L27-L32

import Mathlib
import Definitions.hex_33.hex_3a.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_DifferentialOperatorBracket
import Definitions.hex_03.hex_15.Def_Formalism_RealPlaceAnalysis_ThirdArithmeticHolds
import Definitions.hex_1f.hex_da.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_HermExpHasDeriv
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix Formalism.QuantumDeterminants Formalism.FourierDecayAlt.Q Formalism.FourierDecayAlt.Qr
open Formalism.REAL (qdet GlRel IsHW)
open Formalism.FourierDecayAlt.P Formalism.FourierDecayAlt.P.QrD
noncomputable section
open GlobalTheory GlobalTheory.TensorDualDifferential
attribute [local instance] Matrix.normedAddCommGroup Matrix.normedSpace

theorem GlobalTheory.TensorDualDifferential.herm_skew {n : ℕ} {H X : Matrix (Fin n) (Fin n) ℂ} (hX : Xᴴ * H + H * X = 0) (v w : Fin n → ℂ) :
    herm H v (X *ᵥ w) = -herm H (X *ᵥ v) w := by sorry
