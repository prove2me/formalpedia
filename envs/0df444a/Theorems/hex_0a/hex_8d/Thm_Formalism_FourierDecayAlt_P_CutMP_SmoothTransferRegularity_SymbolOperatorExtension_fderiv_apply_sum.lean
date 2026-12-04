-- Prove2me | Theorems.hex_0a.hex_8d.Thm_Formalism_FourierDecayAlt_P_CutMP_SmoothTransferRegularity_SymbolOperatorExtension_fderiv_apply_sum
-- name    : Formalism.FourierDecayAlt.P.CutMP.SmoothTransferRegularity.SymbolOperatorExtension.fderiv_apply_sum
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-04T01:01:54.633531+00:00
-- url     : https://prove2.me/theorems/0a8d4c34-c816-5885-94d0-4d7bc4f3462b
-- title:
--   Symbol Operator Extension: fderiv apply sum
-- statement:
--   The Symbol Operator Extension construction uses the fderiv apply sum property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/SymbolOperatorFieldHolds.lean#L62-L72
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/SymbolOperatorFieldHolds.lean#L62-L72

import Definitions.hex_38.hex_2c.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_ChartEqsOfParts
import Definitions.hex_32.hex_f0.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_SymbolOperatorFieldHolds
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
open Formalism.FourierDecayAlt.P.CutMP.SmoothTransferRegularity.SymbolOperatorExtension
variable {d : ℕ}

theorem Formalism.FourierDecayAlt.P.CutMP.SmoothTransferRegularity.SymbolOperatorExtension.fderiv_apply_sum (f : (Fin d → ℝ) → ℂ) (x v : Fin d → ℝ) :
    fderiv ℝ f x v = ∑ i, (v i : ℂ) * fderiv ℝ f x (Pi.single i 1) := by sorry
