-- Prove2me | Theorems.hex_1a.hex_54.Thm_HilbertSchmidtOperatorSpace_leftMulHS_rightMulHS_commute
-- name    : HilbertSchmidtOperatorSpace.leftMulHS_rightMulHS_commute
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-12-02T00:38:50.78782+00:00
-- url     : https://prove2.me/theorems/1a54fd7d-c9df-55ce-9c9b-a6f280c0723b
-- title:
--   Hilbert Schmidt Operator Space: left Mul HS right Mul HS commute
-- statement:
--   The Hilbert Schmidt Operator Space construction uses the left Mul HS right Mul HS commute property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/Hayata-Yamasaki-Group/lean-quantum/blob/a1256b75b8df99c8b2112a771f5a470d5e06648e/Quantum/TraceInequality/HilbertSchmidtOperatorSpace.lean#L237-L241
-- source:
--   https://github.com/Hayata-Yamasaki-Group/lean-quantum/blob/a1256b75b8df99c8b2112a771f5a470d5e06648e/Quantum/TraceInequality/HilbertSchmidtOperatorSpace.lean#L237-L241

import Definitions.hex_31.hex_ac.Def_Quantum_TraceInequality_GeneralizedPerspectiveFunction
import Mathlib.Analysis.InnerProductSpace.Trace
import Definitions.hex_1d.hex_ed.Def_Quantum_QuantumMechanics_OperatorNotation
import Definitions.hex_93.hex_53.Def_Quantum_TraceInequality_HilbertSchmidtOperatorSpace
set_option autoImplicit true
open HilbertSchmidtOperatorSpace
open LownerHeinzTheorem
universe u
noncomputable section
variable {ℋ : Type u}
variable [NormedAddCommGroup ℋ] [InnerProductSpace ℂ ℋ] [CompleteSpace ℋ]
variable [FiniteDimensional ℂ ℋ]
omit [CompleteSpace ℋ]

theorem HilbertSchmidtOperatorSpace.leftMulHS_rightMulHS_commute (A B : QuantumState.B ℋ) :
    Commute (leftMulHS A) (rightMulHS B) := by sorry
