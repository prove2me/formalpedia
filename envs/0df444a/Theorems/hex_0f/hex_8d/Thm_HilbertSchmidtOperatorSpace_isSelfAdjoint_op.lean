-- Prove2me | Theorems.hex_0f.hex_8d.Thm_HilbertSchmidtOperatorSpace_isSelfAdjoint_op
-- name    : HilbertSchmidtOperatorSpace.isSelfAdjoint_op
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-12-02T00:34:58.525833+00:00
-- url     : https://prove2.me/theorems/0f8db282-d8c4-5d27-8d55-6b346500eb09
-- title:
--   Hilbert Schmidt Operator Space: is Self Adjoint op
-- statement:
--   The Hilbert Schmidt Operator Space construction uses the is Self Adjoint op property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/Hayata-Yamasaki-Group/lean-quantum/blob/a1256b75b8df99c8b2112a771f5a470d5e06648e/Quantum/TraceInequality/HilbertSchmidtOperatorSpace.lean#L497-L499
-- source:
--   https://github.com/Hayata-Yamasaki-Group/lean-quantum/blob/a1256b75b8df99c8b2112a771f5a470d5e06648e/Quantum/TraceInequality/HilbertSchmidtOperatorSpace.lean#L497-L499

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
omit [FiniteDimensional ℂ ℋ]

theorem HilbertSchmidtOperatorSpace.isSelfAdjoint_op (A : QuantumState.B ℋ) (hA : IsSelfAdjoint A) :
    IsSelfAdjoint (MulOpposite.op A : (QuantumState.B ℋ)ᵐᵒᵖ) := by sorry
