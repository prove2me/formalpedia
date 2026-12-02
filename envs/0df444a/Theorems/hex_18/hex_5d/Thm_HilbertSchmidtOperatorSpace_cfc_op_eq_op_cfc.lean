-- Prove2me | Theorems.hex_18.hex_5d.Thm_HilbertSchmidtOperatorSpace_cfc_op_eq_op_cfc
-- name    : HilbertSchmidtOperatorSpace.cfc_op_eq_op_cfc
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-12-02T00:38:58.843032+00:00
-- url     : https://prove2.me/theorems/185ddc23-86c3-53c3-b6c9-04c312cf4630
-- title:
--   Hilbert Schmidt Operator Space: cfc op eq op cfc
-- statement:
--   The Hilbert Schmidt Operator Space construction uses the cfc op eq op cfc property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/Hayata-Yamasaki-Group/lean-quantum/blob/a1256b75b8df99c8b2112a771f5a470d5e06648e/Quantum/TraceInequality/HilbertSchmidtOperatorSpace.lean#L548-L572
-- source:
--   https://github.com/Hayata-Yamasaki-Group/lean-quantum/blob/a1256b75b8df99c8b2112a771f5a470d5e06648e/Quantum/TraceInequality/HilbertSchmidtOperatorSpace.lean#L548-L572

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

theorem HilbertSchmidtOperatorSpace.cfc_op_eq_op_cfc [ContinuousFunctionalCalculus ℝ (QuantumState.B ℋ) IsSelfAdjoint]
    [ContinuousFunctionalCalculus ℝ ((QuantumState.B ℋ)ᵐᵒᵖ) IsSelfAdjoint] [Nontrivial
        (QuantumState.B ℋ)]
    (f : ℝ → ℝ) (A : QuantumState.B ℋ) (hA : IsSelfAdjoint A)
    (hf : ContinuousOn f (spectrum ℝ A)) :
    cfc (R := ℝ) (A := (QuantumState.B ℋ)ᵐᵒᵖ) (p := IsSelfAdjoint) f (MulOpposite.op A) =
      MulOpposite.op (cfcR f A) := by sorry
