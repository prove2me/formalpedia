-- Prove2me | Theorems.hex_17.hex_3e.Thm_HilbertSchmidtOperatorSpace_re_hsInner_eq_traceRe
-- name    : HilbertSchmidtOperatorSpace.re_hsInner_eq_traceRe
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-12-02T00:38:54.354131+00:00
-- url     : https://prove2.me/theorems/173e0db4-0ef4-53b4-80e8-cbcc9bb020c8
-- title:
--   Hilbert Schmidt Operator Space: re hs Inner eq trace Re
-- statement:
--   The Hilbert Schmidt Operator Space construction uses the re hs Inner eq trace Re property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/Hayata-Yamasaki-Group/lean-quantum/blob/a1256b75b8df99c8b2112a771f5a470d5e06648e/Quantum/TraceInequality/HilbertSchmidtOperatorSpace.lean#L335-L339
-- source:
--   https://github.com/Hayata-Yamasaki-Group/lean-quantum/blob/a1256b75b8df99c8b2112a771f5a470d5e06648e/Quantum/TraceInequality/HilbertSchmidtOperatorSpace.lean#L335-L339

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

theorem HilbertSchmidtOperatorSpace.re_hsInner_eq_traceRe (X Y : QuantumState.B ℋ) :
    Complex.re (inner ℂ (ofOp X) (ofOp Y)) =
      Complex.re
        (LinearMap.trace ℂ ℋ ((star X * Y : QuantumState.B ℋ) : ℋ →ₗ[ℂ] ℋ)) := by sorry
