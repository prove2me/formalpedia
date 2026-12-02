-- Prove2me | Theorems.hex_34.hex_39.Thm_JensenOperatorInequality_IntervalCompression_contraction
-- name    : JensenOperatorInequality.IntervalCompression.contraction
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-12-01T23:01:44.143133+00:00
-- url     : https://prove2.me/theorems/3439dcc7-d6ff-5c60-9587-1e1a0779457c
-- title:
--   Interval Compression: contraction
-- statement:
--   General-interval Julia dilation. Continuity is explicit at this layer.
--
--   Source: https://github.com/Hayata-Yamasaki-Group/lean-quantum/blob/a1256b75b8df99c8b2112a771f5a470d5e06648e/Quantum/TraceInequality/JensenOperatorInequalityInterval.lean#L300-L498
-- source:
--   https://github.com/Hayata-Yamasaki-Group/lean-quantum/blob/a1256b75b8df99c8b2112a771f5a470d5e06648e/Quantum/TraceInequality/JensenOperatorInequalityInterval.lean#L300-L498

import Definitions.hex_13.hex_9d.Def_Quantum_TraceInequality_UnitaryBlockMatrix
import Definitions.hex_92.hex_de.Def_Quantum_TraceInequality_LownerHeinzTheorem
import Definitions.hex_19.hex_0e.Def_Quantum_TraceInequality_LownerHeinz_Defs
import Definitions.hex_42.hex_c1.Def_Quantum_TraceInequality_Core
import Definitions.hex_67.hex_4b.Def_Quantum_TraceInequality_CompressionInequality_SpectralBounds
import Definitions.hex_b3.hex_b9.Def_Quantum_TraceInequality_CompressionInequality_RotatedBlockCompression
import Definitions.hex_8e.hex_79.Def_Quantum_TraceInequality_CompressionInequality_JuliaUnitary
import Definitions.hex_be.hex_4e.Def_Quantum_TraceInequality_CompressionInequality_DefectOperators
import Definitions.hex_19.hex_83.Def_Quantum_TraceInequality_CompressionInequality_ContractionInstances
import Definitions.hex_2a.hex_2b.Def_Quantum_TraceInequality_CompressionInequality_BlockMatrix
import Definitions.hex_77.hex_e7.Def_Quantum_TraceInequality_BlockDiagonal
import Definitions.hex_ce.hex_a2.Def_Quantum_TraceInequality_BasicTheorems
import Definitions.hex_94.hex_4f.Def_Quantum_TraceInequality_Basic
import Definitions.hex_1d.hex_ed.Def_Quantum_QuantumMechanics_OperatorNotation
import Definitions.hex_47.hex_86.Def_Quantum_TraceInequality_JensenOperatorInequalityFinite
import Definitions.hex_70.hex_45.Def_Quantum_TraceInequality_JensenOperatorInequalityInterval
set_option autoImplicit true
open JensenOperatorInequality
open LownerHeinzTheorem
universe u v
variable {ℋ : Type u} [NormedAddCommGroup ℋ] [InnerProductSpace ℂ ℋ]
  [CompleteSpace ℋ] [Nontrivial ℋ]
open JensenOperatorInequality.IntervalCompression
open HansenPedersen hiding cfcR
open HansenPedersen.ConvexityCharacterization
open scoped HansenPedersen.ConvexityCharacterization.ContractionInstances

theorem JensenOperatorInequality.IntervalCompression.contraction {I : Set ℝ} {f : ℝ → ℝ}
    (hI : I.OrdConnected) (h0 : 0 ∈ I) (hf : ContinuousOn f I)
    (hop : OperatorConvexOnAll.{u} I f) (hf0 : f 0 ≤ 0)
    {H : Type u} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    [Nontrivial H] {A C : L H} (hA : IsSelfAdjoint A)
    (hσA : spectrum ℝ A ⊆ I) (hC : ‖C‖ ≤ 1) :
    cfcR f (star C * A * C) ≤ star C * cfcR f A * C := by sorry
