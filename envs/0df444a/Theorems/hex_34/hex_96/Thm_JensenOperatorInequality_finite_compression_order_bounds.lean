-- Prove2me | Theorems.hex_34.hex_96.Thm_JensenOperatorInequality_finite_compression_order_bounds
-- name    : JensenOperatorInequality.finite_compression_order_bounds
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-12-01T23:01:47.432162+00:00
-- url     : https://prove2.me/theorems/3496da85-1477-5f12-8288-e583ec900041
-- title:
--   Jensen Operator Inequality: finite compression order bounds
-- statement:
--   Scalar bounds survive a finite contractive column when the bounding interval contains zero.
--
--   Source: https://github.com/Hayata-Yamasaki-Group/lean-quantum/blob/a1256b75b8df99c8b2112a771f5a470d5e06648e/Quantum/TraceInequality/JensenOperatorInequalityInterval.lean#L121-L147
-- source:
--   https://github.com/Hayata-Yamasaki-Group/lean-quantum/blob/a1256b75b8df99c8b2112a771f5a470d5e06648e/Quantum/TraceInequality/JensenOperatorInequalityInterval.lean#L121-L147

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
omit [Nontrivial ℋ]

theorem JensenOperatorInequality.finite_compression_order_bounds {ι : Type v} [Fintype ι]
    {a b : ℝ} (ha : a ≤ 0) (hb : 0 ≤ b) (A X : ι → ℋ →L[ℂ] ℋ)
    (hlo : ∀ i, algebraMap ℝ (ℋ →L[ℂ] ℋ) a ≤ A i)
    (hhi : ∀ i, A i ≤ algebraMap ℝ (ℋ →L[ℂ] ℋ) b)
    (hX : ∑ i, star (X i) * X i ≤ 1) :
    algebraMap ℝ (ℋ →L[ℂ] ℋ) a ≤ ∑ i, star (X i) * A i * X i ∧
      ∑ i, star (X i) * A i * X i ≤ algebraMap ℝ (ℋ →L[ℂ] ℋ) b := by sorry
