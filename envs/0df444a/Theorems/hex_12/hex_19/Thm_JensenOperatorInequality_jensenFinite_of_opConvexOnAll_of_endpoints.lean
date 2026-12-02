-- Prove2me | Theorems.hex_12.hex_19.Thm_JensenOperatorInequality_jensenFinite_of_opConvexOnAll_of_endpoints
-- name    : JensenOperatorInequality.jensenFinite_of_opConvexOnAll_of_endpoints
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-12-01T23:02:03.290917+00:00
-- url     : https://prove2.me/theorems/12199de9-7ff9-549e-b312-9276f0fb8489
-- title:
--   Jensen Operator Inequality: jensen Finite of op Convex On All of endpoints
-- statement:
--   Finite contractive Jensen on a general interval. Continuity is assumed only at the
--   endpoints of `I` that belong to `I`; interior continuity is derived from operator
--   convexity, and open intervals need no continuity assumption
--   (`jensenFinite_of_opConvexOnAll_of_isOpen`).
--   Endpoint continuity is an explicit hypothesis of this theorem.
--
--   Source: https://github.com/Hayata-Yamasaki-Group/lean-quantum/blob/a1256b75b8df99c8b2112a771f5a470d5e06648e/Quantum/TraceInequality/JensenOperatorInequalityInterval.lean#L701-L712
-- source:
--   https://github.com/Hayata-Yamasaki-Group/lean-quantum/blob/a1256b75b8df99c8b2112a771f5a470d5e06648e/Quantum/TraceInequality/JensenOperatorInequalityInterval.lean#L701-L712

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
attribute [local instance] JensenOperatorInequality._p2m_local_instance_e7a0c7bc55_501
attribute [local instance] JensenOperatorInequality._p2m_local_instance_e7a0c7bc55_502
attribute [local instance] JensenOperatorInequality._p2m_local_instance_e7a0c7bc55_503
attribute [local instance] JensenOperatorInequality._p2m_local_instance_e7a0c7bc55_504

theorem JensenOperatorInequality.jensenFinite_of_opConvexOnAll_of_endpoints {ι : Type v} [Fintype ι]
    {I : Set ℝ} (hI : I.OrdConnected) (h0 : 0 ∈ I)
    {f : ℝ → ℝ} (hf : OperatorConvexOnAll.{u} I f) (hf0 : f 0 ≤ 0)
    (he : ∀ x ∈ I \ interior I, ContinuousWithinAt f I x)
    (A X : ι → QuantumState.B ℋ) (hA : ∀ i, IsSelfAdjoint (A i))
    (hAs : ∀ i, spectrum ℝ (A i) ⊆ I) (hX : ∑ i, star (X i) * X i ≤ 1) :
    cfcR f (∑ i, star (X i) * A i * X i) ≤
      ∑ i, star (X i) * cfcR f (A i) * X i := by sorry
