-- Prove2me | Theorems.hex_3f.hex_a6.Thm_JensenOperatorInequality_jensenContraction_of_opConvexIciAll
-- name    : JensenOperatorInequality.jensenContraction_of_opConvexIciAll
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-12-01T22:52:32.199753+00:00
-- url     : https://prove2.me/theorems/3fa63273-8b4d-5e5c-9415-90387c9c4ae3
-- title:
--   Jensen Operator Inequality: jensen Contraction of op Convex Ici All
-- statement:
--   Source: Fumio Hiai, "Matrix Analysis: Matrix Monotone Functions, Matrix Means, and
--   Majorization", Interdisciplinary Information Sciences 16 (2010), 139–248, Theorem 2.5.2.
--
--   Source: https://github.com/Hayata-Yamasaki-Group/lean-quantum/blob/a1256b75b8df99c8b2112a771f5a470d5e06648e/Quantum/TraceInequality/JensenOperatorInequalityIImpIV.lean#L707-L720
-- source:
--   https://github.com/Hayata-Yamasaki-Group/lean-quantum/blob/a1256b75b8df99c8b2112a771f5a470d5e06648e/Quantum/TraceInequality/JensenOperatorInequalityIImpIV.lean#L707-L720

import Definitions.hex_77.hex_e7.Def_Quantum_TraceInequality_BlockDiagonal
import Definitions.hex_92.hex_de.Def_Quantum_TraceInequality_LownerHeinzTheorem
import Mathlib.Analysis.CStarAlgebra.Unitary.Span
import Mathlib.Algebra.Star.UnitaryStarAlgAut
import Definitions.hex_5c.hex_43.Def_Quantum_TraceInequality_JensenOperatorInequalityIImpIV
set_option autoImplicit true
set_option linter.style.longLine false
open JensenOperatorInequality
universe u
open LownerHeinzTheorem
variable {ℋ : Type u}
variable [NormedAddCommGroup ℋ] [InnerProductSpace ℂ ℋ] [CompleteSpace ℋ]
variable [Nontrivial ℋ]
attribute [local instance] JensenOperatorInequality._p2m_local_instance_94cfbbc3db_29
attribute [local instance] JensenOperatorInequality._p2m_local_instance_94cfbbc3db_30
attribute [local instance] JensenOperatorInequality._p2m_local_instance_94cfbbc3db_31
attribute [local instance] JensenOperatorInequality._p2m_local_instance_94cfbbc3db_34

theorem JensenOperatorInequality.jensenContraction_of_opConvexIciAll {f : ℝ → ℝ}
    (hf : OperatorConvexIciAllContNonposAtZero.{u} f) :
    JensenContractionCondition (ℋ := ℋ) f := by sorry
