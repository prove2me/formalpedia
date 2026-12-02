-- Prove2me | Theorems.hex_35.hex_aa.Thm_OperatorGeometricMean_jointlyConvexOn_operatorPowerMean_pdSet
-- name    : OperatorGeometricMean.jointlyConvexOn_operatorPowerMean_pdSet
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-12-02T00:34:42.191817+00:00
-- url     : https://prove2.me/theorems/35aa93ed-074d-58e3-9bbb-0278f795c93c
-- title:
--   Operator Geometric Mean: jointly Convex On operator Power Mean pd Set
-- statement:
--   Theorem 1.1, convex range: the operator `(α, β)`-power mean is jointly convex on
--   strictly positive operators for `1 ≤ α ≤ 2` and `0 ≤ β ≤ 1`.
--
--   Source: I. Nikoufar, A. Ebadian, M. Eshaghi Gordji, "The simplest proof of Lieb concavity
--   theorem", Advances in Mathematics 248 (2013), 531--533, Theorem 1.1 (convex range).
--   With the operator arguments of the source exchanged, this corresponds to the closed exponent
--   range 1≤α≤2, 0≤β≤1 on the positive definite cone.
--
--   Source: https://github.com/Hayata-Yamasaki-Group/lean-quantum/blob/a1256b75b8df99c8b2112a771f5a470d5e06648e/Quantum/TraceInequality/OperatorGeometricMean.lean#L110-L142
-- source:
--   https://github.com/Hayata-Yamasaki-Group/lean-quantum/blob/a1256b75b8df99c8b2112a771f5a470d5e06648e/Quantum/TraceInequality/OperatorGeometricMean.lean#L110-L142

import Definitions.hex_31.hex_ac.Def_Quantum_TraceInequality_GeneralizedPerspectiveFunction
import Definitions.hex_ff.hex_1f.Def_Quantum_TraceInequality_OperatorGeometricMean
set_option autoImplicit true
open OperatorGeometricMean
universe u
open LownerHeinzTheorem
open GeneralizedPerspectiveFunction
variable {ℋ : Type u}
variable [NormedAddCommGroup ℋ] [InnerProductSpace ℂ ℋ] [CompleteSpace ℋ]
variable [Nontrivial ℋ]

theorem OperatorGeometricMean.jointlyConvexOn_operatorPowerMean_pdSet
    {α β : ℝ}
    (hα : α ∈ Set.Icc (1 : ℝ) 2)
    (hβ : β ∈ Set.Icc (0 : ℝ) 1) :
    JointlyConvexOn pdSet pdSet
      (operatorPowerMean (ℋ := ℋ) α β) := by sorry
