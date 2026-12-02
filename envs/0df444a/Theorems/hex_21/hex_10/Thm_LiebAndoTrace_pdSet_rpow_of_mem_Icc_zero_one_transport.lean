-- Prove2me | Theorems.hex_21.hex_10.Thm_LiebAndoTrace_pdSet_rpow_of_mem_Icc_zero_one_transport
-- name    : LiebAndoTrace.pdSet_rpow_of_mem_Icc_zero_one_transport
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-12-02T00:39:18.247247+00:00
-- url     : https://prove2.me/theorems/211034c6-2616-5615-abcc-ab016a3725f2
-- title:
--   Lieb Ando Trace: pd Set rpow of mem Icc zero one transport
-- statement:
--   The Lieb Ando Trace construction uses the pd Set rpow of mem Icc zero one transport property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/Hayata-Yamasaki-Group/lean-quantum/blob/a1256b75b8df99c8b2112a771f5a470d5e06648e/Quantum/TraceInequality/LiebAndo/PositiveDefiniteGeometry.lean#L64-L78
-- source:
--   https://github.com/Hayata-Yamasaki-Group/lean-quantum/blob/a1256b75b8df99c8b2112a771f5a470d5e06648e/Quantum/TraceInequality/LiebAndo/PositiveDefiniteGeometry.lean#L64-L78

import Definitions.hex_b2.hex_1b.Def_Quantum_TraceInequality_LiebAndo_HSBridgeCore
import Definitions.hex_23.hex_5d.Def_Quantum_TraceInequality_LiebAndo_PositiveDefiniteGeometry
set_option autoImplicit true
open LiebAndoTrace
universe u
open LownerHeinzTheorem
open GeneralizedPerspectiveFunction
open HilbertSchmidtOperatorSpace
open OperatorGeometricMean
open Module.End Polynomial
variable {ℋ : Type u}
variable [NormedAddCommGroup ℋ] [InnerProductSpace ℂ ℋ] [CompleteSpace ℋ]
variable [FiniteDimensional ℂ ℋ] [Nontrivial ℋ]
attribute [local instance] LiebAndoTrace.geometryNonnegSpectrumClass
omit [FiniteDimensional ℂ ℋ]

theorem LiebAndoTrace.pdSet_rpow_of_mem_Icc_zero_one_transport
    {p : ℝ} (hp : p ∈ Set.Icc (0 : ℝ) 1) {A : (ℋ →L[ℂ] ℋ)} (hA : A ∈ pdSet (ℋ := ℋ)) :
    A ^ p ∈ pdSet (ℋ := ℋ) := by sorry
