-- Prove2me | solution 1 for TunnellMap.preferred_midpoint_record_of_half
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-26T15:17:45.742399+00:00
-- url     : https://prove2.me/submissions/f408a064-7f7b-44e9-9d94-df58e88ac983

import Definitions.hex_a9.hex_c4.Def_TunnellMap_OrbitLift
import Definitions.hex_8f.hex_c6.Def_TunnellMap_MidpointBound
import Definitions.hex_10.hex_92.Def_TunnellMap_MidpointRecord
import Theorems.hex_25.hex_f7.Thm_TunnellMap_vadd_eq_two_vsmul_of_halfSum
import Theorems.hex_fd.hex_e1.Thm_TunnellMap_GloballyRanked_insertEquiv_at_left
import Theorems.hex_21.hex_72.Thm_TunnellMap_GloballyRanked_insertEquiv_symm_at_right
import Theorems.hex_77.hex_cc.Thm_TunnellMap_assemble_inl
import Theorems.hex_64.hex_e0.Thm_TunnellMap_assemble_inr
import Theorems.hex_f0.hex_dd.Thm_TunnellMap_directionKey_negTriple
import Theorems.hex_9c.hex_34.Thm_TunnellMap_directionKey_primitiveDirection
import Theorems.hex_1c.hex_2a.Thm_TunnellMap_directionScale_ne_zero
import Theorems.hex_e3.hex_1a.Thm_TunnellMap_direction_decomposition
import Theorems.hex_24.hex_df.Thm_TunnellMap_dot_tau
import Theorems.hex_93.hex_24.Thm_TunnellMap_endpoint_scale_equation
import Theorems.hex_9a.hex_89.Thm_TunnellMap_evenEquiv_apply
import Theorems.hex_ba.hex_cc.Thm_TunnellMap_evenEquiv_symm_apply
import Theorems.hex_83.hex_08.Thm_TunnellMap_minusVector_neg_source
import Theorems.hex_9c.hex_a1.Thm_TunnellMap_minusVector_neg_target
import Theorems.hex_08.hex_8e.Thm_TunnellMap_odd_third_ne_zero
import Theorems.hex_ac.hex_c9.Thm_TunnellMap_orientDirection_firstNonzeroPositive
import Theorems.hex_8f.hex_a5.Thm_TunnellMap_plusVector_neg_source
import Theorems.hex_9b.hex_55.Thm_TunnellMap_plusVector_neg_target
import Theorems.hex_4c.hex_45.Thm_TunnellMap_polynomialTriple_neg
import Theorems.hex_02.hex_7b.Thm_TunnellMap_polynomialTriple_triplePolynomial
import Theorems.hex_61.hex_c1.Thm_TunnellMap_preferred_midpoint_generator_bound
import Theorems.hex_0d.hex_ec.Thm_TunnellMap_primitiveDirection_idem
import Theorems.hex_83.hex_a4.Thm_TunnellMap_primitiveDirection_negTriple
import Theorems.hex_53.hex_c2.Thm_TunnellMap_primitiveDirection_two_vsmul
import Theorems.hex_7f.hex_18.Thm_TunnellMap_primitivePartTriple_ne_zero
import Theorems.hex_a3.hex_3c.Thm_TunnellMap_primitivePartTriple_negTriple
import Theorems.hex_71.hex_81.Thm_TunnellMap_primitivePartTriple_two_vsmul
import Theorems.hex_10.hex_07.Thm_TunnellMap_qForm_aLift
import Theorems.hex_4a.hex_52.Thm_TunnellMap_qForm_bLift
import Theorems.hex_52.hex_0c.Thm_TunnellMap_qForm_tau
import Theorems.hex_5b.hex_f8.Thm_TunnellMap_qForm_vsmul
import Theorems.hex_6e.hex_c0.Thm_TunnellMap_representativeEdgeKey_neg_source
import Theorems.hex_16.hex_5e.Thm_TunnellMap_representativeEdgeKey_neg_target
import Theorems.hex_1d.hex_7b.Thm_TunnellMap_residualSourceLift_neg
import Theorems.hex_bd.hex_d8.Thm_TunnellMap_residualTargetLift_neg
import Theorems.hex_e6.hex_6b.Thm_TunnellMap_tripleContent_negTriple
import Theorems.hex_84.hex_49.Thm_TunnellMap_tripleContent_orientDirection
import Theorems.hex_46.hex_de.Thm_TunnellMap_tripleContent_primitiveDirection
import Theorems.hex_c1.hex_be.Thm_TunnellMap_tripleContent_primitivePartTriple
import Theorems.hex_e4.hex_ac.Thm_TunnellMap_triplePolynomial_coeff_one
import Theorems.hex_da.hex_cb.Thm_TunnellMap_triplePolynomial_coeff_two
import Theorems.hex_01.hex_72.Thm_TunnellMap_triplePolynomial_coeff_zero
import Theorems.hex_9e.hex_fa.Thm_TunnellMap_triplePolynomial_negTriple
import Theorems.hex_14.hex_4f.Thm_TunnellMap_triplePolynomial_vsmul
attribute [local simp] TunnellMap.GloballyRanked.insertEquiv_at_left
attribute [local simp] TunnellMap.GloballyRanked.insertEquiv_symm_at_right
attribute [local simp] TunnellMap.assemble_inl
attribute [local simp] TunnellMap.assemble_inr
attribute [local simp] TunnellMap.directionKey_negTriple
attribute [local simp] TunnellMap.directionKey_primitiveDirection
attribute [local simp] TunnellMap.dot_tau
attribute [local simp] TunnellMap.evenEquiv_apply
attribute [local simp] TunnellMap.evenEquiv_symm_apply
attribute [local simp] TunnellMap.minusVector_neg_source
attribute [local simp] TunnellMap.minusVector_neg_target
attribute [local simp] TunnellMap.plusVector_neg_source
attribute [local simp] TunnellMap.plusVector_neg_target
attribute [local simp] TunnellMap.polynomialTriple_neg
attribute [local simp] TunnellMap.polynomialTriple_triplePolynomial
attribute [local simp] TunnellMap.primitiveDirection_idem
attribute [local simp] TunnellMap.primitiveDirection_negTriple
attribute [local simp] TunnellMap.primitiveDirection_two_vsmul
attribute [local simp] TunnellMap.primitivePartTriple_negTriple
attribute [local simp] TunnellMap.primitivePartTriple_two_vsmul
attribute [local simp] TunnellMap.qForm_aLift
attribute [local simp] TunnellMap.qForm_bLift
attribute [local simp] TunnellMap.qForm_tau
attribute [local simp] TunnellMap.qForm_vsmul
attribute [local simp] TunnellMap.representativeEdgeKey_neg_source
attribute [local simp] TunnellMap.representativeEdgeKey_neg_target
attribute [local simp] TunnellMap.residualSourceLift_neg
attribute [local simp] TunnellMap.residualTargetLift_neg
attribute [local simp] TunnellMap.tripleContent_negTriple
attribute [local simp] TunnellMap.tripleContent_orientDirection
attribute [local simp] TunnellMap.tripleContent_primitiveDirection
attribute [local simp] TunnellMap.tripleContent_primitivePartTriple
attribute [local simp] TunnellMap.triplePolynomial_coeff_one
attribute [local simp] TunnellMap.triplePolynomial_coeff_two
attribute [local simp] TunnellMap.triplePolynomial_coeff_zero
attribute [local simp] TunnellMap.triplePolynomial_negTriple
attribute [local simp] TunnellMap.triplePolynomial_vsmul



set_option autoImplicit true
open TunnellMap
namespace TunnellMap
theorem _root_.solution {n : ℤ} (hn : Odd n)
    (s : BResidual n) (t target : AResidual n) (htarget : target = preferredTarget s t)
    (h : Triple) (hodd : Odd h.z)
    (hhalf : IsHalfSum h (residualSourceLift s) (residualTargetLift target))
    (hpref : preferredVector s t = vsmul 2 h) :
    Nonempty (PreferredMidpointRecord s t) := by
  have hne : h ≠ ⟨0, 0, 0⟩ := odd_third_ne_zero hodd
  let d := primitiveDirection h
  let q := directionScale h
  have hdec : h = vsmul q d := direction_decomposition h
  have hdir : d = primitiveDirection (preferredVector s t) := by
    rw [hpref, primitiveDirection_two_vsmul hne]
  have hqne : q ≠ 0 := directionScale_ne_zero hne
  have hzprod : h.z = q * d.z := congrArg Triple.z hdec
  have hprodOdd : Odd (q * d.z) := by
    rw [← hzprod]
    exact hodd
  have hqodd : Odd q := (Int.odd_mul.mp hprodOdd).1
  have hdodd : Odd d.z := (Int.odd_mul.mp hprodOdd).2
  have hfirst : FirstNonzeroPositive d := by
    exact orientDirection_firstNonzeroPositive (primitivePartTriple_ne_zero hne)
  have hline : vadd (residualSourceLift s) (residualTargetLift target) =
      vsmul (2 * q) d := by
    calc
      vadd (residualSourceLift s) (residualTargetLift target) = vsmul 2 h :=
        vadd_eq_two_vsmul_of_halfSum hhalf
      _ = vsmul 2 (vsmul q d) := by rw [hdec]
      _ = vsmul (2 * q) d := by ext <;> simp [vsmul] <;> ring
  have hnorm : qForm (residualTargetLift target) = qForm (residualSourceLift s) := by
    simp [residualTargetLift, residualSourceLift]
  have hscale := endpoint_scale_equation hnorm (mul_ne_zero (by norm_num) hqne)
    (Or.inl hline)
  have hbilinear : qBilinear (residualSourceLift s) d = q * qForm d := by
    nlinarith
  have htargetFormula : residualTargetLift target =
      vadd (negTriple (residualSourceLift s)) (vsmul (2 * q) d) := by
    apply Triple.ext
    · have hx := congrArg Triple.x hline
      simp [vadd, vsmul, negTriple] at hx ⊢
      linarith
    · have hy := congrArg Triple.y hline
      simp [vadd, vsmul, negTriple] at hy ⊢
      linarith
    · have hz := congrArg Triple.z hline
      simp [vadd, vsmul, negTriple] at hz ⊢
      linarith
  have hbound := preferred_midpoint_generator_bound hn s t
  refine ⟨{
    target := target
    target_eq := htarget
    half := h
    half_odd := hodd
    half_sum := hhalf
    direction := d
    multiplier := q
    direction_eq := hdir
    half_decomposition := hdec
    multiplier_odd := hqodd
    direction_third_odd := hdodd
    direction_oriented := hfirst
    bilinear := hbilinear
    target_formula := htargetFormula
    direction_bound := ?_ }⟩
  simpa [hdir] using hbound
end TunnellMap
