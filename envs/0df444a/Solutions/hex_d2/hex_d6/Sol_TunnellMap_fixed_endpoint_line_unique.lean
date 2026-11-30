-- Prove2me | solution 1 for TunnellMap.fixed_endpoint_line_unique
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-26T14:37:55.931155+00:00
-- url     : https://prove2.me/submissions/2cc33d19-0ba1-48a2-802f-3324e0d0f16e

import Definitions.hex_a4.hex_0b.Def_TunnellMap_PrimitiveDirection
import Definitions.hex_42.hex_33.Def_TunnellMap_GloballyRankedExistence
import Definitions.hex_4a.hex_05.Def_TunnellMap_ProjectiveKey
import Theorems.hex_92.hex_1c.Thm_TunnellMap_qForm_pos_of_ne_zero
import Theorems.hex_f0.hex_dd.Thm_TunnellMap_directionKey_negTriple
import Theorems.hex_9c.hex_34.Thm_TunnellMap_directionKey_primitiveDirection
import Theorems.hex_8f.hex_a5.Thm_TunnellMap_plusVector_neg_source
import Theorems.hex_83.hex_08.Thm_TunnellMap_minusVector_neg_source
import Theorems.hex_9b.hex_55.Thm_TunnellMap_plusVector_neg_target
import Theorems.hex_9c.hex_a1.Thm_TunnellMap_minusVector_neg_target
import Theorems.hex_6e.hex_c0.Thm_TunnellMap_representativeEdgeKey_neg_source
import Theorems.hex_16.hex_5e.Thm_TunnellMap_representativeEdgeKey_neg_target
import Theorems.hex_93.hex_24.Thm_TunnellMap_endpoint_scale_equation
import Theorems.hex_fd.hex_e1.Thm_TunnellMap_GloballyRanked_insertEquiv_at_left
import Theorems.hex_21.hex_72.Thm_TunnellMap_GloballyRanked_insertEquiv_symm_at_right
import Theorems.hex_24.hex_df.Thm_TunnellMap_dot_tau
import Theorems.hex_9a.hex_89.Thm_TunnellMap_evenEquiv_apply
import Theorems.hex_ba.hex_cc.Thm_TunnellMap_evenEquiv_symm_apply
import Theorems.hex_4c.hex_45.Thm_TunnellMap_polynomialTriple_neg
import Theorems.hex_02.hex_7b.Thm_TunnellMap_polynomialTriple_triplePolynomial
import Theorems.hex_0d.hex_ec.Thm_TunnellMap_primitiveDirection_idem
import Theorems.hex_83.hex_a4.Thm_TunnellMap_primitiveDirection_negTriple
import Theorems.hex_53.hex_c2.Thm_TunnellMap_primitiveDirection_two_vsmul
import Theorems.hex_a3.hex_3c.Thm_TunnellMap_primitivePartTriple_negTriple
import Theorems.hex_71.hex_81.Thm_TunnellMap_primitivePartTriple_two_vsmul
import Theorems.hex_10.hex_07.Thm_TunnellMap_qForm_aLift
import Theorems.hex_4a.hex_52.Thm_TunnellMap_qForm_bLift
import Theorems.hex_52.hex_0c.Thm_TunnellMap_qForm_tau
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
attribute [local simp] TunnellMap.dot_tau
attribute [local simp] TunnellMap.evenEquiv_apply
attribute [local simp] TunnellMap.evenEquiv_symm_apply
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
attribute [local simp] TunnellMap.tripleContent_negTriple
attribute [local simp] TunnellMap.tripleContent_orientDirection
attribute [local simp] TunnellMap.tripleContent_primitiveDirection
attribute [local simp] TunnellMap.tripleContent_primitivePartTriple
attribute [local simp] TunnellMap.triplePolynomial_coeff_one
attribute [local simp] TunnellMap.triplePolynomial_coeff_two
attribute [local simp] TunnellMap.triplePolynomial_coeff_zero
attribute [local simp] TunnellMap.triplePolynomial_negTriple
attribute [local simp] TunnellMap.triplePolynomial_vsmul


attribute [local simp] TunnellMap.directionKey_negTriple
attribute [local simp] TunnellMap.directionKey_primitiveDirection
attribute [local simp] TunnellMap.plusVector_neg_source
attribute [local simp] TunnellMap.minusVector_neg_source
attribute [local simp] TunnellMap.plusVector_neg_target
attribute [local simp] TunnellMap.minusVector_neg_target
attribute [local simp] TunnellMap.representativeEdgeKey_neg_source
attribute [local simp] TunnellMap.representativeEdgeKey_neg_target

set_option autoImplicit true
open TunnellMap
namespace TunnellMap
theorem _root_.solution {E F₁ F₂ d : Triple} {a b : ℤ}
    (hnorm₁ : qForm F₁ = qForm E) (hnorm₂ : qForm F₂ = qForm E)
    (hd : d ≠ ⟨0, 0, 0⟩) (ha : a ≠ 0) (hb : b ≠ 0)
    (hline₁ : vadd E F₁ = vsmul a d ∨ vsub E F₁ = vsmul a d)
    (hline₂ : vadd E F₂ = vsmul b d ∨ vsub E F₂ = vsmul b d) :
    F₂ = F₁ ∨ F₂ = negTriple F₁ := by
  have haeq := endpoint_scale_equation hnorm₁ ha hline₁
  have hbeq := endpoint_scale_equation hnorm₂ hb hline₂
  have hq : qForm d ≠ 0 := ne_of_gt (qForm_pos_of_ne_zero hd)
  have hab : a = b := by
    apply mul_right_cancel₀ hq
    exact haeq.trans hbeq.symm
  subst b
  rcases hline₁ with hplus₁ | hminus₁ <;>
    rcases hline₂ with hplus₂ | hminus₂
  · left
    apply Triple.ext
    · have h₁ := congrArg Triple.x hplus₁
      have h₂ := congrArg Triple.x hplus₂
      simp [vadd, vsmul] at h₁ h₂
      linarith
    · have h₁ := congrArg Triple.y hplus₁
      have h₂ := congrArg Triple.y hplus₂
      simp [vadd, vsmul] at h₁ h₂
      linarith
    · have h₁ := congrArg Triple.z hplus₁
      have h₂ := congrArg Triple.z hplus₂
      simp [vadd, vsmul] at h₁ h₂
      linarith
  · right
    apply Triple.ext
    · have h₁ := congrArg Triple.x hplus₁
      have h₂ := congrArg Triple.x hminus₂
      simp [vadd, vsub, vsmul, negTriple] at h₁ h₂ ⊢
      linarith
    · have h₁ := congrArg Triple.y hplus₁
      have h₂ := congrArg Triple.y hminus₂
      simp [vadd, vsub, vsmul, negTriple] at h₁ h₂ ⊢
      linarith
    · have h₁ := congrArg Triple.z hplus₁
      have h₂ := congrArg Triple.z hminus₂
      simp [vadd, vsub, vsmul, negTriple] at h₁ h₂ ⊢
      linarith
  · right
    apply Triple.ext
    · have h₁ := congrArg Triple.x hminus₁
      have h₂ := congrArg Triple.x hplus₂
      simp [vadd, vsub, vsmul, negTriple] at h₁ h₂ ⊢
      linarith
    · have h₁ := congrArg Triple.y hminus₁
      have h₂ := congrArg Triple.y hplus₂
      simp [vadd, vsub, vsmul, negTriple] at h₁ h₂ ⊢
      linarith
    · have h₁ := congrArg Triple.z hminus₁
      have h₂ := congrArg Triple.z hplus₂
      simp [vadd, vsub, vsmul, negTriple] at h₁ h₂ ⊢
      linarith
  · left
    apply Triple.ext
    · have h₁ := congrArg Triple.x hminus₁
      have h₂ := congrArg Triple.x hminus₂
      simp [vsub, vsmul] at h₁ h₂
      linarith
    · have h₁ := congrArg Triple.y hminus₁
      have h₂ := congrArg Triple.y hminus₂
      simp [vsub, vsmul] at h₁ h₂
      linarith
    · have h₁ := congrArg Triple.z hminus₁
      have h₂ := congrArg Triple.z hminus₂
      simp [vsub, vsmul] at h₁ h₂
      linarith
end TunnellMap
