-- Prove2me | solution 1 for GroundTheory.PAdicHodge.TeichLift.step_estimate
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-12-03T14:56:22.158561+00:00
-- url     : https://prove2.me/submissions/df021e67-84e4-4037-bb09-7e132b7bd55f

import Mathlib
import Definitions.hex_3e.hex_58.Def_GroundTheory_PAdicHodge_ExistsIsRootForallNormPowMulLe
import Definitions.hex_0f.hex_ff.Def_GroundTheory_PAdicHodge_ExtRobbaPointDiv
import Definitions.hex_b2.hex_c9.Def_GroundTheory_PAdicHodge_ExtRobbaUnits
import Definitions.hex_0e.hex_c2.Def_GroundTheory_PAdicHodge_ExtRobbaRoot
import Theorems.hex_85.hex_56.Thm_GroundTheory_PAdicHodge_TeichLift_norm_sum_sharp_sub_le
import Theorems.hex_cb.hex_c3.Thm_GroundTheory_PAdicHodge_TeichLift_tay_zero
import Theorems.hex_cf.hex_c0.Thm_GroundTheory_PAdicHodge_TeichLift_tay_succ
import Theorems.hex_06.hex_b1.Thm_GroundTheory_PAdicHodge_TeichLift_taylor_eq
import Theorems.hex_d8.hex_c8.Thm_GroundTheory_PAdicHodge_TeichLift_extNorm_next_le
import Theorems.hex_3f.hex_3f.Thm_GroundTheory_PAdicHodge_TeichLift_exists_nondeg
import Theorems.hex_fa.hex_b3.Thm_P2M_GroundTheory_PAdicHodge_TeichLift_ptEval__Ext_movePt_9dc736f8e6bb
import Theorems.hex_35.hex_ee.Thm_GroundTheory_PAdicHodge_TeichLift_norm_ptE_sub_sharp_red_le
import Theorems.hex_37.hex_12.Thm_GroundTheory_PAdicHodge_TeichLift_norm_finset_sum_le_ultra
import Theorems.hex_62.hex_ab.Thm_GroundTheory_PAdicHodge_Robba_coeff_single
import Theorems.hex_c4.hex_28.Thm_GroundTheory_PAdicHodge_Robba_single_zero_one
import Theorems.hex_cb.hex_b1.Thm_GroundTheory_PAdicHodge_TeichLift_coe_ptElt
import Theorems.hex_f1.hex_68.Thm_GroundTheory_PAdicHodge_TeichLift_coeff_ofCoeff
import Theorems.hex_cc.hex_81.Thm_GroundTheory_PAdicHodge_TeichLift_coeff_zero_elem
import Theorems.hex_06.hex_ca.Thm_GroundTheory_PAdicHodge_TeichLift_norm_ptEval_le
import Theorems.hex_d0.hex_93.Thm_GroundTheory_PAdicHodge_exists_isRoot_forall_norm_pow_mul_le
import Theorems.hex_8a.hex_9e.Thm_P2M_GroundTheory_PAdicHodge_TeichLift_coeff___mul_zero_c24e500c7aa0
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GroundTheory.PAdicHodge.Robba.coeff_single
attribute [local simp] GroundTheory.PAdicHodge.Robba.single_zero_one
attribute [local simp] GroundTheory.PAdicHodge.TeichLift.coe_ptElt
attribute [local simp] GroundTheory.PAdicHodge.TeichLift.coeff_ofCoeff
attribute [local simp] GroundTheory.PAdicHodge.TeichLift.coeff_zero_elem
attribute [local simp] P2M_GroundTheory_PAdicHodge_TeichLift_coeff___mul_zero_c24e500c7aa0



set_option autoImplicit false
set_option maxSynthPendingDepth 1
noncomputable section
set_option linter.unusedSectionVars false
open GroundTheory GroundTheory.PAdicHodge
open GroundTheory.PAdicHodge.TeichLift
open Laurent Filter Topology UniformSpace
variable {p : ℕ} [hp : Fact p.Prime] {L : Type*} [NontriviallyNormedField L] [IsUltrametricDist L]
  [CharP L p] [PerfectRing L p] {Γ : Type*} [CommRing Γ] (T : TeichLift p L Γ)
variable {ξ : T.int} (hξ : T.IsPrimOne ξ)
variable [IsAlgClosed L] {ρ0 : Set.Ioo (0 : ℝ) 1} (hr : T.ptRad ξ < ρ0)
namespace GroundTheory.PAdicHodge.TeichLift
theorem _root_.solution {x : T.RobbaExt ρ0} (hx : x ≠ 0) (hε0 : T.ptEval hξ hr.le x ≠ 0)
    (hεN : ‖T.ptEval hξ hr.le x‖ < T.extNorm ρ0 (T.ptRadIoc hξ hr.le) x) :
    ∃ (s : L) (hs : ‖s‖ < T.ptRad ξ) (J : ℕ), 1 ≤ J ∧ (J : ℤ) ≤ T.mult x (T.ptRad ξ) ∧
      (‖s‖ / T.ptRad ξ) ^ J ≤
        ‖T.ptEval hξ hr.le x‖ / T.extNorm ρ0 (T.ptRadIoc hξ hr.le) x ∧
      ‖T.ptEval (T.isPrimOne_movePt hξ hs) ((T.ptRad_movePt hξ hs).trans_le hr.le) x‖ ≤
        ‖T.ptEval hξ hr.le x‖ * max (T.ptRad ξ) (‖s‖ / T.ptRad ξ) := by
  classical
  obtain ⟨J, hJm, hpos, hstrict, hJeq⟩ := T.exists_nondeg (hξ := hξ) hr hx
  set r := T.ptRad ξ with hrdef
  have hr0 : 0 < r := T.ptRad_pos' hξ
  have hr1 : r < 1 := T.ptRad_lt_one' hξ
  set ε := ‖T.ptEval hξ hr.le x‖ with hεdef
  set N := T.extNorm ρ0 (T.ptRadIoc hξ hr.le) x with hNdef
  have hεpos : 0 < ε := norm_pos_iff.2 hε0
  have hNpos : 0 < N := hεpos.trans hεN
  set D := fun j => T.divStep hξ hr.le (T.tay hξ hr.le x j)
  set b : ℕ → L := fun j => (D j).z * T.red (D j).V with hbdef
  have hnb : ∀ j, ‖b j‖ = ‖T.ptEval hξ hr.le (T.tay hξ hr.le x j)‖ := fun j => by
    simp only [hbdef, norm_mul, (D j).hred, mul_one, (D j).hz]
  have hJ1 : 1 ≤ J := by
    by_contra h
    push_neg at h
    have hJ0 : J = 0 := by omega
    rw [hJ0, tay_zero] at hJeq
    have hεN' : ε = N := hJeq
    linarith
  have hb0 : ‖b 0‖ = ε := by rw [hnb, tay_zero]
  have hbJ : r ^ J * ‖b J‖ = N := by rw [hnb, hJeq]; exact (hpos J le_rfl).2

  set g : Polynomial L := ∑ j ∈ Finset.range (J + 1), Polynomial.C (b j) * Polynomial.X ^ j
    with hgdef
  have hcoeff : ∀ k, g.coeff k = if k < J + 1 then b k else 0 := fun k => by
    rw [hgdef, Polynomial.finset_sum_coeff]
    simp only [Polynomial.coeff_C_mul_X_pow]
    rw [Finset.sum_ite_eq (Finset.range (J + 1)) k (fun j => b j)]
    simp [Finset.mem_range]
  have hbJne : b J ≠ 0 := by
    intro h0; rw [h0, norm_zero, mul_zero] at hbJ; exact hNpos.ne hbJ
  have hdeg : g.natDegree = J := by
    refine Polynomial.natDegree_eq_of_le_of_coeff_ne_zero ?_ (by rw [hcoeff, if_pos (by omega)]; exact hbJne)
    refine Polynomial.natDegree_sum_le_of_forall_le _ _ fun j hj => ?_
    refine (Polynomial.natDegree_C_mul_X_pow_le _ _).trans ?_
    have := Finset.mem_range.1 hj; omega
  have hg0 : g.coeff 0 ≠ 0 := by
    rw [hcoeff, if_pos (by omega)]; intro h0; rw [h0, norm_zero] at hb0; exact hεpos.ne hb0
  obtain ⟨s, hroot, hsj⟩ := exists_isRoot_forall_norm_pow_mul_le (by omega : 0 < g.natDegree) hg0
  have hsj' : ∀ j ≤ J, ‖s‖ ^ j * ‖b j‖ ≤ ε := fun j hj => by
    have := hsj j
    rwa [hcoeff, if_pos (by omega), hcoeff, if_pos (by omega), hb0] at this
  have hratio : (‖s‖ / r) ^ J ≤ ε / N := by
    have := hsj' J le_rfl
    rw [div_pow, div_le_div_iff₀ (pow_pos hr0 J) hNpos, ← hbJ]
    nlinarith [pow_pos hr0 J, norm_nonneg (b J)]
  have hεN1 : ε / N < 1 := (div_lt_one hNpos).2 hεN
  have hsr : ‖s‖ / r < 1 := by
    by_contra h
    push_neg at h
    have := one_le_pow₀ (n := J) h
    linarith
  have hs : ‖s‖ < r := by rwa [div_lt_one hr0] at hsr
  refine ⟨s, hs, J, hJ1, hJm, hratio, ?_⟩

  set hη := T.isPrimOne_movePt hξ hs
  have hrη : T.ptRad (T.movePt hξ hs) ≤ ρ0 := (T.ptRad_movePt hξ hs).trans_le hr.le
  have hrad : T.ptRad (T.movePt hξ hs) = r := T.ptRad_movePt hξ hs
  set θ := T.ptEval hη hrη
  have hθξ : θ (T.ξExt ξ ρ0) = T.ptSharp hη s := T.ptEval_ξExt_movePt hξ hs hrη
  have hlift : ∀ j, θ (T.liftExt ρ0 (D j).z (D j).hV) =
      T.ptSharp hη ((D j).z) * T.ptE hη (D j).V := fun j => T.ptEval_liftExt hη hrη _ _
  have hexp := congrArg θ (T.taylor_eq hξ hr.le x J)
  rw [map_add, map_sum] at hexp
  simp only [map_mul, map_pow, hθξ, hlift] at hexp

  set a : ℕ → L := fun j => s ^ j * b j
  have ha : ∀ j ∈ Finset.range (J + 1), ‖a j‖ ≤ ε := fun j hj => by
    simp only [a, norm_mul, norm_pow]; exact hsj' j (by have := Finset.mem_range.1 hj; omega)
  have hsum0 : ∑ j ∈ Finset.range (J + 1), a j = 0 := by
    have := hroot
    rw [Polynomial.IsRoot, hgdef, Polynomial.eval_finset_sum] at this
    simp only [Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_pow, Polynomial.eval_X] at this
    rw [← this]
    refine Finset.sum_congr rfl fun j _ => ?_
    simp only [a]; ring
  have hA : ‖∑ j ∈ Finset.range (J + 1), T.ptSharp hη (a j)‖ ≤ r * ε := by
    have := T.norm_sum_sharp_sub_le hη (Finset.range (J + 1)) a hεpos.le ha
    rwa [hsum0, map_zero, sub_zero, hrad] at this
  have hB : ‖∑ j ∈ Finset.range (J + 1), T.ptSharp hη s ^ j *
      (T.ptSharp hη ((D j).z) * (T.ptE hη (D j).V - T.ptSharp hη (T.red (D j).V)))‖ ≤ r * ε := by
    refine norm_finset_sum_le_ultra _ _ (by positivity) fun j hj => ?_
    rw [norm_mul, norm_mul, norm_pow, norm_ptSharp, norm_ptSharp]
    have h1 := T.norm_ptE_sub_sharp_red_le hη (D j).hV
    rw [hrad] at h1
    have h2 : ‖s‖ ^ j * ‖(D j).z‖ ≤ ε := by
      have := ha j hj
      simp only [a, b, norm_mul, norm_pow, (D j).hred, mul_one] at this
      exact this
    calc ‖s‖ ^ j * (‖(D j).z‖ * ‖T.ptE hη (D j).V - T.ptSharp hη (T.red (D j).V)‖)
        = (‖s‖ ^ j * ‖(D j).z‖) * ‖T.ptE hη (D j).V - T.ptSharp hη (T.red (D j).V)‖ := by ring
      _ ≤ ε * r := mul_le_mul h2 h1 (norm_nonneg _) hεpos.le
      _ = r * ε := mul_comm _ _
  have hIoc : T.ptRadIoc hη hrη = T.ptRadIoc hξ hr.le := Subtype.ext hrad
  have hC : ‖T.ptSharp hη s ^ (J + 1) * θ (T.tay hξ hr.le x (J + 1))‖ ≤ ε * (‖s‖ / r) := by
    rw [norm_mul, norm_pow, norm_ptSharp]
    have h1 : ‖θ (T.tay hξ hr.le x (J + 1))‖ ≤
        T.extNorm ρ0 (T.ptRadIoc hξ hr.le) (T.tay hξ hr.le x (J + 1)) := by
      have := T.norm_ptEval_le hη hrη (T.tay hξ hr.le x (J + 1))
      rwa [hIoc] at this
    have h2 : r ^ (J + 1) * T.extNorm ρ0 (T.ptRadIoc hξ hr.le) (T.tay hξ hr.le x (J + 1)) ≤ N := by
      have := T.extNorm_next_le (hξ := hξ) (hr := hr.le) (T.tay hξ hr.le x J)
      rw [← tay_succ] at this
      rw [pow_succ, ← (hpos J le_rfl).2]
      nlinarith [pow_pos hr0 J]
    have h3 : ‖s‖ ^ (J + 1) * T.extNorm ρ0 (T.ptRadIoc hξ hr.le) (T.tay hξ hr.le x (J + 1)) ≤
        (‖s‖ / r) ^ (J + 1) * N := by
      rw [div_pow, div_mul_eq_mul_div, le_div_iff₀ (pow_pos hr0 _)]
      nlinarith [pow_nonneg (norm_nonneg s) (J + 1)]
    calc ‖s‖ ^ (J + 1) * ‖θ (T.tay hξ hr.le x (J + 1))‖
        ≤ ‖s‖ ^ (J + 1) * T.extNorm ρ0 (T.ptRadIoc hξ hr.le) (T.tay hξ hr.le x (J + 1)) :=
          mul_le_mul_of_nonneg_left h1 (by positivity)
      _ ≤ (‖s‖ / r) ^ (J + 1) * N := h3
      _ = (‖s‖ / r) * ((‖s‖ / r) ^ J * N) := by ring
      _ ≤ (‖s‖ / r) * ((ε / N) * N) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hratio hNpos.le) (by positivity)
      _ = ε * (‖s‖ / r) := by field_simp

  have hsplit : θ x = ∑ j ∈ Finset.range (J + 1), T.ptSharp hη (a j) +
      ∑ j ∈ Finset.range (J + 1), T.ptSharp hη s ^ j *
        (T.ptSharp hη ((D j).z) * (T.ptE hη (D j).V - T.ptSharp hη (T.red (D j).V))) +
      T.ptSharp hη s ^ (J + 1) * θ (T.tay hξ hr.le x (J + 1)) := by
    rw [hexp, ← Finset.sum_add_distrib]
    congr 1
    refine Finset.sum_congr rfl fun j _ => ?_
    have hl := hlift j
    simp only [D] at hl
    rw [hl]
    simp only [a, b, D, map_mul, map_pow]
    ring
  rw [hsplit]
  refine (IsUltrametricDist.norm_add_le_max _ _).trans (max_le ?_ ?_)
  · refine (IsUltrametricDist.norm_add_le_max _ _).trans (max_le ?_ ?_)
    · exact hA.trans (by rw [mul_comm]; exact mul_le_mul_of_nonneg_left (le_max_left _ _) hεpos.le)
    · exact hB.trans (by rw [mul_comm]; exact mul_le_mul_of_nonneg_left (le_max_left _ _) hεpos.le)
  · exact hC.trans (mul_le_mul_of_nonneg_left (le_max_right _ _) hεpos.le)
end GroundTheory.PAdicHodge.TeichLift
