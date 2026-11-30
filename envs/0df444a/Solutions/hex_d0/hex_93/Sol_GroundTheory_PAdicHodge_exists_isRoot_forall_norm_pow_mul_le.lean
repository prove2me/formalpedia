-- Prove2me | solution 1 for GroundTheory.PAdicHodge.exists_isRoot_forall_norm_pow_mul_le
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-28T02:25:18.227898+00:00
-- url     : https://prove2.me/submissions/7aaa4e01-7e2c-406a-8fa7-44c95fd54993

import Mathlib
import Definitions.hex_d7.hex_e6.Def_GroundTheory_PAdicHodge_ExtRobbaRootPoly
import Definitions.hex_62.hex_bb.Def_GroundTheory_PAdicHodge_ExtRobbaUntilt
import Definitions.hex_ec.hex_c7.Def_GroundTheory_PAdicHodge_ExtRobbaNewton
import Definitions.hex_3e.hex_58.Def_GroundTheory_PAdicHodge_ExistsIsRootForallNormPowMulLe
import Theorems.hex_62.hex_ab.Thm_GroundTheory_PAdicHodge_Robba_coeff_single
import Theorems.hex_c4.hex_28.Thm_GroundTheory_PAdicHodge_Robba_single_zero_one
import Theorems.hex_cb.hex_b1.Thm_GroundTheory_PAdicHodge_TeichLift_coe_ptElt
import Theorems.hex_f1.hex_68.Thm_GroundTheory_PAdicHodge_TeichLift_coeff_ofCoeff
import Theorems.hex_cc.hex_81.Thm_GroundTheory_PAdicHodge_TeichLift_coeff_zero_elem
import Theorems.hex_c7.hex_a7.Thm_GroundTheory_PAdicHodge_nnnorm_multiset_sum_le_of_forall
import Theorems.hex_8a.hex_9e.Thm_P2M_GroundTheory_PAdicHodge_TeichLift_coeff___mul_zero_c24e500c7aa0
import Theorems.hex_90.hex_31.Thm_P2M_GroundTheory_PAdicHodge_nnnorm_multiset_prod__9d0606de866e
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
open Polynomial
variable {F : Type*} [NontriviallyNormedField F] [IsUltrametricDist F] [IsAlgClosed F]
namespace GroundTheory.PAdicHodge
theorem _root_.solution {g : F[X]} (hd : 0 < g.natDegree)
    (h0 : g.coeff 0 ≠ 0) :
    ∃ s : F, g.IsRoot s ∧ ∀ j, ‖s‖ ^ j * ‖g.coeff j‖ ≤ ‖g.coeff 0‖ := by
  classical
  have hsplit : g.Splits := IsAlgClosed.splits g
  have hcard : Multiset.card g.roots = g.natDegree := splits_iff_card_roots.1 hsplit
  have hg0 : g ≠ 0 := by rintro rfl; exact h0 (by simp)
  set S := g.roots with hS
  set d := g.natDegree
  have hSne : S ≠ 0 := by
    intro h; rw [h, Multiset.card_zero] at hcard; omega
  obtain ⟨s0, hs0S⟩ := Multiset.exists_mem_of_ne_zero hSne
  obtain ⟨s, hsS, hsmin⟩ := S.toFinset.exists_min_image (fun t => ‖t‖₊)
    ⟨s0, Multiset.mem_toFinset.2 hs0S⟩
  have hsS' : s ∈ S := Multiset.mem_toFinset.1 hsS
  refine ⟨s, (mem_roots hg0).1 hsS', fun j => ?_⟩
  rcases Nat.eq_zero_or_pos j with rfl | hj
  · simp
  by_cases hjd : j ≤ d
  swap
  · rw [coeff_eq_zero_of_natDegree_lt (by omega), norm_zero, mul_zero]; exact norm_nonneg _
  have hs0 : s ≠ 0 := by
    rintro rfl
    exact h0 (by rw [coeff_zero_eq_eval_zero]; exact (mem_roots hg0).1 hsS')
  have hspos : 0 < ‖s‖₊ := nnnorm_pos.2 hs0
  have hg : C g.leadingCoeff * (S.map fun a => X - C a).prod = g :=
    C_leadingCoeff_mul_prod_multiset_X_sub_C hcard
  have hc0 : ‖g.coeff 0‖₊ = ‖g.leadingCoeff‖₊ * (S.map fun a => ‖a‖₊).prod := by
    rw [coeff_zero_eq_eval_zero]
    conv_lhs => rw [← hg]
    rw [eval_mul, eval_C, eval_multiset_prod, Multiset.map_map, nnnorm_mul]
    congr 1
    rw [nnnorm_multiset_prod', Multiset.map_map]
    congr 1
    refine Multiset.map_congr rfl fun a _ => ?_
    simp
  have hcj := coeff_eq_esymm_roots_of_splits hsplit hjd
  have hkey : ∀ T ∈ Multiset.powersetCard (d - j) S,
      ‖T.prod‖₊ ≤ (S.map fun a => ‖a‖₊).prod / ‖s‖₊ ^ j := by
    intro T hT
    obtain ⟨hTS, hTc⟩ := Multiset.mem_powersetCard.1 hT
    rw [le_div_iff₀ (pow_pos hspos j), nnnorm_multiset_prod']
    have hsplitS : S = T + (S - T) := (add_tsub_cancel_of_le hTS).symm
    have hcardST : Multiset.card (S - T) = j := by
      have := Multiset.card_add T (S - T)
      rw [← hsplitS, hcard, hTc] at this; omega
    have hpow : ‖s‖₊ ^ j ≤ ((S - T).map fun a => ‖a‖₊).prod := by
      rw [← hcardST, ← Multiset.card_map (fun a => ‖a‖₊)]
      refine Multiset.pow_card_le_prod fun x hx => ?_
      obtain ⟨a, ha, rfl⟩ := Multiset.mem_map.1 hx
      exact hsmin a (Multiset.mem_toFinset.2 (Multiset.mem_of_le (tsub_le_self) ha))
    calc (T.map fun a => ‖a‖₊).prod * ‖s‖₊ ^ j ≤ (T.map fun a => ‖a‖₊).prod *
          ((S - T).map fun a => ‖a‖₊).prod :=
          mul_le_mul_of_nonneg_left hpow (by positivity)
      _ = (S.map fun a => ‖a‖₊).prod := by
          rw [← Multiset.prod_add, ← Multiset.map_add, ← hsplitS]
  have hesymm : ‖S.esymm (d - j)‖₊ ≤ (S.map fun a => ‖a‖₊).prod / ‖s‖₊ ^ j := by
    rw [Multiset.esymm]
    refine nnnorm_multiset_sum_le_of_forall fun x hx => ?_
    obtain ⟨T, hT, rfl⟩ := Multiset.mem_map.1 hx
    exact hkey T hT
  have hcj' : ‖g.coeff j‖₊ ≤ ‖g.leadingCoeff‖₊ * ((S.map fun a => ‖a‖₊).prod / ‖s‖₊ ^ j) := by
    rw [hcj, nnnorm_mul, nnnorm_mul, nnnorm_pow, nnnorm_neg, nnnorm_one, one_pow, mul_one]
    exact mul_le_mul_of_nonneg_left hesymm (by positivity)
  have final : ‖s‖₊ ^ j * ‖g.coeff j‖₊ ≤ ‖g.coeff 0‖₊ := by
    rw [hc0]
    calc ‖s‖₊ ^ j * ‖g.coeff j‖₊
        ≤ ‖s‖₊ ^ j * (‖g.leadingCoeff‖₊ * ((S.map fun a => ‖a‖₊).prod / ‖s‖₊ ^ j)) :=
          mul_le_mul_of_nonneg_left hcj' (by positivity)
      _ = ‖g.leadingCoeff‖₊ * (S.map fun a => ‖a‖₊).prod := by
          field_simp
  exact_mod_cast final
end GroundTheory.PAdicHodge
