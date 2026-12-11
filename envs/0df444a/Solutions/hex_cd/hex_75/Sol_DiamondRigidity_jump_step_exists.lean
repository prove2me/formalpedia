-- Prove2me | solution 1 for DiamondRigidity.jump_step_exists
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-11T21:45:00.246595+00:00
-- url     : https://prove2.me/submissions/3bdf24c5-73f1-4458-9332-1e6b828f406e

import Definitions.hex_ef.hex_7e.Def_DiamondRigidityCore_9H5T6T
import Theorems.hex_82.hex_07.Thm_DiamondRigidity_Poset_lt_irrefl
import Theorems.hex_54.hex_b8.Thm_DiamondRigidity_Poset_lt_trans
import Theorems.hex_ca.hex_02.Thm_DiamondRigidity_gridLt_setCoord
import Theorems.hex_9b.hex_30.Thm_DiamondRigidity_jump_step_from_crossing
import Theorems.hex_09.hex_dc.Thm_DiamondRigidity_not_incomp_below_of_bot_mem
import Theorems.hex_b8.hex_0a.Thm_DiamondRigidity_setCoord_ne
import Theorems.hex_a6.hex_b9.Thm_DiamondRigidity_setCoord_self

open DiamondRigidity DiamondRigidity.Poset

theorem solution {n : Nat} {dims : Fin n → Nat}
    {F : GridPt n → Prop} (hFdec : ∀ x, Decidable (F x))
    (hsat : DiamondSaturated (gridPoset n) (InGrid dims) F)
    (h0F : F (gridZero n)) (hdims : ∀ j, 0 < dims j)
    (i : Fin n) (r : Nat) (hr1 : 1 ≤ r) (hr2 : r < dims i) :
    ∃ u : GridPt n, F u ∧ F (setCoord u i r) ∧ u i < r := by
  let e_ir := setCoord (gridZero n) i r
  have he_in : InGrid dims e_ir := by
    intro j
    simp only [e_ir, setCoord, gridZero]
    split
    · next h =>
      have hj : j = i := Fin.ext h
      subst hj; exact hr2
    · exact hdims j
  cases hFdec e_ir with
  | isTrue heF =>
    exact ⟨gridZero n, h0F, heF, by simp [gridZero]; omega⟩
  | isFalse he_notF =>
    -- e_ir ∉ F: every element of F below e_ir lies on the i-axis (a total chain!),
    -- so e_ir cannot be the top of a diamond, nor the bottom (since 0 ∈ F)!
    -- Hence e_ir is a middle element of some diamond a < {e_ir, b} < d with d ∈ F!
    rcases hsat.2.2 e_ir he_in he_notF with ⟨a, b, c, d, ha, hb, hc, hd, hdiam⟩
    have h0min : ∀ x, InGrid dims x → gridLe (gridZero n) x := fun _ _ _ => Nat.zero_le _
    have hne_a : a ≠ e_ir := by
      intro haeq
      have hb_ne : b ≠ e_ir := fun h => (gridPoset n).lt_irrefl (haeq ▸ h ▸ hdiam.1)
      have hc_ne : c ≠ e_ir := fun h => (gridPoset n).lt_irrefl (haeq ▸ h ▸ hdiam.2.1)
      have hd_ne : d ≠ e_ir := fun h =>
        (gridPoset n).lt_irrefl ((gridPoset n).lt_trans (haeq ▸ hdiam.1) (h ▸ hdiam.2.2.1))
      exact not_incomp_below_of_bot_mem (gridPoset n) hsat.1 h0min h0F hsat.2.1
        (hb.resolve_right hb_ne) (hc.resolve_right hc_ne) (hd.resolve_right hd_ne)
        hdiam.2.2.1 hdiam.2.2.2.1 hdiam.2.2.2.2
    have hne_d : d ≠ e_ir := by
      intro hdeq; subst hdeq
      -- Both b < e_ir and c < e_ir are zero on all coordinates j ≠ i, hence comparable!
      apply hdiam.2.2.2.2.1
      by_cases hbi : b i ≤ c i
      · intro j
        by_cases hj : j.val = i.val
        · have hj' : j = i := Fin.ext hj; subst hj'; exact hbi
        · have hbj : b j ≤ setCoord (gridZero n) i r j := hdiam.2.2.1.1 j
          rw [setCoord_ne (gridZero n) i r hj] at hbj
          simp only [gridZero] at hbj
          omega
      · exfalso
        apply hdiam.2.2.2.2.2
        intro j
        by_cases hj : j.val = i.val
        · have hj' : j = i := Fin.ext hj; subst hj'; omega
        · have hcj : c j ≤ setCoord (gridZero n) i r j := hdiam.2.2.2.1.1 j
          rw [setCoord_ne (gridZero n) i r hj] at hcj
          simp only [gridZero] at hcj
          omega
    have hdF : F d := hd.resolve_right hne_d
    -- Since e_ir is either b or c, we have e_ir < d!
    have he_lt_d : (gridPoset n).lt e_ir d := by
      rcases hb with hbF | hbeq
      · rcases hc with hcF | hceq
        · exact False.elim (hsat.2.1 a b c d (ha.resolve_right hne_a) hbF hcF hdF hdiam)
        · rw [hceq] at hdiam; exact hdiam.2.2.2.1
      · rw [hbeq] at hdiam; exact hdiam.2.2.1
    have h0_lt_d : (gridPoset n).lt (gridZero n) d :=
      (gridPoset n).lt_trans (gridLt_setCoord (gridZero n) i (by simp [gridZero]; omega)) he_lt_d
    have hdi : r ≤ d i := by
      have h : setCoord (gridZero n) i r i ≤ d i := he_lt_d.1 i
      rw [setCoord_self] at h
      exact h
    exact jump_step_from_crossing hFdec hsat h0F i r hr2
      (sumFin n (fun j => dims j - 1)) (gridZero n) d h0F hdF h0_lt_d
      (by simp [gridZero]; exact hr1) hdi (Nat.le_add_left _ _)
