-- Prove2me | solution 1 for NevoPeevaHallEngine.hallContrib_meet_join_le
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-11T03:57:43.076241+00:00
-- url     : https://prove2.me/submissions/49d43d8b-bb17-4fbb-a0ee-6afb010f3809

import Definitions.hex_61.hex_fa.Def_NevoPeevaHallEngine_8Y9A8P
import Theorems.hex_1a.hex_9a.Thm_NevoPeevaHallEngine_indepJoin_isIndep
import Theorems.hex_08.hex_c6.Thm_NevoPeevaHallEngine_indepMeet_isIndep
import Theorems.hex_d0.hex_01.Thm_NevoPeevaHallEngine_indep_disjoint_neighbor
import Theorems.hex_36.hex_f9.Thm_NevoPeevaHallEngine_neighbor_eq_false_iff
import Theorems.hex_e3.hex_12.Thm_NevoPeevaHallEngine_neighbor_eq_true_iff

open NevoPeevaHallEngine

theorem solution {n : Nat} (G : SimpleGraph n) (a : Fin n → Nat)
    (X Y : Fin n → Bool) (hX : IsIndep G X) (hY : IsIndep G Y) (v : Fin n) :
    hallContrib G a (indepMeet X Y) v + hallContrib G a (indepJoin G X Y) v ≤
      hallContrib G a X v + hallContrib G a Y v := by
  have hM_indep := indepMeet_isIndep G X Y hX
  have hJ_indep := indepJoin_isIndep G X Y hX hY
  have hNM_sub_NX : neighbor G (indepMeet X Y) v = true → neighbor G X v = true := by
    intro h
    obtain ⟨u, huM, hadj⟩ := (neighbor_eq_true_iff G _ v).mp h
    simp only [indepMeet, Bool.and_eq_true] at huM
    exact (neighbor_eq_true_iff G X v).mpr ⟨u, huM.1, hadj⟩
  have hNM_sub_NY : neighbor G (indepMeet X Y) v = true → neighbor G Y v = true := by
    intro h
    obtain ⟨u, huM, hadj⟩ := (neighbor_eq_true_iff G _ v).mp h
    simp only [indepMeet, Bool.and_eq_true] at huM
    exact (neighbor_eq_true_iff G Y v).mpr ⟨u, huM.2, hadj⟩
  have hNJ_sub : neighbor G (indepJoin G X Y) v = true →
      neighbor G X v = true ∨ neighbor G Y v = true := by
    intro h
    obtain ⟨u, huJ, hadj⟩ := (neighbor_eq_true_iff G _ v).mp h
    simp only [indepJoin, Bool.or_eq_true, Bool.and_eq_true] at huJ
    rcases huJ with ⟨huX, _⟩ | ⟨huY, _⟩
    · exact Or.inl ((neighbor_eq_true_iff G X v).mpr ⟨u, huX, hadj⟩)
    · exact Or.inr ((neighbor_eq_true_iff G Y v).mpr ⟨u, huY, hadj⟩)
  have hNJ_false_of_X_NY : X v = true → neighbor G Y v = true → neighbor G (indepJoin G X Y) v = false := by
    intro hXv _
    rw [neighbor_eq_false_iff]
    intro u huJ
    simp only [indepJoin, Bool.or_eq_true, Bool.and_eq_true, Bool.not_eq_true'] at huJ
    rcases huJ with ⟨huX, _⟩ | ⟨_, huNX⟩
    · exact hX u v huX hXv
    · have := (neighbor_eq_false_iff G X u).mp huNX v hXv
      rw [G.symm] at this; exact this
  have hNJ_false_of_Y_NX : Y v = true → neighbor G X v = true → neighbor G (indepJoin G X Y) v = false := by
    intro hYv _
    rw [neighbor_eq_false_iff]
    intro u huJ
    simp only [indepJoin, Bool.or_eq_true, Bool.and_eq_true, Bool.not_eq_true'] at huJ
    rcases huJ with ⟨_, huNY⟩ | ⟨huY, _⟩
    · have := (neighbor_eq_false_iff G Y u).mp huNY v hYv
      rw [G.symm] at this; exact this
    · exact hY u v huY hYv
  unfold hallContrib
  cases hXv : X v <;> cases hYv : Y v
  · have hMv : indepMeet X Y v = false := by simp [indepMeet, hXv, hYv]
    have hJv : indepJoin G X Y v = false := by simp [indepJoin, hXv, hYv]
    rw [hMv, hJv]
    cases hNM : neighbor G (indepMeet X Y) v <;> cases hNJ : neighbor G (indepJoin G X Y) v
    · cases neighbor G X v <;> cases neighbor G Y v <;> simp <;> omega
    · rcases hNJ_sub hNJ with h1 | h2
      · rw [h1]; cases neighbor G Y v <;> simp <;> omega
      · rw [h2]; cases neighbor G X v <;> simp <;> omega
    · rw [hNM_sub_NX hNM, hNM_sub_NY hNM]; simp; omega
    · rw [hNM_sub_NX hNM, hNM_sub_NY hNM]; simp
  · have hMv : indepMeet X Y v = false := by simp [indepMeet, hXv, hYv]
    have hNY : neighbor G Y v = false := indep_disjoint_neighbor G Y hY v hYv
    have hNM : neighbor G (indepMeet X Y) v = false := by
      cases h : neighbor G (indepMeet X Y) v with
      | false => rfl
      | true => rw [hNM_sub_NY h] at hNY; cases hNY
    rw [hMv, hNM, hNY]
    cases hNX : neighbor G X v with
    | false =>
        have hJv : indepJoin G X Y v = true := by simp [indepJoin, hXv, hYv, hNX]
        have hNJ : neighbor G (indepJoin G X Y) v = false := indep_disjoint_neighbor G _ hJ_indep v hJv
        rw [hJv, hNJ]; simp
    | true =>
        have hJv : indepJoin G X Y v = false := by simp [indepJoin, hXv, hYv, hNX]
        have hNJ : neighbor G (indepJoin G X Y) v = false := hNJ_false_of_Y_NX hYv hNX
        rw [hJv, hNJ]; simp; omega
  · have hMv : indepMeet X Y v = false := by simp [indepMeet, hXv, hYv]
    have hNX : neighbor G X v = false := indep_disjoint_neighbor G X hX v hXv
    have hNM : neighbor G (indepMeet X Y) v = false := by
      cases h : neighbor G (indepMeet X Y) v with
      | false => rfl
      | true => rw [hNM_sub_NX h] at hNX; cases hNX
    rw [hMv, hNM, hNX]
    cases hNY : neighbor G Y v with
    | false =>
        have hJv : indepJoin G X Y v = true := by simp [indepJoin, hXv, hYv, hNY]
        have hNJ : neighbor G (indepJoin G X Y) v = false := indep_disjoint_neighbor G _ hJ_indep v hJv
        rw [hJv, hNJ]; simp
    | true =>
        have hJv : indepJoin G X Y v = false := by simp [indepJoin, hXv, hYv, hNY]
        have hNJ : neighbor G (indepJoin G X Y) v = false := hNJ_false_of_X_NY hXv hNY
        rw [hJv, hNJ]; simp; omega
  · have hNX : neighbor G X v = false := indep_disjoint_neighbor G X hX v hXv
    have hNY : neighbor G Y v = false := indep_disjoint_neighbor G Y hY v hYv
    have hMv : indepMeet X Y v = true := by simp [indepMeet, hXv, hYv]
    have hJv : indepJoin G X Y v = true := by simp [indepJoin, hXv, hYv, hNX, hNY]
    have hNM : neighbor G (indepMeet X Y) v = false := indep_disjoint_neighbor G _ hM_indep v hMv
    have hNJ : neighbor G (indepJoin G X Y) v = false := indep_disjoint_neighbor G _ hJ_indep v hJv
    rw [hNX, hNY, hMv, hJv, hNM, hNJ]; simp
