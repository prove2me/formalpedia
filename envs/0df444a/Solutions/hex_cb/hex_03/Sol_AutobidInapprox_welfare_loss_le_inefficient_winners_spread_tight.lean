-- Prove2me | solution 1 for AutobidInapprox.welfare_loss_le_inefficient_winners_spread_tight
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-19T12:37:35.110214+00:00
-- url     : https://prove2.me/submissions/75c351b6-2b1f-469e-be07-a37d9d6b18d9

import Mathlib
import Definitions.hex_20.hex_f4.Def_AutobidInapprox_Objectives

noncomputable section
open Classical
open AutobidInapprox

theorem solution (M κ : ℝ) (hκ1 : 1 ≤ κ) (hκM : κ ≤ M) :
    ∃ (I : Instance (Fin 2) (Fin 2)) (m : Fin 2 → ℝ) (x : Fin 2 → Fin 2 → ℝ),
      I.M = M ∧ I.Valid ∧ I.NoReserve ∧ I.IsEquilibrium m x ∧ (∀ i i', m i ≤ κ * m i') ∧
      I.welfare x = 1 ∧ I.optAllocWelfare = 2 - 1 / κ ∧
      κ * (I.optAllocWelfare - I.welfare x) =
        (κ - 1) * ∑ i, (if ∃ j, 0 < x i j ∧
            I.val i j < Finset.univ.sup' Finset.univ_nonempty (fun i' => I.val i' j)
          then ∑ j, x i j * I.val i j else 0) := by
  have hM : 1 ≤ κ := hκ1
  have hM1 : 1 ≤ M := le_trans hκ1 hκM
  have hκ0 : 0 < κ := by linarith
  have ha0 : 0 < 1 / κ := by positivity
  have ha1 : 1 / κ ≤ 1 := by rw [div_le_one hκ0]; exact hM
  have hκa : κ * (1 / κ) = 1 := by field_simp
  have hi0 : 0 < κ⁻¹ := by positivity
  have hi1 : κ⁻¹ ≤ 1 := inv_le_one_of_one_le₀ hM
  have hκi : κ * κ⁻¹ = 1 := mul_inv_cancel₀ hκ0.ne'
  let I : Instance (Fin 2) (Fin 2) :=
    { val := ![![1 / κ, 1 - 1 / κ], ![1, 0]], M := M, reserve := fun _ => 0,
      signal := fun _ _ => 0 }
  let m : Fin 2 → ℝ := ![κ, 1]
  let x : Fin 2 → Fin 2 → ℝ := ![![1, 1], ![0, 0]]
  -- second prices
  have hho : ∀ i j, I.highestOther m i j = max (I.bid m (1 - i) j) 0 := by
    intro i j
    unfold Instance.highestOther
    fin_cases i
    · have : @Finset.erase (Fin 2) (fun a b => Classical.propDecidable (a = b)) Finset.univ 0 = {1} := by
        ext a; fin_cases a <;> simp
      show Finset.fold max 0 (fun i' => I.bid m i' j)
        (@Finset.erase (Fin 2) (fun a b => Classical.propDecidable (a = b)) Finset.univ 0) = _
      rw [this, Finset.fold_singleton]; rfl
    · have : @Finset.erase (Fin 2) (fun a b => Classical.propDecidable (a = b)) Finset.univ 1 = {0} := by
        ext a; fin_cases a <;> simp
      show Finset.fold max 0 (fun i' => I.bid m i' j)
        (@Finset.erase (Fin 2) (fun a b => Classical.propDecidable (a = b)) Finset.univ 1) = _
      rw [this, Finset.fold_singleton]; rfl
  have heff : ∀ i j, I.effReserve i j = 0 := fun i j => by simp [Instance.effReserve, I]
  have hprice : ∀ i j, I.price m i j = max (I.bid m (1 - i) j) 0 := by
    intro i j; unfold Instance.price; rw [heff, hho]
    exact max_eq_right (le_max_right _ _)
  have hW : I.welfare x = 1 := by
    simp [Instance.welfare, Fin.sum_univ_two, x, I]
  have hO : I.optAllocWelfare = 2 - 1 / κ := by
    have hbd : ∀ y : Fin 2 → Fin 2 → ℝ, IsAllocation y → I.welfare y ≤ 2 - 1 / κ := by
      intro y hy
      obtain ⟨hy01, hy1⟩ := hy
      have h0 := hy1 0; have h1 := hy1 1
      simp only [Fin.sum_univ_two] at h0 h1
      simp only [Instance.welfare, Fin.sum_univ_two, I]
      simp
      nlinarith [(hy01 0 1).1, (hy01 1 0).1, (hy01 0 0).1, (hy01 1 1).1, (hy01 0 1).2]
    apply le_antisymm
    · apply csSup_le
      · exact ⟨_, ⟨x, ⟨fun i j => by fin_cases i <;> fin_cases j <;> simp [x],
          fun j => by fin_cases j <;> simp [x, Fin.sum_univ_two]⟩, rfl⟩⟩
      · rintro w ⟨y, hy, rfl⟩; exact hbd y hy
    · apply le_csSup
      · exact ⟨2 - 1 / κ, by rintro w ⟨y, hy, rfl⟩; exact hbd y hy⟩
      · refine ⟨![![0, 1], ![1, 0]], ⟨fun i j => by fin_cases i <;> fin_cases j <;> simp,
          fun j => by fin_cases j <;> simp [Fin.sum_univ_two]⟩, ?_⟩
        simp [Instance.welfare, Fin.sum_univ_two, I]; ring
  refine ⟨I, m, x, rfl, ⟨?_, hM1, fun _ => le_rfl, fun _ _ => le_rfl⟩, ⟨fun _ => rfl, fun _ _ => rfl⟩,
    ⟨?_, ?_, ?_, ?_, ?_, ?_⟩, ?_, hW, hO, ?_⟩
  · clear hW hO
    intro i j; fin_cases i <;> fin_cases j <;> simp [I] <;> linarith
  · clear hW hO
    intro i; fin_cases i <;> simp [m, I] <;> (try constructor) <;> linarith
  · clear hW hO
    intro i j; fin_cases i <;> fin_cases j <;> simp [x]
  · clear hW hO
    intro i j hx
    fin_cases i <;> fin_cases j <;> simp [x] at hx <;>
      refine ⟨fun i' => ?_, by rw [heff]; simp [Instance.bid, m, I] <;> nlinarith⟩ <;>
      fin_cases i' <;> simp [Instance.bid, m, I, hκi] <;> nlinarith
  · clear hW hO
    intro j
    refine ⟨by fin_cases j <;> simp [x, Fin.sum_univ_two], fun h => ?_⟩
    exfalso; fin_cases j <;> simp [x, Fin.sum_univ_two] at h
  · clear hW hO
    intro i
    simp only [Fin.sum_univ_two, hprice]
    fin_cases i <;> simp [x, Instance.bid, m, I, hκa] <;> nlinarith
  · clear hW hO
    intro i _
    simp only [Fin.sum_univ_two, hprice]
    fin_cases i <;> simp [x, Instance.bid, m, I, hκa] <;> ring_nf
  · clear hW hO
    intro i i'; fin_cases i <;> fin_cases i' <;> simp [m] <;> nlinarith
  · rw [hO, hW]
    rcases hM.lt_or_eq with hgt | heq1
    · have hc0 : ∃ j, 0 < x 0 j ∧
          I.val 0 j < Finset.univ.sup' Finset.univ_nonempty (fun i' => I.val i' j) := by
        refine ⟨0, by simp [x], lt_of_lt_of_le ?_ (Finset.le_sup' _ (Finset.mem_univ 1))⟩
        simp [I]; exact inv_lt_one_of_one_lt₀ hgt
      have hc1 : ¬ ∃ j, 0 < x 1 j ∧
          I.val 1 j < Finset.univ.sup' Finset.univ_nonempty (fun i' => I.val i' j) := by
        rintro ⟨j, hj, -⟩; fin_cases j <;> simp [x] at hj
      rw [Fin.sum_univ_two, if_pos hc0, if_neg hc1]
      simp [Fin.sum_univ_two, x, I]
      field_simp; ring
    · subst heq1; norm_num
