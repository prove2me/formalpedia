-- Prove2me | solution 1 for AutobidInapprox.poa_value_ratio_capped_surplus_tight
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-19T12:17:37.255167+00:00
-- url     : https://prove2.me/submissions/1bf03173-4471-4080-a959-316822b3f88d

import Mathlib
import Definitions.hex_20.hex_f4.Def_AutobidInapprox_Objectives

noncomputable section
open Classical
open AutobidInapprox

theorem solution (M ρ : ℝ) (hρ1 : 1 ≤ ρ) (hρM : ρ ≤ M) :
    ∃ (I : Instance (Fin 2) (Fin 2)) (m : Fin 2 → ℝ) (x : Fin 2 → Fin 2 → ℝ),
      I.M = M ∧ I.Valid ∧ I.NoReserve ∧ I.IsEquilibrium m x ∧
      (∀ i i' j, 0 < I.val i j → I.val i' j ≤ ρ * I.val i j) ∧
      I.welfare x = 1 ∧ I.revenue m x = 1 ∧ I.optAllocWelfare = 2 - 1 / ρ ∧
      ∑ i, (if m i = I.M then ∑ j, x i j * (I.val i j - I.price m i j) else 0) = 0 ∧
      ρ * I.optAllocWelfare + (ρ - 1) * ∑ i, (if m i = I.M then ∑ j, x i j * (I.val i j - I.price m i j) else 0) = (2 * ρ - 1) * I.welfare x ∧
      ρ * I.optAllocWelfare = (2 * ρ - 1) * I.revenue m x + ρ * ∑ i, (if m i = I.M then ∑ j, x i j * (I.val i j - I.price m i j) else 0) := by
  have hM : 1 ≤ ρ := hρ1
  have hM1 : 1 ≤ M := le_trans hρ1 hρM
  have hρ0 : 0 < ρ := by linarith
  have ha0 : 0 < 1 / ρ := by positivity
  have ha1 : 1 / ρ ≤ 1 := by rw [div_le_one hρ0]; exact hM
  have hρa : ρ * (1 / ρ) = 1 := by field_simp
  have hi0 : 0 < ρ⁻¹ := by positivity
  have hi1 : ρ⁻¹ ≤ 1 := inv_le_one_of_one_le₀ hM
  have hρi : ρ * ρ⁻¹ = 1 := mul_inv_cancel₀ hρ0.ne'
  let I : Instance (Fin 2) (Fin 2) :=
    { val := ![![1 / ρ, 1 - 1 / ρ], ![1, 0]], M := M, reserve := fun _ => 0,
      signal := fun _ _ => 0 }
  let m : Fin 2 → ℝ := ![ρ, 1]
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
  have hR : I.revenue m x = 1 := by
    simp only [Instance.revenue, Fin.sum_univ_two, hprice]
    simp [x, Instance.bid, m, I]
  have hO : I.optAllocWelfare = 2 - 1 / ρ := by
    have hbd : ∀ y : Fin 2 → Fin 2 → ℝ, IsAllocation y → I.welfare y ≤ 2 - 1 / ρ := by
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
      · exact ⟨2 - 1 / ρ, by rintro w ⟨y, hy, rfl⟩; exact hbd y hy⟩
      · refine ⟨![![0, 1], ![1, 0]], ⟨fun i j => by fin_cases i <;> fin_cases j <;> simp,
          fun j => by fin_cases j <;> simp [Fin.sum_univ_two]⟩, ?_⟩
        simp [Instance.welfare, Fin.sum_univ_two, I]; ring
  have hcs : ∑ i, (if m i = I.M then ∑ j, x i j * (I.val i j - I.price m i j) else 0) = 0 := by
    refine Finset.sum_eq_zero fun i _ => ?_
    split_ifs
    · simp only [Fin.sum_univ_two, hprice]
      fin_cases i <;> simp [x, Instance.bid, m, I] <;> ring
    · rfl
  refine ⟨I, m, x, rfl, ⟨?_, hM1, fun _ => le_rfl, fun _ _ => le_rfl⟩, ⟨fun _ => rfl, fun _ _ => rfl⟩,
    ⟨?_, ?_, ?_, ?_, ?_, ?_⟩, ?_, hW, hR, hO, hcs, ?_, ?_⟩
  · intro i j; fin_cases i <;> fin_cases j <;> simp [I] <;> linarith
  · intro i; fin_cases i <;> simp [m, I] <;> (try constructor) <;> linarith
  · intro i j; fin_cases i <;> fin_cases j <;> simp [x]
  · intro i j hx
    fin_cases i <;> fin_cases j <;> simp [x] at hx <;>
      refine ⟨fun i' => ?_, by rw [heff]; simp [Instance.bid, m, I] <;> nlinarith⟩ <;>
      fin_cases i' <;> simp [Instance.bid, m, I, hρi] <;> nlinarith
  · intro j
    refine ⟨by fin_cases j <;> simp [x, Fin.sum_univ_two], fun h => ?_⟩
    exfalso; fin_cases j <;> simp [x, Fin.sum_univ_two] at h
  · intro i
    simp only [Fin.sum_univ_two, hprice]
    fin_cases i <;> simp [x, Instance.bid, m, I, hρa] <;> nlinarith
  · intro i _
    simp only [Fin.sum_univ_two, hprice]
    fin_cases i <;> simp [x, Instance.bid, m, I, hρa] <;> ring_nf
  · intro i i' j hpos
    fin_cases i <;> fin_cases i' <;> fin_cases j <;> simp [I] at hpos ⊢ <;>
      first
      | linarith
      | nlinarith [mul_inv_cancel₀ hρ0.ne']
      | (rw [hρi]; linarith)
      | (rw [mul_sub, mul_one, hρi]; nlinarith)
  · rw [hcs, hO, hW]; field_simp; ring
  · rw [hcs, hO, hR]; field_simp; ring
