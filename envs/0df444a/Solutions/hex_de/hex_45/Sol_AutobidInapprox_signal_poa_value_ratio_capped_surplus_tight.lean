-- Prove2me | solution 1 for AutobidInapprox.signal_poa_value_ratio_capped_surplus_tight
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-19T12:23:06.064097+00:00
-- url     : https://prove2.me/submissions/68f2e599-76f0-4a30-aff4-2c12105cd952

import Mathlib
import Definitions.hex_20.hex_f4.Def_AutobidInapprox_Objectives
import Definitions.hex_04.hex_06.Def_AutobidInapprox_Signals

noncomputable section
open Classical
open AutobidInapprox

theorem solution (M ρ γ : ℝ) (hρ1 : 1 ≤ ρ) (hρM : ρ ≤ M) (hγ0 : 0 ≤ γ) (hγ1 : γ < 1) :
    ∃ (I : Instance (Fin 2) (Fin 2)) (m : Fin 2 → ℝ) (x : Fin 2 → Fin 2 → ℝ),
      I.M = M ∧ I.Valid ∧ (∀ j, I.reserve j = 0) ∧ I.GammaSignals γ ∧ I.IsEquilibrium m x ∧
      (∀ i i' j, 0 < I.val i j → I.val i' j ≤ ρ * I.val i j) ∧ (∀ j, ∑ i, x i j = 1) ∧
      I.welfare x = ρ - γ ∧ I.revenue m x = ρ - γ ∧
      I.optAllocWelfare = 2 * ρ - 1 - γ * ρ ∧
      ∑ i, (if m i = I.M then ∑ j, x i j * (I.val i j - I.price m i j) else 0) = 0 ∧
      (ρ - γ) * I.optAllocWelfare + (ρ - 1) * ∑ i, (if m i = I.M then ∑ j, x i j * (I.val i j - I.price m i j) else 0) =
        (2 * ρ - 1 - γ * ρ) * I.welfare x ∧
      (ρ - γ) * I.optAllocWelfare =
        (2 * ρ - 1 - γ * ρ) * I.revenue m x + ρ * (1 - γ) * ∑ i, (if m i = I.M then ∑ j, x i j * (I.val i j - I.price m i j) else 0) := by
  have hM : 1 ≤ ρ := hρ1
  have hMM : 1 ≤ M := le_trans hρ1 hρM
  have h1g : 0 < 1 - γ := by linarith
  have hM1 : 0 ≤ ρ - 1 := by linarith
  let I : Instance (Fin 2) (Fin 2) :=
    { val := ![![1 - γ, ρ - 1], ![ρ * (1 - γ), 0]], M := M, reserve := fun _ => 0,
      signal := ![![γ * (1 - γ), γ * (ρ - 1)], ![γ * (ρ * (1 - γ)), 0]] }
  have hII : I.M = M := rfl
  have hho : ∀ (mm : Fin 2 → ℝ) i j, I.highestOther mm i j = max (I.bid mm (1 - i) j) 0 := by
    intro mm i j
    unfold Instance.highestOther
    fin_cases i
    · have : @Finset.erase (Fin 2) (fun a b => Classical.propDecidable (a = b)) Finset.univ 0
          = {1} := by ext a; fin_cases a <;> simp
      show Finset.fold max 0 (fun i' => I.bid mm i' j)
        (@Finset.erase (Fin 2) (fun a b => Classical.propDecidable (a = b)) Finset.univ 0) = _
      rw [this, Finset.fold_singleton]; rfl
    · have : @Finset.erase (Fin 2) (fun a b => Classical.propDecidable (a = b)) Finset.univ 1
          = {0} := by ext a; fin_cases a <;> simp
      show Finset.fold max 0 (fun i' => I.bid mm i' j)
        (@Finset.erase (Fin 2) (fun a b => Classical.propDecidable (a = b)) Finset.univ 1) = _
      rw [this, Finset.fold_singleton]; rfl
  let m : Fin 2 → ℝ := ![ρ, 1]
  let x : Fin 2 → Fin 2 → ℝ := ![![1, 1], ![0, 0]]
  have b00 : I.bid m 0 0 = ρ * (1 - γ) := by simp [Instance.bid, m, I]
  have b01 : I.bid m 0 1 = ρ * (ρ - 1) := by simp [Instance.bid, m, I]
  have b10 : I.bid m 1 0 = ρ * (1 - γ) := by simp [Instance.bid, m, I]
  have b11 : I.bid m 1 1 = 0 := by simp [Instance.bid, m, I]
  have hr0 : 0 ≤ γ * (1 - γ) := by positivity
  have hr1 : 0 ≤ γ * (ρ - 1) := by positivity
  have e00 : I.effReserve 0 0 = γ * (1 - γ) := by
    simp only [Instance.effReserve, I]; simp; exact hr0
  have e01 : I.effReserve 0 1 = γ * (ρ - 1) := by
    simp only [Instance.effReserve, I]; simp; exact hr1
  have hγM0 : γ * (1 - γ) ≤ ρ * (1 - γ) := by nlinarith
  have hγM1 : γ * (ρ - 1) ≤ ρ * (ρ - 1) := by nlinarith
  have p00 : I.price m 0 0 = ρ * (1 - γ) := by
    unfold Instance.price
    rw [e00, hho, show (1 : Fin 2) - 0 = 1 from rfl, b10,
      max_eq_left (show (0 : ℝ) ≤ ρ * (1 - γ) by positivity), max_eq_right hγM0]
  have p01 : I.price m 0 1 = γ * (ρ - 1) := by
    unfold Instance.price
    rw [e01, hho, show (1 : Fin 2) - 0 = 1 from rfl, b11, max_self, max_eq_left hr1]
  have hsumx : ∀ j, ∑ i, x i j = 1 := fun j => by fin_cases j <;> simp [x, Fin.sum_univ_two]
  have hxr : ∀ i j, 0 ≤ x i j ∧ x i j ≤ 1 := fun i j => by
    fin_cases i <;> fin_cases j <;> simp [x]
  have hW : I.welfare x = ρ - γ := by
    simp [Instance.welfare, Fin.sum_univ_two, x, I]
  have hR : I.revenue m x = ρ - γ := by
    simp only [Instance.revenue, Fin.sum_univ_two, p00, p01]
    simp [x]
    ring
  have hO : I.optAllocWelfare = 2 * ρ - 1 - γ * ρ := by
    have hbd : ∀ y : Fin 2 → Fin 2 → ℝ, IsAllocation y → I.welfare y ≤ 2 * ρ - 1 - γ * ρ := by
      intro y hy
      obtain ⟨hy01, hy1⟩ := hy
      have h0 := hy1 0; have h1 := hy1 1
      simp only [Fin.sum_univ_two] at h0 h1
      simp only [Instance.welfare, Fin.sum_univ_two, I]
      simp
      have hA : y 0 0 * (1 - γ) ≤ y 0 0 * (ρ * (1 - γ)) :=
        mul_le_mul_of_nonneg_left (by nlinarith) (hy01 0 0).1
      nlinarith [(hy01 0 1).1, (hy01 1 0).1, (hy01 0 0).1, (hy01 1 1).1]
    apply le_antisymm
    · apply csSup_le
      · exact ⟨_, ⟨x, ⟨hxr, hsumx⟩, rfl⟩⟩
      · rintro w ⟨y, hy, rfl⟩; exact hbd y hy
    · apply le_csSup
      · exact ⟨2 * ρ - 1 - γ * ρ, by rintro w ⟨y, hy, rfl⟩; exact hbd y hy⟩
      · refine ⟨![![0, 1], ![1, 0]], ⟨fun i j => by fin_cases i <;> fin_cases j <;> simp,
          fun j => by fin_cases j <;> simp [Fin.sum_univ_two]⟩, ?_⟩
        simp [Instance.welfare, Fin.sum_univ_two, I]; ring
  have e0 : ∑ j, x 0 j * (I.val 0 j - I.price m 0 j) = 0 := by
    simp only [Fin.sum_univ_two, p00, p01]
    simp [x, I]
    ring
  have e1 : ∑ j, x 1 j * (I.val 1 j - I.price m 1 j) = 0 := by
    simp [x]
  have hcs : ∑ i, (if m i = I.M then ∑ j, x i j * (I.val i j - I.price m i j) else 0) = 0 := by
    refine Finset.sum_eq_zero fun i _ => ?_
    split_ifs
    · fin_cases i
      · exact e0
      · exact e1
    · rfl
  refine ⟨I, m, x, rfl, ⟨?_, hMM, fun _ => le_rfl, ?_⟩, fun _ => rfl, ?_,
    ⟨?_, hxr, ?_, fun j => ⟨(hsumx j).le, fun h => ?_⟩, ?_, ?_⟩, ?_, hsumx, hW, hR, hO, hcs, ?_, ?_⟩
  · clear hW hR hO e0 e1 hcs
    intro i j; fin_cases i <;> fin_cases j <;> simp [I] <;> nlinarith
  · clear hW hR hO e0 e1 hcs
    intro i j; fin_cases i <;> fin_cases j <;> simp [I] <;> positivity
  · clear hW hR hO e0 e1 hcs
    intro i j
    fin_cases i <;> fin_cases j <;> simp [I] <;> (try constructor) <;> nlinarith
  · clear hW hR hO e0 e1 hcs
    intro i; fin_cases i <;> simp [m, hII] <;> (try constructor) <;> linarith
  · clear hW hR hO e0 e1 hcs
    intro i j hpos
    fin_cases i
    · fin_cases j
      · refine ⟨fun i' => ?_, by show I.effReserve 0 0 ≤ I.bid m 0 0; rw [e00, b00]; exact hγM0⟩
        fin_cases i'
        · exact le_rfl
        · show I.bid m 1 0 ≤ I.bid m 0 0; rw [b10, b00]
      · refine ⟨fun i' => ?_, by show I.effReserve 0 1 ≤ I.bid m 0 1; rw [e01, b01]; exact hγM1⟩
        fin_cases i'
        · exact le_rfl
        · show I.bid m 1 1 ≤ I.bid m 0 1; rw [b11, b01]; positivity
    · fin_cases j <;> simp [x] at hpos
  · clear hW hR hO e0 e1 hcs
    rw [hsumx j] at h; exact absurd h (lt_irrefl _)
  · clear hW hR hO e0 e1 hcs
    intro i
    fin_cases i
    · show ∑ j, x 0 j * I.price m 0 j ≤ ∑ j, x 0 j * I.val 0 j
      simp only [Fin.sum_univ_two, p00, p01]
      simp [x, I]; nlinarith
    · simp [x, Fin.sum_univ_two]
  · clear hW hR hO e0 e1 hcs
    intro i _
    fin_cases i
    · show ∑ j, x 0 j * I.val 0 j = ∑ j, x 0 j * I.price m 0 j
      simp only [Fin.sum_univ_two, p00, p01]
      simp [x, I]; ring
    · simp [x, Fin.sum_univ_two]
  · clear hW hR hO e0 e1 hcs
    intro i i' j hpos
    fin_cases i <;> fin_cases i' <;> fin_cases j <;> simp [I] at hpos ⊢ <;> nlinarith
  · rw [hO, hW, hcs]; ring
  · rw [hO, hR, hcs]; ring
