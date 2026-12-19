-- Prove2me | solution 1 for AutobidInapprox.sequences_beat_equilibria
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-19T05:58:12.828882+00:00
-- url     : https://prove2.me/submissions/0714d437-ef80-4493-8cec-abfca03cb90f

import Mathlib
import Definitions.hex_be.hex_2d.Def_AutobidInapprox_Sequence
import Definitions.hex_20.hex_f4.Def_AutobidInapprox_Objectives
import Theorems.hex_37.hex_d7.Thm_AutobidInapprox_seq_opt_welfare_eq_opt

noncomputable section
open Classical
open AutobidInapprox

namespace SBE

def PI (ε : ℝ) : Instance (Fin 2) (Fin 2) :=
  { val := ![![1, ε], ![0, 1]], M := 2 / ε, reserve := fun _ => 0, signal := fun _ _ => 0 }

theorem hho (ε : ℝ) (m : Fin 2 → ℝ) (i j : Fin 2) :
    (PI ε).highestOther m i j = max ((PI ε).bid m (1 - i) j) 0 := by
  unfold Instance.highestOther
  fin_cases i
  · have : @Finset.erase (Fin 2) (fun a b => Classical.propDecidable (a = b)) Finset.univ 0 = {1} := by
      ext a; fin_cases a <;> simp
    show Finset.fold max 0 (fun i' => (PI ε).bid m i' j)
      (@Finset.erase (Fin 2) (fun a b => Classical.propDecidable (a = b)) Finset.univ 0) = _
    rw [this, Finset.fold_singleton]; rfl
  · have : @Finset.erase (Fin 2) (fun a b => Classical.propDecidable (a = b)) Finset.univ 1 = {0} := by
      ext a; fin_cases a <;> simp
    show Finset.fold max 0 (fun i' => (PI ε).bid m i' j)
      (@Finset.erase (Fin 2) (fun a b => Classical.propDecidable (a = b)) Finset.univ 1) = _
    rw [this, Finset.fold_singleton]; rfl

theorem hprice (ε : ℝ) (m : Fin 2 → ℝ) (i j : Fin 2) :
    (PI ε).price m i j = max ((PI ε).bid m (1 - i) j) 0 := by
  unfold Instance.price
  rw [hho]
  have : (PI ε).effReserve i j = 0 := by simp [Instance.effReserve, PI]
  rw [this]; exact max_eq_right (le_max_right _ _)

theorem opt2 (ε : ℝ) (hε : 0 < ε) (hε1 : ε ≤ 1) : (PI ε).optAllocWelfare = 2 := by
  have hbd : ∀ y : Fin 2 → Fin 2 → ℝ, IsAllocation y → (PI ε).welfare y ≤ 2 := by
    intro y hy
    obtain ⟨hy01, hy1⟩ := hy
    have h0 := hy1 0; have h1 := hy1 1
    simp only [Fin.sum_univ_two] at h0 h1
    simp only [Instance.welfare, Fin.sum_univ_two, PI]
    simp
    nlinarith [(hy01 0 1).1, (hy01 1 0).1, (hy01 0 0).1, (hy01 1 1).1]
  unfold Instance.optAllocWelfare
  apply le_antisymm
  · apply csSup_le
    · exact ⟨_, ⟨![![1, 0], ![0, 1]], ⟨fun i j => by fin_cases i <;> fin_cases j <;> simp,
        fun j => by fin_cases j <;> simp [Fin.sum_univ_two]⟩, rfl⟩⟩
    · rintro w ⟨y, hy, rfl⟩; exact hbd y hy
  · apply le_csSup
    · exact ⟨2, by rintro w ⟨y, hy, rfl⟩; exact hbd y hy⟩
    · refine ⟨![![1, 0], ![0, 1]], ⟨fun i j => by fin_cases i <;> fin_cases j <;> simp,
        fun j => by fin_cases j <;> simp [Fin.sum_univ_two]⟩, ?_⟩
      simp [Instance.welfare, Fin.sum_univ_two, PI]; norm_num

/-- every item is fully allocated in an equilibrium of `PI ε` (no reserves, a top bidder exists) -/
theorem full (ε : ℝ) (m : Fin 2 → ℝ) (x : Fin 2 → Fin 2 → ℝ) (h : (PI ε).IsEquilibrium m x)
    (j : Fin 2) : x 0 j + x 1 j = 1 := by
  obtain ⟨-, -, -, h4, -, -⟩ := h
  obtain ⟨hle, hlt⟩ := h4 j
  rw [Fin.sum_univ_two] at hle hlt
  by_contra hne
  have hl : x 0 j + x 1 j < 1 := lt_of_le_of_ne hle hne
  -- a top bidder exists
  obtain ⟨i, -, hi⟩ := Finset.exists_max_image Finset.univ (fun i => (PI ε).bid m i j)
    Finset.univ_nonempty
  have := (hlt hl i (fun i' => hi i' (Finset.mem_univ _))).1
  simp [Instance.effReserve, PI] at this

theorem eq_welfare (ε : ℝ) (hε : 0 < ε) (hε1 : ε ≤ 1) (m : Fin 2 → ℝ) (x : Fin 2 → Fin 2 → ℝ)
    (h : (PI ε).IsEquilibrium m x) : (PI ε).welfare x = 1 + ε := by
  have f0 := full ε m x h 0
  have f1 := full ε m x h 1
  obtain ⟨hm, hx, htop, -, hros, htight⟩ := h
  have hM : (PI ε).M = 2 / ε := rfl
  -- bidder 1 never wins item 0 (bid 0 < m0)
  have x10 : x 1 0 = 0 := by
    by_contra hne
    have hpos : 0 < x 1 0 := lt_of_le_of_ne (hx 1 0).1 (Ne.symm hne)
    have := (htop 1 0 hpos).1 0
    simp [Instance.bid, PI] at this
    linarith [(hm 0).1]
  have x00 : x 0 0 = 1 := by linarith
  -- bidder 1 never wins item 1
  have x11 : x 1 1 = 0 := by
    by_contra hne
    have hpos : 0 < x 1 1 := lt_of_le_of_ne (hx 1 1).1 (Ne.symm hne)
    -- RoS of bidder 1: x11 * m0 ε ≤ x11
    have r1 := hros 1
    simp only [Fin.sum_univ_two, hprice] at r1
    simp [Instance.bid, PI, x10] at r1
    have hm0ε : m 0 * ε ≤ 1 := by
      have : x 1 1 * max (m 0 * ε) 0 ≤ x 1 1 * 1 := by linarith
      have := le_of_mul_le_mul_left this hpos
      exact (le_max_left _ _).trans this
    have hm0 : m 0 ≠ (PI ε).M := by
      intro he; rw [hM] at he; rw [he] at hm0ε; field_simp at hm0ε; linarith
    have t0 := htight 0 hm0
    simp only [Fin.sum_univ_two, hprice] at t0
    simp [Instance.bid, PI, x00] at t0
    -- t0 : 1 + x 0 1 * ε = x 0 1 * max (m 1) 0   (shape may vary)
    by_cases h01 : x 0 1 = 0
    · simp [h01] at t0
    · have hpos' : 0 < x 0 1 := lt_of_le_of_ne (hx 0 1).1 (Ne.symm h01)
      have tb := (htop 0 1 hpos').1 1
      simp [Instance.bid, PI] at tb
      have hm1 : 0 ≤ m 1 := by linarith [(hm 1).1]
      rw [max_eq_left hm1] at t0
      have hx01 : x 0 1 ≤ 1 := (hx 0 1).2
      nlinarith
  have x01 : x 0 1 = 1 := by linarith
  simp [Instance.welfare, Fin.sum_univ_two, PI, x00, x01, x10, x11]

end SBE

open SBE

theorem solution (ε : ℝ) (hε : 0 < ε) (hε1 : ε ≤ 1) :
    let I : Instance (Fin 2) (Fin 2) :=
      { val := ![![1, ε], ![0, 1]], M := 2 / ε, reserve := fun _ => 0, signal := fun _ _ => 0 }
    I.Valid ∧ I.NoReserve ∧ I.optAllocWelfare = 2 ∧
      (∀ m x, I.IsEquilibrium m x → I.welfare x = 1 + ε) ∧
      ∀ T : ℕ, 1 ≤ T → ∃ m x, I.IsSecondPriceSeq T 0 m x ∧ I.seqWelfare T x = 2 := by
  intro I
  show (PI ε).Valid ∧ (PI ε).NoReserve ∧ (PI ε).optAllocWelfare = 2 ∧
      (∀ m x, (PI ε).IsEquilibrium m x → (PI ε).welfare x = 1 + ε) ∧
      ∀ T : ℕ, 1 ≤ T → ∃ m x, (PI ε).IsSecondPriceSeq T 0 m x ∧ (PI ε).seqWelfare T x = 2
  have hv : ∀ i j, 0 ≤ (PI ε).val i j := by
    intro i j; fin_cases i <;> fin_cases j <;> simp [PI] <;> linarith
  have hM : 1 ≤ (PI ε).M := by show 1 ≤ 2 / ε; rw [le_div_iff₀ hε]; linarith
  refine ⟨⟨hv, hM, fun _ => le_rfl, fun _ _ => le_rfl⟩, ⟨fun _ => rfl, fun _ _ => rfl⟩,
    opt2 ε hε hε1, fun m x h => eq_welfare ε hε hε1 m x h, fun T hT => ?_⟩
  obtain ⟨⟨m, x, hs, hw⟩, -⟩ := seq_opt_welfare_eq_opt (PI ε) hv hM T hT 0 le_rfl
  exact ⟨m, x, hs, hw.trans (opt2 ε hε hε1)⟩
