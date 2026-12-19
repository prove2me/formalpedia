-- Prove2me | solution 1 for AutobidInapprox.signal_poa_lower
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-18T18:03:46.378159+00:00
-- url     : https://prove2.me/submissions/7693760a-855b-445b-a990-f6b47b367cc0

import Mathlib
import Definitions.hex_20.hex_f4.Def_AutobidInapprox_Objectives
import Definitions.hex_04.hex_06.Def_AutobidInapprox_Signals

noncomputable section
open Classical
open AutobidInapprox

theorem solution (γ : ℝ) (hγ0 : 0 < γ) (hγ1 : γ ≤ 1) :
    ∃ (I : Instance (Fin 2) (Fin 2)) (m : Fin 2 → ℝ) (x : Fin 2 → Fin 2 → ℝ),
      I.Valid ∧ (∀ j, I.reserve j = 0) ∧ I.GammaSignals γ ∧ I.IsEquilibrium m x ∧
      (∀ j, ∑ i, x i j = 1) ∧ I.welfare x = 1 + γ ∧ I.optAllocWelfare = 2 := by
  set M : ℝ := 1 / γ with hMdef
  have hM1 : 1 ≤ M := by rw [hMdef, le_div_iff₀ hγ0]; linarith
  have hMγ : M * γ = 1 := by rw [hMdef]; field_simp
  let I : Instance (Fin 2) (Fin 2) :=
    { val := ![![1, γ], ![0, 1]], M := M, reserve := fun _ => 0,
      signal := ![![γ, γ * γ], ![0, γ]] }
  have hII : I.M = M := rfl
  -- second prices for two autobidders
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
  let m : Fin 2 → ℝ := ![M, 1]
  let x : Fin 2 → Fin 2 → ℝ := ![![1, 1], ![0, 0]]
  -- bids
  have b00 : I.bid m 0 0 = M := by simp [Instance.bid, m, I]
  have b01 : I.bid m 0 1 = 1 := by simp [Instance.bid, m, I, hMγ]
  have b10 : I.bid m 1 0 = 0 := by simp [Instance.bid, m, I]
  have b11 : I.bid m 1 1 = 1 := by simp [Instance.bid, m, I]
  have e00 : I.effReserve 0 0 = γ := by simp [Instance.effReserve, I]; exact hγ0.le
  have e01 : I.effReserve 0 1 = γ * γ := by simp [Instance.effReserve, I]; positivity
  have p00 : I.price m 0 0 = γ := by
    unfold Instance.price
    rw [e00, hho, show (1 : Fin 2) - 0 = 1 from rfl, b10, max_self, max_eq_left hγ0.le]
  have p01 : I.price m 0 1 = 1 := by
    unfold Instance.price
    rw [e01, hho, show (1 : Fin 2) - 0 = 1 from rfl, b11, max_eq_left zero_le_one,
      max_eq_right (by nlinarith)]
  have hsumx : ∀ j, ∑ i, x i j = 1 := fun j => by fin_cases j <;> simp [x, Fin.sum_univ_two]
  have hxr : ∀ i j, 0 ≤ x i j ∧ x i j ≤ 1 := fun i j => by
    fin_cases i <;> fin_cases j <;> simp [x]
  refine ⟨I, m, x, ⟨?_, hM1, fun _ => le_rfl, ?_⟩, fun _ => rfl, ?_,
    ⟨?_, hxr, ?_, fun j => ⟨(hsumx j).le, fun h => ?_⟩, ?_, ?_⟩, hsumx, ?_, ?_⟩
  · intro i j; fin_cases i <;> fin_cases j <;> simp [I] <;> linarith
  · intro i j; fin_cases i <;> fin_cases j <;> simp [I] <;> positivity
  · intro i j
    fin_cases i <;> fin_cases j <;> simp [I] <;> (try constructor) <;> nlinarith
  · intro i; fin_cases i <;> simp [m, hII, hM1]
  · intro i j hpos
    fin_cases i
    · fin_cases j
      · refine ⟨fun i' => ?_, by show I.effReserve 0 0 ≤ I.bid m 0 0; rw [e00, b00]; linarith⟩
        fin_cases i'
        · exact le_rfl
        · show I.bid m 1 0 ≤ I.bid m 0 0; rw [b10, b00]; linarith
      · refine ⟨fun i' => ?_, by show I.effReserve 0 1 ≤ I.bid m 0 1; rw [e01, b01]; nlinarith⟩
        fin_cases i'
        · exact le_rfl
        · show I.bid m 1 1 ≤ I.bid m 0 1; rw [b11, b01]
    · fin_cases j <;> simp [x] at hpos
  · rw [hsumx j] at h; exact absurd h (lt_irrefl _)
  · intro i
    fin_cases i
    · show ∑ j, x 0 j * I.price m 0 j ≤ ∑ j, x 0 j * I.val 0 j
      simp only [Fin.sum_univ_two, p00, p01]
      simp [x, I]; linarith
    · simp [x, Fin.sum_univ_two]
  · intro i hi
    fin_cases i
    · exact absurd (by simp [m, hII]) hi
    · simp [x, Fin.sum_univ_two]
  · simp [Instance.welfare, Fin.sum_univ_two, x, I]
  · -- optimal welfare is 2
    have hbd : ∀ y : Fin 2 → Fin 2 → ℝ, IsAllocation y → I.welfare y ≤ 2 := by
      intro y hy
      obtain ⟨hy01, hy1⟩ := hy
      have h0 := hy1 0; have h1 := hy1 1
      simp only [Fin.sum_univ_two] at h0 h1
      simp only [Instance.welfare, Fin.sum_univ_two, I]
      simp
      nlinarith [(hy01 0 1).1, (hy01 1 0).1, (hy01 0 0).1, (hy01 1 1).1]
    apply le_antisymm
    · apply csSup_le
      · exact ⟨_, ⟨x, ⟨hxr, hsumx⟩, rfl⟩⟩
      · rintro w ⟨y, hy, rfl⟩; exact hbd y hy
    · apply le_csSup
      · exact ⟨2, by rintro w ⟨y, hy, rfl⟩; exact hbd y hy⟩
      · refine ⟨![![1, 0], ![0, 1]], ⟨fun i j => by fin_cases i <;> fin_cases j <;> simp,
          fun j => by fin_cases j <;> simp [Fin.sum_univ_two]⟩, ?_⟩
        simp [Instance.welfare, Fin.sum_univ_two, I]; norm_num
