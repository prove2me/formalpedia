-- Prove2me | solution 1 for AutobidInapprox.signal_revenue_poa_tight
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-18T18:00:41.887241+00:00
-- url     : https://prove2.me/submissions/c2db14b5-aa3d-4506-bf94-55b5c57510a2

import Mathlib
import Definitions.hex_20.hex_f4.Def_AutobidInapprox_Objectives
import Definitions.hex_04.hex_06.Def_AutobidInapprox_Signals

noncomputable section
open Classical
open AutobidInapprox

theorem solution (γ : ℝ) (hγ0 : 0 < γ) (hγ1 : γ < 1) :
    ∃ (I : Instance (Fin 2) (Fin 1)) (m : Fin 2 → ℝ) (x : Fin 2 → Fin 1 → ℝ)
      (m' : Fin 2 → ℝ) (x' : Fin 2 → Fin 1 → ℝ),
      I.Valid ∧ (∀ j, I.reserve j = 0) ∧ I.GammaSignals γ ∧
      I.IsEquilibrium m x ∧ (∀ j, ∑ i, x i j = 1) ∧
      I.IsEquilibrium m' x' ∧ (∀ j, ∑ i, x' i j = 1) ∧
      I.revenue m x = 1 ∧ I.revenue m' x' = γ ∧ I.optAllocWelfare = 1 := by
  set δ : ℝ := γ / 2 with hδ
  have hδ0 : 0 < δ := by positivity
  have hδγ : δ < γ := by rw [hδ]; linarith
  set M : ℝ := 2 / γ with hMdef
  have hM1 : 1 ≤ M := by rw [hMdef, le_div_iff₀ hγ0]; linarith
  have hMδ : M * δ = 1 := by rw [hMdef, hδ]; field_simp
  let I : Instance (Fin 2) (Fin 1) :=
    { val := fun i _ => ![1, δ] i, M := M, reserve := fun _ => 0,
      signal := fun i _ => ![γ, γ * δ] i }
  have hval0 : ∀ j, I.val 0 j = 1 := fun _ => rfl
  have hval1 : ∀ j, I.val 1 j = δ := fun _ => rfl
  have hsig0 : ∀ j, I.signal 0 j = γ := fun _ => rfl
  have hsig1 : ∀ j, I.signal 1 j = γ * δ := fun _ => rfl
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
  have heff0 : ∀ j, I.effReserve 0 j = γ := fun j => by
    simp only [Instance.effReserve, hsig0]; exact max_eq_right hγ0.le
  have heff1 : ∀ j, I.effReserve 1 j = γ * δ := fun j => by
    simp only [Instance.effReserve, hsig1]; exact max_eq_right (by positivity)
  -- the two equilibria: A = 0 wins the item in both
  let m : Fin 2 → ℝ := ![1, M]
  let m' : Fin 2 → ℝ := ![M, 1]
  let x : Fin 2 → Fin 1 → ℝ := fun i _ => ![1, 0] i
  have hb_m0 : ∀ j, I.bid m 0 j = 1 := fun j => by simp [Instance.bid, m, hval0]
  have hb_m1 : ∀ j, I.bid m 1 j = 1 := fun j => by simp [Instance.bid, m, hval1, hMδ]
  have hb_m'0 : ∀ j, I.bid m' 0 j = M := fun j => by simp [Instance.bid, m', hval0]
  have hb_m'1 : ∀ j, I.bid m' 1 j = δ := fun j => by simp [Instance.bid, m', hval1]
  have hp_m0 : ∀ j, I.price m 0 j = 1 := fun j => by
    unfold Instance.price; rw [heff0, hho, show (1 : Fin 2) - 0 = 1 from rfl, hb_m1, max_eq_left zero_le_one, max_eq_right hγ1.le]
  have hp_m'0 : ∀ j, I.price m' 0 j = γ := fun j => by
    unfold Instance.price; rw [heff0, hho, show (1 : Fin 2) - 0 = 1 from rfl, hb_m'1, max_eq_left hδ0.le, max_eq_left hδγ.le]
  have hx0 : ∀ j, x 0 j = 1 := fun _ => rfl
  have hx1 : ∀ j, x 1 j = 0 := fun _ => rfl
  have hsumx : ∀ j, ∑ i, x i j = 1 := fun j => by simp [Fin.sum_univ_two, hx0, hx1]
  have hxr : ∀ i j, 0 ≤ x i j ∧ x i j ≤ 1 := fun i j => by
    fin_cases i <;> simp [hx0, hx1]
  have hval1le : δ ≤ 1 := by linarith
  refine ⟨I, m, x, m', x, ?_, fun _ => rfl, ?_, ?_, hsumx, ?_, hsumx, ?_, ?_, ?_⟩
  · refine ⟨fun i j => ?_, hM1, fun _ => le_rfl, fun i j => ?_⟩
    · fin_cases i
      · simp [hval0]
      · simp [hval1]; exact hδ0.le
    · fin_cases i
      · simp [hsig0]; exact hγ0.le
      · simp [hsig1]; positivity
  · intro i j
    fin_cases i
    · show γ * I.val 0 j ≤ I.signal 0 j ∧ I.signal 0 j ≤ I.val 0 j
      rw [hval0, hsig0]; exact ⟨by linarith, hγ1.le⟩
    · show γ * I.val 1 j ≤ I.signal 1 j ∧ I.signal 1 j ≤ I.val 1 j
      rw [hval1, hsig1]; exact ⟨le_rfl, by nlinarith⟩
  · -- equilibrium (m, x): A bids 1, B bids M δ = 1, A pays 1
    refine ⟨fun i => ?_, hxr, fun i j hpos => ?_, fun j => ⟨(hsumx j).le, fun h => ?_⟩,
      fun i => ?_, fun i hi => ?_⟩
    · fin_cases i
      · simp [m, hII, hM1]
      · simp [m, hII, hM1]
    · fin_cases i
      · refine ⟨fun i' => ?_, by show I.effReserve 0 j ≤ I.bid m 0 j; rw [heff0, hb_m0]; exact hγ1.le⟩
        fin_cases i' <;> simp [hb_m0, hb_m1]
      · simp [hx1] at hpos
    · rw [hsumx j] at h; exact absurd h (lt_irrefl _)
    · fin_cases i
      · simp [Fin.sum_univ_one, hx0, hp_m0, hval0]
      · simp [Fin.sum_univ_one, hx1]
    · fin_cases i
      · simp [Fin.sum_univ_one, hx0, hp_m0, hval0]
      · exact absurd (by simp [m, hII]) hi
  · -- equilibrium (m', x): A bids M, B bids δ, A pays γ
    refine ⟨fun i => ?_, hxr, fun i j hpos => ?_, fun j => ⟨(hsumx j).le, fun h => ?_⟩,
      fun i => ?_, fun i hi => ?_⟩
    · fin_cases i
      · simp [m', hII, hM1]
      · simp [m', hII, hM1]
    · fin_cases i
      · refine ⟨fun i' => ?_, by show I.effReserve 0 j ≤ I.bid m' 0 j; rw [heff0, hb_m'0]; linarith⟩
        fin_cases i' <;> simp [hb_m'0, hb_m'1] <;> linarith
      · simp [hx1] at hpos
    · rw [hsumx j] at h; exact absurd h (lt_irrefl _)
    · fin_cases i
      · simp [Fin.sum_univ_one, hx0, hp_m'0, hval0]; exact hγ1.le
      · simp [Fin.sum_univ_one, hx1]
    · fin_cases i
      · exact absurd (by simp [m', hII]) hi
      · simp [Fin.sum_univ_one, hx1]
  · simp [Instance.revenue, Fin.sum_univ_two, Fin.sum_univ_one, hx0, hx1, hp_m0]
  · simp [Instance.revenue, Fin.sum_univ_two, Fin.sum_univ_one, hx0, hx1, hp_m'0]
  · -- optimal welfare is 1
    have hbd : ∀ y : Fin 2 → Fin 1 → ℝ, IsAllocation y → I.welfare y ≤ 1 := by
      intro y hy
      have h0 := hy.2 0
      simp only [Fin.sum_univ_two] at h0
      simp only [Instance.welfare, Fin.sum_univ_two, Fin.sum_univ_one, hval0, hval1]
      nlinarith [(hy.1 1 0).1]
    apply le_antisymm
    · apply csSup_le
      · exact ⟨_, ⟨x, ⟨hxr, hsumx⟩, rfl⟩⟩
      · rintro w ⟨y, hy, rfl⟩; exact hbd y hy
    · apply le_csSup
      · exact ⟨1, by rintro w ⟨y, hy, rfl⟩; exact hbd y hy⟩
      · refine ⟨x, ⟨hxr, hsumx⟩, ?_⟩
        simp [Instance.welfare, Fin.sum_univ_two, Fin.sum_univ_one, hx0, hx1, hval0]
