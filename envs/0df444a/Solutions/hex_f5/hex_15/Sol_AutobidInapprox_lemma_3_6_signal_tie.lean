-- Prove2me | solution 1 for AutobidInapprox.lemma_3_6_signal_tie
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-19T07:55:56.520486+00:00
-- url     : https://prove2.me/submissions/97166759-5add-405e-8fd4-645170139211

import Mathlib
import Definitions.hex_a1.hex_49.Def_AutobidInapprox_Model
import Definitions.hex_36.hex_58.Def_AutobidInapprox_Gadgets
import Definitions.hex_04.hex_06.Def_AutobidInapprox_Signals

noncomputable section
open Classical
open AutobidInapprox

theorem solution (η M K : ℝ) (hη : 0 < η) (hM : 1 < M) (hK : 0 < K) :
    let I : Instance (Fin 2) (Option (Fin 2)) :=
      { labelGadget (Fin 2) η M K with signal := (labelGadget (Fin 2) η M K).val }
    (∀ γ : ℝ, γ ≤ 1 → I.GammaSignals γ) ∧
    ∀ μ : ℝ, 1 ≤ μ → μ < M →
      ∃ x : Fin 2 → Option (Fin 2) → ℝ, I.IsEquilibrium ![μ, 1] x ∧
        ((M * 2 + K) / (2 + K) < μ →
          ¬ ((∀ σ, (![μ, 1] : Fin 2 → ℝ) σ ≤ (M * 2 + K) / (2 + K)) ∨
            (∃ σ, (![μ, 1] : Fin 2 → ℝ) σ = M ∧
              ∀ σ', σ' ≠ σ → (![μ, 1] : Fin 2 → ℝ) σ' ≤ 1 + (M + 2) / K))) := by
  intro I
  have hv : ∀ i j, 0 ≤ I.val i j := by
    intro i j
    cases j with
    | none => show 0 ≤ η * K; positivity
    | some σ' =>
      simp only [I, labelGadget, Option.elim]
      split_ifs <;> nlinarith
  refine ⟨fun γ hγ i j => ⟨?_, le_rfl⟩, fun μ hμ1 hμM => ?_⟩
  · show γ * I.val i j ≤ I.val i j
    nlinarith [hv i j]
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
  set m : Fin 2 → ℝ := ![μ, 1] with hmdef
  have heff : ∀ i j, I.effReserve i j = I.val i j := fun i j => by
    show max 0 (I.val i j) = I.val i j
    exact max_eq_right (hv i j)
  -- values
  have v00 : I.val 0 (some 0) = η * M := by simp [I, labelGadget]
  have v01 : I.val 0 (some 1) = η := by simp [I, labelGadget]
  have v10 : I.val 1 (some 0) = η := by simp [I, labelGadget]
  have v11 : I.val 1 (some 1) = η * M := by simp [I, labelGadget]
  have v0n : I.val 0 none = η * K := rfl
  have v1n : I.val 1 none = η * K := rfl
  have hIM : I.M = M := rfl
  -- bids
  have b00 : I.bid m 0 (some 0) = μ * (η * M) := by simp [Instance.bid, m, v00]
  have b01 : I.bid m 0 (some 1) = μ * η := by simp [Instance.bid, m, v01]
  have b10 : I.bid m 1 (some 0) = η := by simp [Instance.bid, m, v10]
  have b11 : I.bid m 1 (some 1) = η * M := by simp [Instance.bid, m, v11]
  have b0n : I.bid m 0 none = μ * (η * K) := by simp [Instance.bid, m, v0n]
  have b1n : I.bid m 1 none = η * K := by simp [Instance.bid, m, v1n]
  have hηM : η ≤ η * M := by nlinarith
  have hμηM : η * M ≤ μ * (η * M) := by nlinarith
  have hμηK : η * K ≤ μ * (η * K) := by nlinarith [mul_pos hη hK]
  have hμη : μ * η ≤ η * M := by nlinarith
  -- prices of the winners
  have p00 : I.price m 0 (some 0) = η * M := by
    unfold Instance.price; rw [heff, hho, show (1 : Fin 2) - 0 = 1 from rfl, b10, v00,
      max_eq_left hη.le, max_eq_left hηM]
  have p0n : I.price m 0 none = η * K := by
    unfold Instance.price; rw [heff, hho, show (1 : Fin 2) - 0 = 1 from rfl, b1n, v0n,
      max_eq_left (by positivity : (0:ℝ) ≤ η * K), max_self]
  have p11 : I.price m 1 (some 1) = η * M := by
    unfold Instance.price; rw [heff, hho, show (1 : Fin 2) - 1 = 0 from rfl, b01, v11,
      max_eq_left (by positivity : (0:ℝ) ≤ μ * η), max_eq_left hμη]
  set x : Fin 2 → Option (Fin 2) → ℝ :=
    fun σ j => j.elim (if σ = 0 then 1 else 0) (fun σ' => if σ = σ' then 1 else 0) with hxdef
  have x00 : x 0 (some 0) = 1 := by simp [x]
  have x01 : x 0 (some 1) = 0 := by simp [x]
  have x10 : x 1 (some 0) = 0 := by simp [x]
  have x11 : x 1 (some 1) = 1 := by simp [x]
  have x0n : x 0 none = 1 := by simp [x]
  have x1n : x 1 none = 0 := by simp [x]
  refine ⟨x, ⟨?_, ?_, ?_, ?_, ?_, ?_⟩, ?_⟩
  · intro i; fin_cases i
    · exact ⟨hμ1, hμM.le⟩
    · exact ⟨le_rfl, hM.le⟩
  · intro i j
    fin_cases i <;> cases j with
    | none => simp [x]
    | some σ' => fin_cases σ' <;> simp [x]
  · intro i j hpos
    fin_cases i <;> cases j with
    | none =>
      first
      | (exfalso; simp [x] at hpos; done)
      | (refine ⟨fun i' => ?_, ?_⟩
         · fin_cases i'
           · exact le_rfl
           · show I.bid m 1 none ≤ I.bid m 0 none; rw [b1n, b0n]; exact hμηK
         · show I.effReserve 0 none ≤ I.bid m 0 none; rw [heff, v0n, b0n]; exact hμηK)
    | some σ' =>
      fin_cases σ'
      · first
        | (exfalso; simp [x] at hpos; done)
        | (refine ⟨fun i' => ?_, ?_⟩
           · fin_cases i'
             · exact le_rfl
             · show I.bid m 1 (some 0) ≤ I.bid m 0 (some 0); rw [b10, b00]; linarith
           · show I.effReserve 0 (some 0) ≤ I.bid m 0 (some 0); rw [heff, v00, b00]; exact hμηM)
      · first
        | (exfalso; simp [x] at hpos; done)
        | (refine ⟨fun i' => ?_, ?_⟩
           · fin_cases i'
             · show I.bid m 0 (some 1) ≤ I.bid m 1 (some 1); rw [b01, b11]; exact hμη
             · exact le_rfl
           · show I.effReserve 1 (some 1) ≤ I.bid m 1 (some 1); rw [heff, v11, b11])
  · intro j
    have hs : ∑ i, x i j = 1 := by
      rw [Fin.sum_univ_two]
      cases j with
      | none => rw [x0n, x1n]; norm_num
      | some σ' => fin_cases σ' <;> simp [x]
    exact ⟨hs.le, fun h => absurd h (by rw [hs]; exact lt_irrefl 1)⟩
  · intro i
    fin_cases i
    · show ∑ j, x 0 j * I.price m 0 j ≤ ∑ j, x 0 j * I.val 0 j
      rw [Fintype.sum_option, Fintype.sum_option, Fin.sum_univ_two, Fin.sum_univ_two,
        x0n, x00, x01, p0n, p00, v0n, v00]; simp
    · show ∑ j, x 1 j * I.price m 1 j ≤ ∑ j, x 1 j * I.val 1 j
      rw [Fintype.sum_option, Fintype.sum_option, Fin.sum_univ_two, Fin.sum_univ_two,
        x1n, x10, x11, p11, v11]; simp
  · intro i _
    fin_cases i
    · show ∑ j, x 0 j * I.val 0 j = ∑ j, x 0 j * I.price m 0 j
      rw [Fintype.sum_option, Fintype.sum_option, Fin.sum_univ_two, Fin.sum_univ_two,
        x0n, x00, x01, p0n, p00, v0n, v00]; simp
    · show ∑ j, x 1 j * I.val 1 j = ∑ j, x 1 j * I.price m 1 j
      rw [Fintype.sum_option, Fintype.sum_option, Fin.sum_univ_two, Fin.sum_univ_two,
        x1n, x10, x11, p11, v11]; simp
  · intro hlt hcon
    rcases hcon with h | ⟨σ, hσ, -⟩
    · have := h 0; simp [m] at this; linarith
    · fin_cases σ
      · simp [m] at hσ; linarith
      · simp [m] at hσ; linarith
