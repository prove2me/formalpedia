-- Prove2me | solution 1 for LPAllocRM.lpPolicy_admissible
-- status  : ACCEPTED   (prove)
-- author  : @max
-- created : 2026-12-05T23:24:47.016748+00:00
-- url     : https://prove2.me/submissions/c21207ad-0ccd-481d-9056-7aeb00115af2

import Mathlib
import Definitions.hex_5e.hex_fc.Def_LPAllocRM_IsLPOptimal
import Definitions.hex_3d.hex_ee.Def_LPAllocRM_IsScaledFamily
import Definitions.hex_49.hex_f0.Def_LPAllocRM_lpPolicy
import Definitions.hex_4a.hex_b4.Def_LPAllocRM_revenue
import Definitions.hex_97.hex_3c.Def_LPAllocRM_value
import Definitions.hex_f8.hex_49.Def_LPAllocRM_Admissible
open MeasureTheory Filter Topology Matrix

namespace LPAllocRM

theorem nrb_le_arrivalTime {n : ℕ} {τ : ℝ} {d : ℝ → Fin n → ℕ} (hd : IsArrivalPath τ d)
    (j : Fin n) (i : ℕ) (hi1 : 1 ≤ i) (hi : i ≤ d τ j) : i ≤ d (arrivalTime d j i) j := by
  obtain ⟨h0, -, hrc, -, -⟩ := hd
  have hne : ({t : ℝ | i ≤ d t j}).Nonempty := ⟨τ, hi⟩
  have hbdd : BddBelow {t : ℝ | i ≤ d t j} := by
    refine ⟨0, fun t ht => ?_⟩
    by_contra hlt
    have := h0 t (le_of_lt (not_le.mp hlt))
    simp only [Set.mem_ofPred_eq, this, Pi.zero_apply] at ht
    omega
  obtain ⟨ε, hε, hconst⟩ := hrc (arrivalTime d j i)
  obtain ⟨t, ht, htlt⟩ := exists_lt_of_csInf_lt hne (lt_add_of_pos_right (sInf {t : ℝ | i ≤ d t j}) hε)
  have hle : arrivalTime d j i ≤ t := csInf_le hbdd ht
  have := hconst t ⟨hle, htlt⟩
  simp only [Set.mem_ofPred_eq] at ht
  rw [this] at ht
  exact ht

theorem nrb_accepted_le {n : ℕ} {τ : ℝ} {d : ℝ → Fin n → ℕ} (hd : IsArrivalPath τ d)
    (y : Fin n → ℝ) (j : Fin n) (hy : 0 ≤ y j) : (accepted τ (lpPolicy y) d j : ℝ) ≤ y j := by
  have hsub : (Finset.Icc 1 (d τ j)).filter
      (fun i => lpPolicy y (arrivalTime d j i) (fun s => d s.1) j = true) ⊆
      Finset.Icc 1 ⌊y j⌋₊ := by
    intro i hi
    simp only [Finset.mem_filter, Finset.mem_Icc, lpPolicy, decide_eq_true_eq] at hi
    obtain ⟨⟨h1, h2⟩, h3⟩ := hi
    have h4 := nrb_le_arrivalTime hd j i h1 h2
    have h5 : (i : ℝ) ≤ y j := le_trans (by exact_mod_cast h4) h3
    simp only [Finset.mem_Icc]
    exact ⟨h1, Nat.le_floor h5⟩
  have hc := Finset.card_le_card hsub
  simp only [Nat.card_Icc, Nat.add_sub_cancel] at hc
  unfold accepted
  calc ((Finset.filter _ (Finset.Icc 1 (d τ j))).card : ℝ) ≤ (⌊y j⌋₊ : ℝ) := by exact_mod_cast hc
    _ ≤ y j := Nat.floor_le hy

theorem lpa_arrival_le {n : ℕ} {τ : ℝ} {d : ℝ → Fin n → ℕ} (hd : IsArrivalPath τ d)
    (j : Fin n) (i : ℕ) (hi1 : 1 ≤ i) : d (arrivalTime d j i) j ≤ i := by
  obtain ⟨h0, hmono, -, -, hsimple⟩ := hd
  set T := arrivalTime d j i with hT
  have hbdd : BddBelow {t : ℝ | i ≤ d t j} := by
    refine ⟨0, fun t ht => ?_⟩
    by_contra hlt
    have := h0 t (le_of_lt (not_le.mp hlt))
    simp only [Set.mem_ofPred_eq, this, Pi.zero_apply] at ht
    omega
  obtain ⟨ε, hε, hsum⟩ := hsimple T
  set s := T - ε / 2
  have hs : s ∈ Set.Ioo (T - ε) T := ⟨by simp only [s]; linarith, by simp only [s]; linarith⟩
  have hsj : d s j < i := by
    by_contra hge
    have : T ≤ s := csInf_le hbdd (not_lt.mp hge)
    linarith [hs.2]
  have hst : s ≤ T := hs.2.le
  have hle : ∀ l, d s l ≤ d T l := fun l => hmono hst l
  have h1 := hsum s hs
  have hsplit : ∀ e : Fin n → ℕ, ∑ l, e l = e j + ∑ l ∈ Finset.univ.erase j, e l := fun e =>
    (Finset.add_sum_erase _ _ (Finset.mem_univ j)).symm
  have h2 : ∑ l ∈ Finset.univ.erase j, d s l ≤ ∑ l ∈ Finset.univ.erase j, d T l :=
    Finset.sum_le_sum fun l _ => hle l
  rw [hsplit (d T), hsplit (d s)] at h1
  omega

theorem lpa_accepted_eq {n : ℕ} {τ : ℝ} {d : ℝ → Fin n → ℕ} (hd : IsArrivalPath τ d)
    (y : Fin n → ℝ) (j : Fin n) : accepted τ (lpPolicy y) d j = min (d τ j) ⌊y j⌋₊ := by
  have hset : (Finset.Icc 1 (d τ j)).filter
      (fun i => lpPolicy y (arrivalTime d j i) (fun s => d s.1) j = true) =
      Finset.Icc 1 (min (d τ j) ⌊y j⌋₊) := by
    ext i
    simp only [Finset.mem_filter, Finset.mem_Icc, lpPolicy, decide_eq_true_eq, le_min_iff]
    constructor
    · rintro ⟨⟨h1, h2⟩, h3⟩
      have h4 := nrb_le_arrivalTime hd j i h1 h2
      have h5 : (i : ℝ) ≤ y j := le_trans (by exact_mod_cast h4) h3
      exact ⟨h1, h2, (Nat.le_floor_iff' (by omega)).mpr h5⟩
    · rintro ⟨h1, h2, h3⟩
      refine ⟨⟨h1, h2⟩, ?_⟩
      have h4 := lpa_arrival_le hd j i h1
      have h5 : (i : ℝ) ≤ y j := (Nat.le_floor_iff' (by omega)).mp h3
      exact le_trans (by exact_mod_cast h4) h5
  unfold accepted
  rw [hset, Nat.card_Icc, Nat.add_sub_cancel]

end LPAllocRM

open LPAllocRM in
theorem solution {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) (c : Fin m → ℝ) (f : Fin n → ℝ) (τ : ℝ)
    (μ : Fin n → ℝ) (xstar : Fin n → ℝ)
    (hc : ∀ i, 0 < c i) (hA : ∀ i j, 0 ≤ A i j) (hτ : 0 < τ)
    (hx : IsLPOptimal A c μ f xstar)
    {Ω : ℕ+ → Type*} [∀ k, MeasurableSpace (Ω k)] (P : ∀ k, Measure (Ω k))
    [∀ k, IsProbabilityMeasure (P k)] (D : ∀ k, Ω k → ℝ → Fin n → ℕ)
    (hD : IsScaledFamily τ μ P D)
    (k : ℕ+) :
    Admissible A (((k : ℕ) : ℝ) • c) τ (P k) (D k) (lpPolicy (((k : ℕ) : ℝ) • xstar)) := by
  have hk : (0 : ℝ) < ((k : ℕ) : ℝ) := by exact_mod_cast k.pos
  obtain ⟨⟨hAx, hx0, -⟩, -⟩ := hx
  refine ⟨fun j => ?_, ?_⟩
  · have hmeas : Measurable fun ω =>
        ((min (D k ω τ j) ⌊(((k : ℕ) : ℝ) • xstar) j⌋₊ : ℕ) : ℝ) :=
      (measurable_from_nat (f := fun a : ℕ =>
        ((min a ⌊(((k : ℕ) : ℝ) • xstar) j⌋₊ : ℕ) : ℝ))).comp (hD.measurable k τ j)
    refine hmeas.aemeasurable.congr ?_
    filter_upwards [hD.path k] with ω hω
    rw [lpa_accepted_eq hω]
  · filter_upwards [hD.path k] with ω hω i
    have hN : ∀ j, (accepted τ (lpPolicy (((k : ℕ) : ℝ) • xstar)) (D k ω) j : ℝ) ≤
        ((k : ℕ) : ℝ) * xstar j := fun j =>
      nrb_accepted_le hω _ j (by simp only [Pi.smul_apply, smul_eq_mul]; exact mul_nonneg hk.le (hx0 j))
    calc ∑ j, A i j * (accepted τ (lpPolicy (((k : ℕ) : ℝ) • xstar)) (D k ω) j : ℝ)
        ≤ ∑ j, A i j * (((k : ℕ) : ℝ) * xstar j) :=
          Finset.sum_le_sum fun j _ => mul_le_mul_of_nonneg_left (hN j) (hA i j)
      _ = ((k : ℕ) : ℝ) * (A *ᵥ xstar) i := by
          simp only [mulVec, dotProduct, Finset.mul_sum]
          exact Finset.sum_congr rfl fun j _ => by ring
      _ ≤ (((k : ℕ) : ℝ) • c) i := by
          rw [Pi.smul_apply, smul_eq_mul]
          exact mul_le_mul_of_nonneg_left (hAx i) hk.le
