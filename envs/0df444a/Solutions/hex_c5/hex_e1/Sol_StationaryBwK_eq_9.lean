-- Prove2me | solution 1 for StationaryBwK.eq_9
-- status  : ACCEPTED   (prove)
-- author  : @patunz
-- created : 2026-12-04T04:40:57.444387+00:00
-- url     : https://prove2.me/submissions/edf99ae8-8a2f-43d5-900c-44dba032627f

import Mathlib
import Definitions.hex_9b.hex_4b.Def_StationaryBwK_Play

open StationaryBwK

theorem solution {Ω : Type*} {d K : ℕ} (T : ℕ) (B : ℝ) (hT : 1 ≤ T) (hB : 0 < B) (hBT : B ≤ T)
    (R : ℕ → Ω → Fin K → ℝ) (C : ℕ → Ω → Fin d → Fin K → ℝ) (A : ℕ → Ω → Fin K) (ω : Ω)
    (hC : ∀ t ∈ Finset.Icc 1 T, ∀ i a, C t ω i a ∈ Set.Icc (0 : ℝ) 1) :
    (⨅ j : Option (Fin d),
        ∑ t ∈ Finset.Icc 1 (stopTime T B C A ω), lagr (rho T B) R C t ω (A t ω) j) =
      ∑ t ∈ Finset.Icc 1 (stopTime T B C A ω), R t ω (A t ω) +
        ⨅ j : Option (Fin d),
          ∑ t ∈ Finset.Icc 1 (stopTime T B C A ω), penalty (rho T B) C t ω (A t ω) j ∧
    (⨅ j : Option (Fin d),
        ∑ t ∈ Finset.Icc 1 (stopTime T B C A ω), lagr (rho T B) R C t ω (A t ω) j) ≤
      rew T B R C A ω - ((T : ℝ) - (stopTime T B C A ω : ℝ)) + 1 / rho T B := by
  obtain ⟨τ, hτ⟩ : ∃ τ, τ = stopTime T B C A ω := ⟨_, rfl⟩
  have hrew : rew T B R C A ω = ∑ t ∈ Finset.Icc 1 τ, R t ω (A t ω) := by rw [rew, ← hτ]
  rw [hrew, ← hτ]
  have hTpos : (0 : ℝ) < T := by exact_mod_cast hT
  obtain ⟨ρ, hρdef⟩ : ∃ ρ, ρ = rho T B := ⟨_, rfl⟩
  rw [← hρdef]
  have hρ : 0 < ρ := by rw [hρdef, rho]; exact div_pos hB hTpos
  have hBρ : B / ρ = T := by rw [hρdef, rho]; field_simp
  have hsum : ∀ j, ∑ t ∈ Finset.Icc 1 τ, lagr ρ R C t ω (A t ω) j =
      ∑ t ∈ Finset.Icc 1 τ, R t ω (A t ω) + ∑ t ∈ Finset.Icc 1 τ, penalty ρ C t ω (A t ω) j :=
    fun j => by simp only [lagr]; rw [Finset.sum_add_distrib]
  simp only [hsum]
  have hbdd : ∀ f : Option (Fin d) → ℝ, BddBelow (Set.range f) :=
    fun f => (Set.finite_range f).bddBelow
  refine ⟨?_, ?_⟩
  · apply le_antisymm
    · obtain ⟨j0, hj0⟩ := exists_eq_ciInf_of_finite
        (f := fun j : Option (Fin d) => ∑ t ∈ Finset.Icc 1 τ, penalty ρ C t ω (A t ω) j)
      rw [← hj0]
      exact ciInf_le (hbdd _) j0
    · refine le_ciInf (fun j => ?_)
      have := ciInf_le
        (hbdd (fun j : Option (Fin d) => ∑ t ∈ Finset.Icc 1 τ, penalty ρ C t ω (A t ω) j)) j
      linarith
  · have h3 : ((Finset.Icc 1 T).filter
        (fun t => ∀ i : Fin d, ∑ τ ∈ Finset.Icc 1 t, C τ ω i (A τ ω) ≤ B)).sup id = τ := by
      rw [hτ, stopTime]
    have hτT : τ ≤ T := by
      rw [← h3]
      exact Finset.sup_le (fun t ht => (Finset.mem_Icc.mp (Finset.mem_filter.mp ht).1).2)
    rcases Nat.lt_or_ge τ T with hlt | hge
    · have hmem : τ + 1 ∈ Finset.Icc 1 T := Finset.mem_Icc.mpr ⟨by omega, by omega⟩
      have hex : ∃ i : Fin d, B < ∑ t ∈ Finset.Icc 1 (τ + 1), C t ω i (A t ω) := by
        by_contra hcon
        push_neg at hcon
        have h1 : (τ + 1) ∈ (Finset.Icc 1 T).filter
            (fun t => ∀ i : Fin d, ∑ τ ∈ Finset.Icc 1 t, C τ ω i (A τ ω) ≤ B) :=
          Finset.mem_filter.mpr ⟨hmem, hcon⟩
        have h2 := Finset.le_sup (f := id) h1
        rw [h3] at h2
        simp at h2
      obtain ⟨i, hi⟩ := hex
      rw [Finset.sum_Icc_succ_top (by omega)] at hi
      have hc1 := (hC (τ + 1) hmem i (A (τ + 1) ω)).2
      refine le_trans (ciInf_le (hbdd _) (some i)) ?_
      obtain ⟨S, hS⟩ : ∃ S, S = ∑ t ∈ Finset.Icc 1 τ, C t ω i (A t ω) := ⟨_, rfl⟩
      rw [← hS] at hi
      have hpen : ∑ t ∈ Finset.Icc 1 τ, penalty ρ C t ω (A t ω) (some i) =
          (1 / ρ) * ((τ : ℝ) * ρ - S) := by
        simp only [penalty]
        rw [← Finset.mul_sum, Finset.sum_sub_distrib, Finset.sum_const, Nat.card_Icc, ← hS]
        simp
      rw [hpen]
      have e : (1 / ρ) * ((τ : ℝ) * ρ - S) = τ - S / ρ := by field_simp
      have h5 : B / ρ - 1 / ρ ≤ S / ρ := by
        rw [← sub_div]
        exact div_le_div_of_nonneg_right (by linarith) hρ.le
      rw [e]
      linarith
    · have hτeq : τ = T := le_antisymm hτT hge
      refine le_trans (ciInf_le (hbdd _) none) ?_
      have h0 : ∑ t ∈ Finset.Icc 1 τ, penalty ρ C t ω (A t ω) (none : Option (Fin d)) = 0 := by
        simp [penalty]
      rw [h0, hτeq]
      have : 0 < 1 / ρ := by positivity
      linarith
