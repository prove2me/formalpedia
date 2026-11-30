-- Prove2me | solution 1 for DirectedGlobalMincut.Sampling.one_respect_minimal_global_cuts
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-29T14:59:21.342461+00:00
-- url     : https://prove2.me/submissions/376a4494-7019-48da-901f-7dd2d248f03f

import Mathlib
import Theorems.hex_4d.hex_d4.Thm_DirectedGlobalMincut_Sampling_one_respect_family_union_bound
import Theorems.hex_c0.hex_e1.Thm_DirectedGlobalMincut_Sampling_minimal_global_min_cuts_structure

open Classical
open DirectedGlobalMincut.Sampling

theorem solution {n m : ℕ} (G : Graph n m) (r : Fin n) (w : Fin m → ℝ) (hw : ∀ e, 0 ≤ w e)
    (q : Fin m → ℝ) (κ : Finset (Fin m) → PMF (Finset (Fin m)))
    (hκT : ∀ T, IsTree G r T → ∀ T' ∈ (κ T).support, IsTree G r T')
    (hκE : ∀ T, IsTree G r T → ∀ e,
      ∑ T', ((κ T) T').toReal * incidence T' e ≤ (incidence T e + q e) / 2)
    (hq : ∀ S, IsMinimumCut G w S → ∑ e ∈ G.enteringArcs S, q e ≤ 1)
    (T₀ : Finset (Fin m)) (hT₀ : IsTree G r T₀) (t : ℕ) :
    ∑ T, (((fun μ => μ.bind κ)^[t] (PMF.pure T₀)) T).toReal *
      (if ∃ S, IsMinimumCut G w S ∧ (∀ S', IsMinimumCut G w S' → S' ⊆ S → S' = S) ∧
          r ∉ S ∧ ¬ OneRespects G T S then 1 else 0) ≤
      ((n : ℝ) - 1) * ((2 : ℝ)⁻¹ ^ t * ((n : ℝ) - 2)) := by
  set M := Finset.univ.filter (fun S : Finset (Fin n) => IsMinimumCut G w S ∧
      ∀ S', IsMinimumCut G w S' → S' ⊆ S → S' = S) with hM
  set F := M.filter (fun S => r ∉ S) with hF
  have hFc : F.card ≤ n - 1 := (minimal_global_min_cuts_structure G w hw).2 r
  have hFp : ∀ S ∈ F, IsRootedCut r S ∧ ∑ e ∈ G.enteringArcs S, q e ≤ 1 := by
    intro S hS
    have h1 := Finset.mem_filter.1 hS
    have h2 := (Finset.mem_filter.1 h1.1).2
    exact ⟨⟨h2.1.1.1, h1.2⟩, hq S h2.1⟩
  have hb := one_respect_family_union_bound G r q κ hκT hκE T₀ hT₀ t F hFp
  have hiff : ∀ T, (∃ S ∈ F, ¬ OneRespects G T S) ↔
      (∃ S, IsMinimumCut G w S ∧ (∀ S', IsMinimumCut G w S' → S' ⊆ S → S' = S) ∧
          r ∉ S ∧ ¬ OneRespects G T S) := by
    intro T
    simp only [hF, hM, Finset.mem_filter, Finset.mem_univ, true_and]
    constructor
    · rintro ⟨S, ⟨⟨a, b⟩, c⟩, d⟩; exact ⟨S, a, b, c, d⟩
    · rintro ⟨S, a, b, c, d⟩; exact ⟨S, ⟨⟨a, b⟩, c⟩, d⟩
  simp_rw [← hiff]
  refine hb.trans ?_
  rcases Nat.lt_or_ge n 2 with hn | hn
  · have hF0 : F.card = 0 := by omega
    rw [hF0, Nat.cast_zero, zero_mul]
    have h0 : 1 ≤ n := Fin.pos r
    have : (n : ℝ) = 1 := by exact_mod_cast (by omega : n = 1)
    rw [this]; ring_nf; rfl
  · apply mul_le_mul_of_nonneg_right
    · have : ((F.card : ℕ) : ℝ) ≤ ((n - 1 : ℕ) : ℝ) := by exact_mod_cast hFc
      rwa [Nat.cast_sub (by omega : 1 ≤ n), Nat.cast_one] at this
    · have : (2 : ℝ) ≤ n := by exact_mod_cast hn
      have : (0 : ℝ) ≤ (2 : ℝ)⁻¹ ^ t := by positivity
      nlinarith
