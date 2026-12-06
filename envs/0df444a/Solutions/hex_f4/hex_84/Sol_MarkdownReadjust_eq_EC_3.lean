-- Prove2me | solution 1 for MarkdownReadjust.eq_EC_3
-- status  : ACCEPTED   (prove)
-- author  : @max
-- created : 2026-12-05T23:05:00.82873+00:00
-- url     : https://prove2.me/submissions/86e7c6cd-9358-4c3d-bb29-f5b2853ea03e

import Mathlib
import Definitions.hex_99.hex_bc.Def_MarkdownReadjust_Model
import Definitions.hex_ad.hex_3e.Def_MarkdownReadjust_rhoD
import Definitions.hex_39.hex_a9.Def_MarkdownReadjust_tgrid
import Definitions.hex_71.hex_2f.Def_MarkdownReadjust_eta
import Definitions.hex_88.hex_77.Def_MarkdownReadjust_seqPoissonLaw
import Definitions.hex_10.hex_f0.Def_MarkdownReadjust_hatLaw
import Definitions.hex_b6.hex_a1.Def_MarkdownReadjust_goodEvent
import Definitions.hex_b7.hex_ec.Def_MarkdownReadjust_InSetting

open MarkdownReadjust

theorem solution (M : Model) (α : ℝ) (N x : ℕ) (τ : ℝ) (h : InSetting M α N x τ) :
    ∀ ω ∈ goodEvent M α N x τ, ∀ n : ℕ, n ≤ N →
      rhoHat M α N x τ (pathExt ω) n
          = rhoD M x τ - eta M.lam α x τ N n
            - ∑ m ∈ Finset.range n,
                DeltaHat M α N x τ (pathExt ω) m / (M.lam * (τ - tgrid x τ N (m + 1))) ∧
        0 < rhoHat M α N x τ (pathExt ω) n := by
  obtain ⟨hx, hτ, hN, -, -, hη0, -⟩ := h
  intro ω hω
  set w := pathExt ω
  set E : ℕ → ℝ := fun n => rhoD M x τ - eta M.lam α x τ N n
    - ∑ m ∈ Finset.range n, DeltaHat M α N x τ w m / (M.lam * (τ - tgrid x τ N (m + 1))) with hE
  have hacc : ∀ n, (procState M α N x τ (fun d _ => d) w n).2.1
      = ∑ m ∈ Finset.range n, DeltaHat M α N x τ w m / (M.lam * (τ - tgrid x τ N (m + 1))) := by
    intro n
    induction n with
    | zero => simp [procState]
    | succ n ih =>
      rw [Finset.sum_range_succ, ← ih]
      simp only [procState, DeltaHat, rhoHat, procRhoAt]
  have hfst : ∀ n, (procState M α N x τ (fun d _ => d) w (n + 1)).1 = rhoHat M α N x τ w n := by
    intro n; rfl
  have hproj : ∀ z : ℝ, z ∈ Set.Ioo (0 : ℝ) 1 → proj z = z := by
    intro z hz; simp only [proj]; rw [min_eq_left hz.2.le, max_eq_right hz.1.le]
  -- E 0 ∈ (0,1)
  have hE0 : E 0 ∈ Set.Ioo (0 : ℝ) 1 := by
    have hlt : rhoD M x τ < 1 := lt_of_le_of_lt (min_le_right _ _) M.rhoStar_mem.2
    have heta : 0 ≤ eta M.lam α x τ N 0 := by
      have hlog : 0 ≤ Real.log ((x : ℝ) + 1) := Real.log_nonneg (by linarith)
      unfold eta
      have : (0 : ℕ) < N := by omega
      simp only [this, if_true, Finset.range_zero, Finset.sum_empty, sub_zero]
      positivity
    simp only [hE, Finset.range_zero, Finset.sum_empty, sub_zero]
    exact ⟨by linarith, by linarith⟩
  have key : ∀ n, n ≤ N → rhoHat M α N x τ w n = E n := by
    intro n
    induction n with
    | zero =>
      intro _
      simp only [rhoHat, procRhoAt, procRho, if_true]
      have h0 := hproj _ hE0
      simpa [hE] using h0
    | succ n ih =>
      intro hn
      have ihn := ih (by omega)
      obtain ⟨h1, h2⟩ := hω (n + 1) (by omega) hn
      simp only [Nat.add_sub_cancel] at h1
      have hEn : E (n + 1) ∈ Set.Ioo (0 : ℝ) 1 := h2
      have hgt : E n < E (n + 1) := by
        simp only [hE, Finset.sum_range_succ]
        linarith
      simp only [rhoHat, procRhoAt, procRho, Nat.succ_ne_zero, if_false, hacc]
      rw [hfst, ihn, hproj _ hEn]
      exact max_eq_left hgt.le
  intro n hn
  refine ⟨key n hn, ?_⟩
  rw [key n hn]
  rcases Nat.eq_zero_or_pos n with rfl | hpos
  · exact hE0.1
  · exact (hω n hpos hn).2.1
