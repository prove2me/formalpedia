-- Prove2me | solution 1 for SymNormLoad.lemma_2_6
-- status  : ACCEPTED   (prove)
-- author  : @dbenbenn
-- created : 2026-12-01T23:54:12.298004+00:00
-- url     : https://prove2.me/submissions/2553c135-e58d-4d6a-ad19-1543fe220f32

import Mathlib
import Definitions.hex_ab.hex_48.Def_SymNormLoad_IsMonotoneSymmetricNorm
import Definitions.hex_1e.hex_44.Def_SymNormLoad_IsLoadTransform
import Definitions.hex_42.hex_30.Def_SymNormLoad_loadVec
import Definitions.hex_cb.hex_e1.Def_SymNormLoad_Phi__cbe170
import Definitions.hex_8a.hex_8b.Def_SymNormLoad_greedyLoad
import Theorems.hex_1e.hex_b5.Thm_SymNormLoad_lemma_2_5

section
namespace SymNormLoad.Dev.Lem26

open Function

theorem phi_update {M : ℕ} (h : ℝ → ℝ) (x : Fin M → ℝ) (i : Fin M) (b : ℝ) :
    Phi h (update x i (x i + b)) - Phi h x = pen h (x i + b) - pen h (x i) := by
  unfold Phi
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i),
    ← Finset.add_sum_erase _ (fun k => pen h (x k)) (Finset.mem_univ i)]
  have : ∑ k ∈ Finset.univ.erase i, pen h (update x i (x i + b) k)
      = ∑ k ∈ Finset.univ.erase i, pen h (x k) := by
    apply Finset.sum_congr rfl
    intro k hk
    rw [update_of_ne (Finset.ne_of_mem_erase hk)]
  rw [this]
  simp
  ring

theorem step_props {M : ℕ} (hM : 2 ≤ M) (h : ℝ → ℝ) (L q : Fin M → ℝ) :
    ∃ i0 : Fin M, greedyStep h L q = update L i0 (L i0 + q i0) ∧
      ∀ i, greedyCost h L q i0 ≤ greedyCost h L q i := by
  have : Nonempty (Fin M) := ⟨⟨0, by omega⟩⟩
  obtain ⟨m, -, hm⟩ := Finset.exists_min_image Finset.univ (greedyCost h L q) Finset.univ_nonempty
  have hS : (greedyArgmin h L q).Nonempty := by
    refine ⟨m, ?_⟩
    simp only [greedyArgmin, Finset.mem_filter, Finset.mem_univ, true_and]
    intro i'
    exact hm i' (Finset.mem_univ _)
  refine ⟨(greedyArgmin h L q).min' hS, ?_, ?_⟩
  · unfold greedyStep
    rw [dif_pos hS]
  · intro i
    have := Finset.min'_mem (greedyArgmin h L q) hS
    simp only [greedyArgmin, Finset.mem_filter, Finset.mem_univ, true_and] at this
    exact this i

theorem step_ge {M : ℕ} (hM : 2 ≤ M) (h : ℝ → ℝ) (L q : Fin M → ℝ) (hq : 0 ≤ q) :
    L ≤ greedyStep h L q := by
  obtain ⟨i0, he, -⟩ := step_props hM h L q
  rw [he]
  intro k
  by_cases hk : k = i0
  · subst hk
    simp
    exact hq k
  · rw [update_of_ne hk]

theorem prefix_nonneg {N M : ℕ} (hM : 2 ≤ M) (h : ℝ → ℝ) (p : Fin N → Fin M → ℝ)
    (hp : ∀ j i, 0 ≤ p j i) (n : ℕ) : 0 ≤ greedyLoadPrefix h p n := by
  induction n with
  | zero => simp [greedyLoadPrefix]
  | succ n ih =>
    simp only [greedyLoadPrefix]
    split_ifs with hn
    · exact ih.trans (step_ge hM h _ _ (fun i => hp _ i))
    · exact ih

theorem prefix_mono {N M : ℕ} (hM : 2 ≤ M) (h : ℝ → ℝ) (p : Fin N → Fin M → ℝ)
    (hp : ∀ j i, 0 ≤ p j i) {n m : ℕ} (hnm : n ≤ m) :
    greedyLoadPrefix h p n ≤ greedyLoadPrefix h p m := by
  induction m, hnm using Nat.le_induction with
  | base => exact le_rfl
  | succ m _ ih =>
    refine ih.trans ?_
    simp only [greedyLoadPrefix]
    split_ifs with hn
    · exact step_ge hM h _ _ (fun i => hp _ i)
    · exact le_rfl

/-- partial offline loads -/
noncomputable def zpart {N M : ℕ} (p : Fin N → Fin M → ℝ) (σ : Fin N → Fin M) (n : ℕ) :
    Fin M → ℝ :=
  fun i => ∑ j : Fin N, if j.val < n ∧ σ j = i then p j i else 0

theorem zpart_zero {N M : ℕ} (p : Fin N → Fin M → ℝ) (σ : Fin N → Fin M) :
    zpart p σ 0 = 0 := by
  funext i
  simp [zpart]

theorem zpart_N {N M : ℕ} (p : Fin N → Fin M → ℝ) (σ : Fin N → Fin M) :
    zpart p σ N = loadVec p σ := by
  funext i
  simp only [zpart, loadVec, Finset.sum_filter]
  apply Finset.sum_congr rfl
  intro j _
  simp [j.isLt]

theorem zpart_nonneg {N M : ℕ} (p : Fin N → Fin M → ℝ) (hp : ∀ j i, 0 ≤ p j i)
    (σ : Fin N → Fin M) (n : ℕ) : 0 ≤ zpart p σ n := by
  intro i
  apply Finset.sum_nonneg
  intro j _
  split_ifs
  · exact hp _ _
  · exact le_rfl

theorem zpart_succ {N M : ℕ} (p : Fin N → Fin M → ℝ) (σ : Fin N → Fin M) {n : ℕ} (hn : n < N) :
    zpart p σ (n + 1) = update (zpart p σ n) (σ ⟨n, hn⟩)
      (zpart p σ n (σ ⟨n, hn⟩) + p ⟨n, hn⟩ (σ ⟨n, hn⟩)) := by
  funext i
  have h1 : zpart p σ (n + 1) i = zpart p σ n i +
      ∑ j : Fin N, if j.val = n ∧ σ j = i then p j i else 0 := by
    unfold zpart
    rw [← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro j _
    by_cases hs : σ j = i
    · by_cases hj : j.val = n
      · have : ¬ j.val < n := by omega
        simp [hs, hj, this]
      · by_cases hj2 : j.val < n
        · have : j.val < n + 1 := by omega
          simp [hs, hj, hj2, this]
        · have : ¬ j.val < n + 1 := by omega
          simp [hs, hj, hj2, this]
    · simp [hs]
  have h2 : (∑ j : Fin N, if j.val = n ∧ σ j = i then p j i else 0)
      = if σ ⟨n, hn⟩ = i then p ⟨n, hn⟩ i else 0 := by
    rw [Finset.sum_eq_single ⟨n, hn⟩]
    · simp
    · intro j _ hj
      have : j.val ≠ n := fun e => hj (Fin.ext e)
      simp [this]
    · simp
  rw [h1, h2]
  by_cases hi : i = σ ⟨n, hn⟩
  · subst hi
    simp
  · rw [update_of_ne hi]
    have : σ ⟨n, hn⟩ ≠ i := fun e => hi e.symm
    simp [this]

theorem main {M : ℕ} (hM : 2 ≤ M) (Ψ : (Fin M → ℝ) → ℝ)
    (hΨ : IsMonotoneSymmetricNorm Ψ) (h : ℝ → ℝ) (hh : IsLoadTransform Ψ h)
    (N : ℕ) (p : Fin N → Fin M → ℝ) (hp : ∀ j i, 0 ≤ p j i) (σ : Fin N → Fin M) :
    ∀ n, n ≤ N → Phi h (greedyLoadPrefix h p n) - Phi h (greedyLoadPrefix h p 0) ≤
      Phi h (greedyLoad h p + zpart p σ n) - Phi h (greedyLoad h p) := by
  have h25 := SymNormLoad.lemma_2_5 M hM Ψ hΨ h hh
  intro n
  induction n with
  | zero =>
    intro _
    simp [zpart_zero]
  | succ n ih =>
    intro hn'
    have hn : n < N := hn'
    have ih' := ih hn.le
    -- greedy step
    have hstep : Phi h (greedyLoadPrefix h p (n + 1)) - Phi h (greedyLoadPrefix h p n) ≤
        pen h (greedyLoadPrefix h p n (σ ⟨n, hn⟩) + p ⟨n, hn⟩ (σ ⟨n, hn⟩)) -
          pen h (greedyLoadPrefix h p n (σ ⟨n, hn⟩)) := by
      have e : greedyLoadPrefix h p (n + 1) =
          greedyStep h (greedyLoadPrefix h p n) (p ⟨n, hn⟩) := by
        simp only [greedyLoadPrefix, dif_pos hn]
      rw [e]
      obtain ⟨i0, he, hmin⟩ := step_props hM h (greedyLoadPrefix h p n) (p ⟨n, hn⟩)
      rw [he, phi_update]
      exact hmin (σ ⟨n, hn⟩)
    -- offline step
    set i := σ ⟨n, hn⟩ with hi
    set x := greedyLoad h p + zpart p σ n with hx
    have hz : greedyLoad h p + zpart p σ (n + 1) =
        update x i (x i + p ⟨n, hn⟩ i) := by
      rw [zpart_succ p σ hn, ← hi]
      funext k
      by_cases hk : k = i
      · rw [hk]
        simp [hx]
        ring
      · simp [update_of_ne hk, hx]
    have hoff : Phi h (greedyLoad h p + zpart p σ (n + 1)) - Phi h x =
        pen h (x i + p ⟨n, hn⟩ i) - pen h (x i) := by
      rw [hz, phi_update]
    -- monotone increment
    have hL0 : 0 ≤ greedyLoadPrefix h p n i := prefix_nonneg hM h p hp n i
    have hle : greedyLoadPrefix h p n i ≤ x i := by
      have a := prefix_mono hM h p hp (show n ≤ N from hn.le) i
      have b : 0 ≤ zpart p σ n i := zpart_nonneg p hp σ n i
      simp only [hx, Pi.add_apply]
      unfold greedyLoad
      linarith
    have hmon := h25.2.2.2 (p ⟨n, hn⟩ i) (hp _ _) hL0 (le_trans hL0 hle) hle
    simp only [pen] at hstep hoff ⊢
    simp only at hmon
    linarith

end SymNormLoad.Dev.Lem26

namespace SymNormLoad

theorem chk_lemma_2_6 (M : ℕ) (hM : 2 ≤ M) (Ψ : (Fin M → ℝ) → ℝ)
    (hΨ : IsMonotoneSymmetricNorm Ψ) (h : ℝ → ℝ) (hh : IsLoadTransform Ψ h)
    (N : ℕ) (p : Fin N → Fin M → ℝ) (hp : ∀ j i, 0 ≤ p j i) (σ : Fin N → Fin M) :
    Phi h (greedyLoad h p) - M ≤
      Phi h (greedyLoad h p + loadVec p σ) - Phi h (greedyLoad h p) := by
  have := Dev.Lem26.main hM Ψ hΨ h hh N p hp σ N le_rfl
  rw [Dev.Lem26.zpart_N] at this
  have h0 : Phi h (greedyLoadPrefix h p 0) = M := by
    simp [greedyLoadPrefix, Phi, pen, hh.1]
  unfold greedyLoad at *
  linarith

end SymNormLoad
end

theorem solution : type_of% @SymNormLoad.chk_lemma_2_6 := @SymNormLoad.chk_lemma_2_6
