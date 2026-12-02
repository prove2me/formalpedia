-- Prove2me | solution 1 for TIEMaximin.lemma_2_8
-- status  : ACCEPTED   (prove)
-- author  : @martelus trismortuus
-- created : 2026-12-02T00:23:35.86222+00:00
-- url     : https://prove2.me/submissions/00baf332-08d5-4826-8c3e-2e7fd252b777

import Mathlib
import Mathlib.Tactic
set_option maxHeartbeats 1000000

namespace TIEMaximin

open Finset

/-- **Lemma 2.8, the rounded-prefix lemma** (p.9). Let `v_1 ≥ ⋯ ≥ v_m ≥ 0`, `0 ≤ w_j ≤ 1`, and `S ⊆
{1, …, m}`. (1) If `|S ∩ {1..t}| ≤ ⌈Σ_{j≤t} w_j⌉` for every `t = 1, …, m`, then `Σ_{j∈S} v_j ≤ Σ_j
w_j v_j + v_1`. (2) If `|S ∩ {1..t}| ≥ ⌊Σ_{j≤t} w_j⌋` for every `t`, then `Σ_{j∈S} v_j ≥ Σ_j w_j
v_j − v_1`. If all weights are multiples of `1/k` for a positive integer `k`, the error `v_1` can
be replaced by `(1 − 1/k) v_1`.

arXiv:2609.35670, version of 2026-11-03, sha256 4e68de70…, Lemma 2.8, p.9.

**Formalization Note.** Items are `Fin m`, 0-based, so `v_1` is `v ⟨0, hm⟩`; `0 < m` is needed for
`v_1` to exist. The prefix `{1, …, t}` is `{j | j.val < t}`. "Multiple of `1/k`" with `0 ≤ w_j` is
`w_j = c/k` for a natural number `c`. -/
theorem _root_.solution {m : ℕ} (hm : 0 < m) (v w : Fin m → ℝ) (hv : Antitone v) (hv0 : ∀ j, 0 ≤ v j)
    (hw : ∀ j, 0 ≤ w j ∧ w j ≤ 1) (S : Finset (Fin m)) :
    ((∀ t, 1 ≤ t → t ≤ m →
        ((#{j ∈ S | j.val < t} : ℕ) : ℤ) ≤ ⌈∑ j with j.val < t, w j⌉) →
      ∑ j ∈ S, v j ≤ ∑ j, w j * v j + v ⟨0, hm⟩) ∧
    ((∀ t, 1 ≤ t → t ≤ m →
        ⌊∑ j with j.val < t, w j⌋ ≤ ((#{j ∈ S | j.val < t} : ℕ) : ℤ)) →
      ∑ j, w j * v j - v ⟨0, hm⟩ ≤ ∑ j ∈ S, v j) ∧
    ∀ k : ℕ, 0 < k → (∀ j, ∃ c : ℕ, w j = (c : ℝ) / (k : ℝ)) →
      ((∀ t, 1 ≤ t → t ≤ m →
          ((#{j ∈ S | j.val < t} : ℕ) : ℤ) ≤ ⌈∑ j with j.val < t, w j⌉) →
        ∑ j ∈ S, v j ≤ ∑ j, w j * v j + (1 - 1 / (k : ℝ)) * v ⟨0, hm⟩) ∧
      ((∀ t, 1 ≤ t → t ≤ m →
          ⌊∑ j with j.val < t, w j⌋ ≤ ((#{j ∈ S | j.val < t} : ℕ) : ℤ)) →
        ∑ j, w j * v j - (1 - 1 / (k : ℝ)) * v ⟨0, hm⟩ ≤ ∑ j ∈ S, v j)  := by
  classical
  -- Abel summation lemma on ℕ
  have G : ∀ (d V : ℕ → ℝ) (δ : ℝ) (m : ℕ), 0 ≤ δ → (∀ j, V (j + 1) ≤ V j) → (∀ j, 0 ≤ V j) →
      (∀ t, 1 ≤ t → t ≤ m → ∑ j ∈ Finset.range t, d j ≤ δ) →
      ∑ j ∈ Finset.range m, d j * V j ≤ δ * V 0 := by
    intro d V δ m hδ hV hV0 hD
    have key : ∀ n, 1 ≤ n → n ≤ m → ∑ j ∈ Finset.range n, d j * V j ≤ δ * V 0 - (δ - ∑ j ∈ Finset.range n, d j) * V (n - 1) := by
      intro n hn
      induction n, hn using Nat.le_induction with
      | base =>
        intro _
        simp only [Finset.sum_range_one, Nat.sub_self]
        exact le_of_eq (by ring)
      | succ n hn ih =>
        intro hle
        have ih' := ih (by omega)
        have hDn := hD n hn (by omega)
        have hdiff : V n ≤ V (n - 1) := by
          have := hV (n - 1)
          rwa [Nat.sub_add_cancel hn] at this
        rw [Finset.sum_range_succ, Finset.sum_range_succ]
        simp only [Nat.add_sub_cancel]
        nlinarith [mul_nonneg (sub_nonneg.2 hDn) (sub_nonneg.2 hdiff)]
    rcases Nat.eq_zero_or_pos m with h0 | hm0
    · subst h0
      simp
      exact mul_nonneg hδ (hV0 0)
    · have := key m hm0 le_rfl
      have h2 := hD m hm0 le_rfl
      nlinarith [mul_nonneg (sub_nonneg.2 h2) (hV0 (m - 1))]
  set vt : ℕ → ℝ := fun j => if h : j < m then v ⟨j, h⟩ else 0 with hvt
  set wt : ℕ → ℝ := fun j => if h : j < m then w ⟨j, h⟩ else 0 with hwt
  set at' : ℕ → ℝ := fun j => if h : j < m then (if (⟨j, h⟩ : Fin m) ∈ S then (1 : ℝ) else 0) else 0 with hat
  have hvt_nn : ∀ j, 0 ≤ vt j := by
    intro j; simp only [hvt]; split_ifs
    · exact hv0 _
    · exact le_rfl
  have hvt_anti : ∀ j, vt (j + 1) ≤ vt j := by
    intro j
    simp only [hvt]
    by_cases h1 : j + 1 < m
    · have h0 : j < m := by omega
      rw [dif_pos h1, dif_pos h0]
      exact hv (by simp [Fin.le_def])
    · rw [dif_neg h1]
      split_ifs
      · exact hv0 _
      · exact le_rfl
  have hsumFin : ∀ (g : Fin m → ℝ) (gt : ℕ → ℝ), (∀ j : Fin m, g j = gt j) → ∑ j, g j = ∑ j ∈ Finset.range m, gt j := by
    intro g gt h
    rw [← Fin.sum_univ_eq_sum_range gt m]
    exact Finset.sum_congr rfl (fun j _ => h j)
  have hprefix : ∀ (g : Fin m → ℝ) (gt : ℕ → ℝ), (∀ j : Fin m, g j = gt j) → ∀ t, t ≤ m →
      ∑ j with j.val < t, g j = ∑ j ∈ Finset.range t, gt j := by
    intro g gt h t ht
    rw [Finset.sum_filter]
    have := Fin.sum_univ_eq_sum_range (fun i => if i < t then gt i else 0) m
    have e : ∑ j : Fin m, (if j.val < t then g j else 0) = ∑ j : Fin m, (fun i => if i < t then gt i else 0) j.val :=
      Finset.sum_congr rfl (fun j _ => by simp only [h j])
    rw [e, this, ← Finset.sum_filter]
    congr 1
    ext i
    simp only [Finset.mem_filter, Finset.mem_range]
    omega
  have hw_eq : ∀ j : Fin m, w j = wt j := fun j => by simp [hwt, j.2]
  have hv_eq : ∀ j : Fin m, v j = vt j := fun j => by simp [hvt, j.2]
  have ha_eq : ∀ j : Fin m, (if j ∈ S then (1 : ℝ) else 0) = at' j := fun j => by simp [hat, j.2]
  have hcount : ∀ t, t ≤ m → ((#{j ∈ S | j.val < t} : ℕ) : ℝ) = ∑ j ∈ Finset.range t, at' j := by
    intro t ht
    have e1 : (∑ j with j.val < t, (if j ∈ S then (1 : ℝ) else 0)) = ((#{j ∈ S | j.val < t} : ℕ) : ℝ) := by
      rw [Finset.sum_boole]
      have : (Finset.univ.filter (fun j : Fin m => j.val < t)).filter (· ∈ S) = S.filter (fun j => j.val < t) := by
        ext j; simp [and_comm]
      rw [this]
    rw [← e1]
    exact hprefix (fun j => if j ∈ S then (1 : ℝ) else 0) at' ha_eq t ht
  have hSv : ∑ j ∈ S, v j = ∑ j ∈ Finset.range m, at' j * vt j := by
    rw [← hsumFin (fun j => (if j ∈ S then (1 : ℝ) else 0) * v j) (fun j => at' j * vt j)
      (fun j => by rw [ha_eq, hv_eq])]
    simp [ite_mul, Finset.sum_ite_mem]
  have hwv : ∑ j, w j * v j = ∑ j ∈ Finset.range m, wt j * vt j :=
    hsumFin (fun j => w j * v j) (fun j => wt j * vt j) (fun j => by rw [hw_eq, hv_eq])
  have hv0' : vt 0 = v ⟨0, hm⟩ := by simp [hvt, hm]
  have main1 : ∀ δ : ℝ, 0 ≤ δ → (∀ t, 1 ≤ t → t ≤ m →
      ((#{j ∈ S | j.val < t} : ℕ) : ℝ) - ∑ j with j.val < t, w j ≤ δ) →
      ∑ j ∈ S, v j ≤ ∑ j, w j * v j + δ * v ⟨0, hm⟩ := by
    intro δ hδ h
    have := G (fun j => at' j - wt j) vt δ m hδ hvt_anti hvt_nn (fun t h1 h2 => by
      have := h t h1 h2
      rw [hcount t h2, hprefix w wt hw_eq t h2] at this
      simpa [Finset.sum_sub_distrib] using this)
    simp only [sub_mul, Finset.sum_sub_distrib] at this
    rw [hSv, hwv, ← hv0']
    linarith
  have main2 : ∀ δ : ℝ, 0 ≤ δ → (∀ t, 1 ≤ t → t ≤ m →
      ∑ j with j.val < t, w j - ((#{j ∈ S | j.val < t} : ℕ) : ℝ) ≤ δ) →
      ∑ j, w j * v j - δ * v ⟨0, hm⟩ ≤ ∑ j ∈ S, v j := by
    intro δ hδ h
    have := G (fun j => wt j - at' j) vt δ m hδ hvt_anti hvt_nn (fun t h1 h2 => by
      have := h t h1 h2
      rw [hcount t h2, hprefix w wt hw_eq t h2] at this
      simpa [Finset.sum_sub_distrib] using this)
    simp only [sub_mul, Finset.sum_sub_distrib] at this
    rw [hSv, hwv, ← hv0']
    linarith
  refine ⟨?_, ?_, ?_⟩
  · intro hyp
    have := main1 1 zero_le_one (fun t h1 h2 => by
      have := hyp t h1 h2
      have h3 : ((#{j ∈ S | j.val < t} : ℕ) : ℝ) ≤ (⌈∑ j with j.val < t, w j⌉ : ℝ) := by exact_mod_cast this
      linarith [Int.ceil_lt_add_one (∑ j with j.val < t, w j)])
    simpa using this
  · intro hyp
    have := main2 1 zero_le_one (fun t h1 h2 => by
      have := hyp t h1 h2
      have h3 : (⌊∑ j with j.val < t, w j⌋ : ℝ) ≤ ((#{j ∈ S | j.val < t} : ℕ) : ℝ) := by exact_mod_cast this
      linarith [Int.lt_floor_add_one (∑ j with j.val < t, w j)])
    simpa using this
  · intro k hk hmul
    choose c hc using hmul
    have hkpos : (0 : ℝ) < k := by exact_mod_cast hk
    have hk1 : (1 : ℝ) ≤ k := by exact_mod_cast hk
    have hδ : (0 : ℝ) ≤ 1 - 1 / (k : ℝ) := by
      rw [sub_nonneg, div_le_one hkpos]; exact hk1
    have hW : ∀ t, ∑ j with j.val < t, w j = ((∑ j with j.val < t, c j : ℕ) : ℝ) / k := by
      intro t
      rw [Nat.cast_sum, Finset.sum_div]
      exact Finset.sum_congr rfl (fun j _ => hc j)
    constructor
    · intro hyp
      refine main1 _ hδ (fun t h1 h2 => ?_)
      have h3 : ((#{j ∈ S | j.val < t} : ℕ) : ℝ) ≤ (⌈∑ j with j.val < t, w j⌉ : ℝ) := by exact_mod_cast hyp t h1 h2
      set N : ℕ := ∑ j with j.val < t, c j
      set q : ℤ := ⌈∑ j with j.val < t, w j⌉ with hq
      have hq1 : (q : ℝ) - 1 < (N : ℝ) / k := by
        have h : (q : ℝ) < (∑ j with j.val < t, w j) + 1 := Int.ceil_lt_add_one _
        rw [hW t] at h
        linarith
      have hq2 : (k : ℝ) * ((q : ℝ) - 1) < N := by
        rw [lt_div_iff₀ hkpos] at hq1; linarith
      have hq3 : k * (q - 1) < (N : ℤ) := by exact_mod_cast hq2
      have hq4 : k * (q - 1) + 1 ≤ (N : ℤ) := by omega
      have hq5 : (k : ℝ) * ((q : ℝ) - 1) + 1 ≤ N := by exact_mod_cast hq4
      rw [hW t]
      have : (q : ℝ) ≤ N / k + 1 - 1 / k := by
        rw [div_add_one hkpos.ne', ← sub_div]
        rw [le_div_iff₀ hkpos]
        nlinarith
      linarith
    · intro hyp
      refine main2 _ hδ (fun t h1 h2 => ?_)
      have h3 : (⌊∑ j with j.val < t, w j⌋ : ℝ) ≤ ((#{j ∈ S | j.val < t} : ℕ) : ℝ) := by exact_mod_cast hyp t h1 h2
      set N : ℕ := ∑ j with j.val < t, c j
      set f : ℤ := ⌊∑ j with j.val < t, w j⌋ with hf
      have hf1 : (N : ℝ) / k < (f : ℝ) + 1 := by
        have h : (∑ j with j.val < t, w j) < (f : ℝ) + 1 := Int.lt_floor_add_one _
        rw [hW t] at h
        exact h
      have hf2 : (N : ℝ) < k * ((f : ℝ) + 1) := by
        rw [div_lt_iff₀ hkpos] at hf1; linarith
      have hf3 : (N : ℤ) < k * (f + 1) := by exact_mod_cast hf2
      have hf4 : (N : ℤ) + 1 ≤ k * (f + 1) := by omega
      have hf5 : (N : ℝ) + 1 ≤ k * ((f : ℝ) + 1) := by exact_mod_cast hf4
      rw [hW t]
      have : (N : ℝ) / k - f ≤ 1 - 1 / k := by
        have e1 : (N : ℝ) / k - f = (N - k * f) / k := by field_simp
        have e2 : 1 - 1 / (k : ℝ) = ((k : ℝ) - 1) / k := by field_simp
        rw [e1, e2]
        exact div_le_div_of_nonneg_right (by nlinarith) hkpos.le
      linarith


end TIEMaximin

