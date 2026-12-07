-- Prove2me | solution 1 for TractableComposite.sorted_staircase_combination
-- status  : ACCEPTED   (prove)
-- author  : @fl-39
-- created : 2026-12-06T21:46:15.326416+00:00
-- url     : https://prove2.me/submissions/635547a8-ae2d-4ce0-bd17-c9e95d17b762

import Mathlib
import Definitions.hex_bd.hex_6c.Def_TractableComposite_Q
import Definitions.hex_6e.hex_17.Def_TractableComposite_vtx
import Definitions.hex_1c.hex_c3.Def_TractableComposite_IsMovement
import Definitions.hex_e8.hex_d2.Def_TractableComposite_gridPt
import Definitions.hex_5f.hex_fe.Def_TractableComposite_stairVtx
import Definitions.hex_4c.hex_31.Def_TractableComposite_stairSimplex
import Definitions.hex_a1.hex_e6.Def_TractableComposite_Zmap

open TractableComposite

namespace SortedStairAux

lemma gridPt_card_le {d n : ℕ} {π : Fin (d * n) → Fin d} (hπ : IsMovement π) (k : ℕ) (i : Fin d) :
    (Finset.univ.filter (fun t : Fin (d * n) => t.val < k ∧ π t = i)).card ≤ n := by
  calc
    (Finset.univ.filter (fun t : Fin (d * n) => t.val < k ∧ π t = i)).card
      ≤ (Finset.univ.filter (fun t : Fin (d * n) => π t = i)).card := by
          apply Finset.card_le_card
          intro t ht
          simp only [Finset.mem_filter, Finset.mem_univ, true_and] at ht ⊢
          exact ht.2
    _ = n := hπ i

lemma gridPt_val_eq_card {d n : ℕ} {π : Fin (d * n) → Fin d} (hπ : IsMovement π) (k : ℕ) (i : Fin d) :
    (gridPt π k i).val = (Finset.univ.filter (fun t : Fin (d * n) => t.val < k ∧ π t = i)).card := by
  simp only [gridPt]
  exact Nat.min_eq_left (gridPt_card_le hπ k i)

lemma gridPt_zero {d n : ℕ} (π : Fin (d * n) → Fin d) (i : Fin d) :
    gridPt π 0 i = 0 := by
  ext; simp [gridPt]

lemma gridPt_last {d n : ℕ} {π : Fin (d * n) → Fin d} (hπ : IsMovement π) (i : Fin d) :
    gridPt π (d * n) i = Fin.last n := by
  ext
  rw [gridPt_val_eq_card hπ]
  have : Finset.univ.filter (fun t : Fin (d * n) => t.val < d * n ∧ π t = i) =
      Finset.univ.filter (fun t : Fin (d * n) => π t = i) := by
    ext t; simp
  rw [this, hπ i]; rfl

lemma gridPt_mono {d n : ℕ} (π : Fin (d * n) → Fin d) (i : Fin d) :
    Monotone (fun k => gridPt π k i) := by
  intro k₁ k₂ hk
  change (gridPt π k₁ i).val ≤ (gridPt π k₂ i).val
  simp only [gridPt]
  apply min_le_min_right n
  apply Finset.card_le_card
  intro t ht
  simp only [Finset.mem_filter, Finset.mem_univ, true_and] at ht ⊢
  exact ⟨lt_of_lt_of_le ht.1 hk, ht.2⟩

lemma gridPt_succ_ne {d n : ℕ} {π : Fin (d * n) → Fin d} (hπ : IsMovement π)
    (t : Fin (d * n)) {i : Fin d} (hi : i ≠ π t) :
    gridPt π (t.val + 1) i = gridPt π t.val i := by
  ext
  rw [gridPt_val_eq_card hπ, gridPt_val_eq_card hπ]
  congr 1
  ext s
  simp only [Finset.mem_filter, Finset.mem_univ, true_and]
  constructor
  · rintro ⟨hs, hpi⟩
    refine ⟨?_, hpi⟩
    by_contra hge
    have hseq : s = t := by ext; omega
    subst hseq
    exact hi hpi.symm
  · rintro ⟨hs, hpi⟩
    exact ⟨by omega, hpi⟩

lemma gridPt_succ_eq {d n : ℕ} {π : Fin (d * n) → Fin d} (hπ : IsMovement π)
    (t : Fin (d * n)) :
    (gridPt π (t.val + 1) (π t)).val = (gridPt π t.val (π t)).val + 1 := by
  rw [gridPt_val_eq_card hπ, gridPt_val_eq_card hπ]
  have hset : Finset.univ.filter (fun s : Fin (d * n) => s.val < t.val + 1 ∧ π s = π t) =
      insert t (Finset.univ.filter (fun s : Fin (d * n) => s.val < t.val ∧ π s = π t)) := by
    ext s
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert]
    constructor
    · rintro ⟨hs, hpi⟩
      by_cases hst : s = t
      · exact Or.inl hst
      · refine Or.inr ⟨?_, hpi⟩
        have : s.val ≠ t.val := fun h => hst (Fin.ext h)
        omega
    · rintro (rfl | ⟨hs, hpi⟩)
      · exact ⟨by omega, rfl⟩
      · exact ⟨by omega, hpi⟩
  rw [hset, Finset.card_insert_of_notMem]
  simp

lemma mem_Q_props {d n : ℕ} {a : Fin d → Fin (n + 1) → ℝ} (ha : ∀ i, StrictMono (a i))
    {s : Fin d → Fin (n + 1) → ℝ} (hs : s ∈ Q a) (i : Fin d) :
    s i 0 = a i 0 ∧ ∀ j : Fin (n + 1), 0 ≤ Zmap a s i j ∧ Zmap a s i j ≤ 1 := by
  have hmem : s i ∈ convexHull ℝ (Set.range (vtx a i)) := hs i
  rw [convexHull_range_eq_exists_affineCombination] at hmem
  rcases hmem with ⟨S, w, hw0, hw1, heq⟩
  rw [Finset.affineCombination_eq_linear_combination S (vtx a i) w hw1] at heq
  have hs_eval : ∀ l : Fin (n + 1), s i l = ∑ k ∈ S, w k * vtx a i k l := by
    intro l
    have := congr_fun heq l
    simpa [Finset.sum_apply, Pi.smul_apply, smul_eq_mul] using this.symm
  constructor
  · rw [hs_eval 0]
    simp only [vtx, Fin.zero_le, min_eq_left, ← Finset.sum_mul, hw1, one_mul]
  · intro j
    by_cases hj0 : j.val = 0
    · simp [Zmap, hj0]
    · let jpred : Fin (n + 1) := ⟨j.val - 1, by omega⟩
      have hjlt : jpred < j := by change j.val - 1 < j.val; omega
      have hpos : 0 < a i j - a i jpred := sub_pos.mpr (ha i hjlt)
      have hdiff : s i j - s i jpred =
          (∑ k ∈ S with j ≤ k, w k) * (a i j - a i jpred) := by
        rw [hs_eval j, hs_eval jpred, ← Finset.sum_sub_distrib]
        have hterm : ∀ k ∈ S, w k * vtx a i k j - w k * vtx a i k jpred =
            if j ≤ k then w k * (a i j - a i jpred) else 0 := by
          intro k _
          simp only [vtx]
          split_ifs with hle
          · have h1 : min j k = j := min_eq_left hle
            have h2 : min jpred k = jpred := min_eq_left (hjlt.le.trans hle)
            rw [h1, h2]; ring
          · have hle' : k ≤ jpred := by
              rw [Fin.le_iff_val_le_val] at hle ⊢
              dsimp [jpred]; omega
            have h1 : min j k = k := min_eq_right (hle'.trans hjlt.le)
            have h2 : min jpred k = k := min_eq_right hle'
            rw [h1, h2]; ring
        rw [Finset.sum_congr rfl hterm, ← Finset.sum_filter, ← Finset.sum_mul]
      have hz_eq : Zmap a s i j = ∑ k ∈ S with j ≤ k, w k := by
        simp only [Zmap, hj0, ↓reduceDIte]
        change (s i j - s i jpred) / (a i j - a i jpred) = _
        rw [hdiff, mul_div_cancel_right₀ _ (ne_of_gt hpos)]
      rw [hz_eq]
      constructor
      · exact Finset.sum_nonneg fun k hk => hw0 k (Finset.mem_filter.mp hk).1
      · calc
          ∑ k ∈ S with j ≤ k, w k ≤ ∑ k ∈ S, w k :=
            Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) (fun k hk _ => hw0 k hk)
          _ = 1 := hw1

lemma s_eq_sum_Zmap {d n : ℕ} {a : Fin d → Fin (n + 1) → ℝ} (ha : ∀ i, StrictMono (a i))
    {s : Fin d → Fin (n + 1) → ℝ} (hs0 : ∀ i, s i 0 = a i 0) (i : Fin d) (l : Fin (n + 1)) :
    s i l = a i 0 + ∑ r : Fin (n + 1) with 1 ≤ r.val ∧ r ≤ l,
      Zmap a s i r * (a i r - a i ⟨r.val - 1, by omega⟩) := by
  suffices ∀ m : ℕ, ∀ (hm : m ≤ n),
      s i ⟨m, by omega⟩ = a i 0 + ∑ r : Fin (n + 1) with 1 ≤ r.val ∧ r.val ≤ m,
        Zmap a s i r * (a i r - a i ⟨r.val - 1, by omega⟩) by
    have h := this l.val (Nat.le_of_lt_succ l.isLt)
    have hfilt : Finset.univ.filter (fun r : Fin (n + 1) => 1 ≤ r.val ∧ r ≤ l) =
        Finset.univ.filter (fun r : Fin (n + 1) => 1 ≤ r.val ∧ r.val ≤ l.val) := by
      ext r; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Fin.le_iff_val_le_val]
    rw [hfilt]
    exact h
  intro m
  induction m with
  | zero =>
    intro _
    have hempty : Finset.univ.filter (fun r : Fin (n + 1) => 1 ≤ r.val ∧ r.val ≤ 0) = ∅ := by
      ext r; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.notMem_empty, iff_false]; omega
    rw [hempty, Finset.sum_empty, add_zero]
    exact hs0 i
  | succ m ih =>
    intro hm
    let r₀ : Fin (n + 1) := ⟨m + 1, by omega⟩
    have hfilt : Finset.univ.filter (fun r : Fin (n + 1) => 1 ≤ r.val ∧ r.val ≤ m + 1) =
        insert r₀ (Finset.univ.filter (fun r : Fin (n + 1) => 1 ≤ r.val ∧ r.val ≤ m)) := by
      ext r
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert, r₀, Fin.ext_iff]
      omega
    rw [hfilt, Finset.sum_insert]
    · have hne0 : r₀.val ≠ 0 := by dsimp [r₀]; omega
      have hlt : (⟨r₀.val - 1, by omega⟩ : Fin (n + 1)) < r₀ := by
        change r₀.val - 1 < r₀.val; dsimp [r₀]; omega
      have hden : a i r₀ - a i ⟨r₀.val - 1, by omega⟩ ≠ 0 :=
        sub_ne_zero.mpr (ne_of_gt (ha i hlt))
      have hterm : Zmap a s i r₀ * (a i r₀ - a i ⟨r₀.val - 1, by omega⟩) =
          s i r₀ - s i ⟨m, by omega⟩ := by
        simp only [Zmap, hne0, ↓reduceDIte]
        rw [div_mul_cancel₀ _ hden]
        have hpred : (⟨r₀.val - 1, by omega⟩ : Fin (n + 1)) = ⟨m, by omega⟩ := by
          ext; dsimp [r₀]
        rw [hpred]
      rw [hterm]
      have hih := ih (by omega)
      linarith
    · simp only [Finset.mem_filter, Finset.mem_univ, true_and, r₀]
      omega

end SortedStairAux

theorem solution {d n : ℕ} (hd : 1 ≤ d) (hn : 1 ≤ n) (a : Fin d → Fin (n + 1) → ℝ) (ha : ∀ i, StrictMono (a i)) (s : Fin d → Fin (n + 1) → ℝ) (hs : s ∈ Q a)
    (π : Fin (d * n) → Fin d) (hπ : IsMovement π)
    (hsort : ∀ k k' : Fin (d * n), k ≤ k' →
      Zmap a s (π k') (gridPt π (k'.val + 1) (π k')) ≤ Zmap a s (π k) (gridPt π (k.val + 1) (π k))) :
    let zΘ : ℕ → ℝ := fun k =>
      if h : 1 ≤ k ∧ k ≤ d * n then
        Zmap a s (π ⟨k - 1, by omega⟩) (gridPt π k (π ⟨k - 1, by omega⟩))
      else 0
    s = (1 - zΘ 1) • stairVtx (vtx a) π 0 +
        ∑ k ∈ Finset.Ico 1 (d * n), (zΘ k - zΘ (k + 1)) • stairVtx (vtx a) π k +
        zΘ (d * n) • stairVtx (vtx a) π (d * n) ∧
      s ∈ stairSimplex (vtx a) π := by
  intro zΘ
  have hdn : 1 ≤ d * n := Nat.mul_pos hd hn
  let u : Fin (d * n + 2) → ℝ := fun k =>
    if hk0 : k.val = 0 then 1
    else if hkl : k.val ≤ d * n then zΘ k.val
    else 0
  let w : Fin (d * n + 1) → ℝ := fun k => u k.castSucc - u k.succ
  have hQprops : ∀ i, s i 0 = a i 0 ∧ ∀ j : Fin (n + 1), 0 ≤ Zmap a s i j ∧ Zmap a s i j ≤ 1 :=
    fun i => SortedStairAux.mem_Q_props ha hs i
  have hw_nonneg : ∀ k : Fin (d * n + 1), 0 ≤ w k := by
    intro k
    simp only [w]
    apply sub_nonneg.mpr
    by_cases hk0 : k.val = 0
    · have hu0 : u k.castSucc = 1 := by
        dsimp only [u]; rw [dif_pos (by simp [hk0])]
      have hu1 : u k.succ = zΘ 1 := by
        dsimp only [u]; rw [dif_neg (by simp [hk0]), dif_pos (by simp [hk0, hdn])]
        simp [hk0]
      rw [hu0, hu1]
      simp only [zΘ, hdn, le_rfl, and_self, ↓reduceDIte]
      exact (hQprops _).2 _ |>.2
    · by_cases hkl : k.val < d * n
      · have huc : u k.castSucc = zΘ k.val := by
          dsimp only [u]; rw [dif_neg (by simpa using hk0), dif_pos (by simp [Nat.le_of_lt hkl])]; rfl
        have hus : u k.succ = zΘ (k.val + 1) := by
          dsimp only [u]; rw [dif_neg (by simp), dif_pos (by simp [Nat.succ_le_of_lt hkl])]; rfl
        rw [huc, hus]
        have h1 : 1 ≤ k.val ∧ k.val ≤ d * n := ⟨by omega, by omega⟩
        have h2 : 1 ≤ k.val + 1 ∧ k.val + 1 ≤ d * n := ⟨by omega, by omega⟩
        dsimp only [zΘ]
        rw [dif_pos h1, dif_pos h2]
        have hle : (⟨k.val - 1, by omega⟩ : Fin (d * n)) ≤ ⟨k.val, hkl⟩ := by
          change k.val - 1 ≤ k.val; omega
        have h := hsort ⟨k.val - 1, by omega⟩ ⟨k.val, hkl⟩ hle
        have heq1 : (⟨k.val - 1, by omega⟩ : Fin (d * n)).val + 1 = k.val := by dsimp; omega
        have heq2 : (⟨k.val + 1 - 1, by omega⟩ : Fin (d * n)) = ⟨k.val, hkl⟩ := by ext; simp
        rw [heq2]
        simpa only [heq1] using h
      · have hkeq : k.val = d * n := by omega
        have huc : u k.castSucc = zΘ (d * n) := by
          dsimp only [u]; rw [dif_neg (by simpa using hk0), dif_pos (by simp [hkeq])]
          simp [hkeq]
        have hus : u k.succ = 0 := by
          dsimp only [u]; rw [dif_neg (by simp), dif_neg (by simp [hkeq])]
        rw [huc, hus]
        simp only [zΘ, hdn, le_rfl, and_self, ↓reduceDIte]
        exact (hQprops _).2 _ |>.1
  have htail_w : ∀ m : Fin (d * n + 2),
      ∑ k : Fin (d * n + 1) with m.val ≤ k.val, w k = u m := by
    intro m
    suffices ∀ r : ℕ, ∀ (hr : r ≤ d * n + 1),
        ∑ k : Fin (d * n + 1) with d * n + 1 - r ≤ k.val, w k = u ⟨d * n + 1 - r, by omega⟩ by
      have h := this (d * n + 1 - m.val) (by omega)
      have heq : d * n + 1 - (d * n + 1 - m.val) = m.val := by omega
      simp only [heq] at h
      exact h
    intro r
    induction r with
    | zero =>
      intro _
      have hempty : Finset.univ.filter (fun k : Fin (d * n + 1) => d * n + 1 - 0 ≤ k.val) = ∅ := by
        ext k; simp; omega
      rw [hempty, Finset.sum_empty]
      have : ¬ d * n + 1 ≤ d * n := by omega
      simp [u, this]
    | succ r ih =>
      intro hr
      let k₀ : Fin (d * n + 1) := ⟨d * n - r, by omega⟩
      have hfilt : Finset.univ.filter (fun k : Fin (d * n + 1) => d * n + 1 - (r + 1) ≤ k.val) =
          insert k₀ (Finset.univ.filter (fun k : Fin (d * n + 1) => d * n + 1 - r ≤ k.val)) := by
        ext k
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert, k₀, Fin.ext_iff]
        omega
      rw [hfilt, Finset.sum_insert]
      · rw [ih (by omega)]
        simp only [w, k₀]
        have h1 : (⟨d * n - r, by omega⟩ : Fin (d * n + 1)).castSucc =
            ⟨d * n + 1 - (r + 1), by omega⟩ := by ext; simp
        have h2 : (⟨d * n - r, by omega⟩ : Fin (d * n + 1)).succ =
            ⟨d * n + 1 - r, by omega⟩ := by ext; simp; omega
        rw [h1, h2]
        ring
      · simp only [Finset.mem_filter, Finset.mem_univ, true_and, k₀]
        omega
  have hw_sum : ∑ k : Fin (d * n + 1), w k = 1 := by
    have h := htail_w 0
    have hfilt : Finset.univ.filter (fun k : Fin (d * n + 1) => (0 : Fin (d * n + 2)).val ≤ k.val) =
        Finset.univ := by ext k; simp
    rw [hfilt] at h
    simpa [u] using h
  -- Rewrite ∑ k : Fin (d * n + 1), w k • stairVtx (vtx a) π k.val into the target form
  have hsum_eq_rhs : ∑ k : Fin (d * n + 1), w k • stairVtx (vtx a) π k.val =
      (1 - zΘ 1) • stairVtx (vtx a) π 0 +
      ∑ k ∈ Finset.Ico 1 (d * n), (zΘ k - zΘ (k + 1)) • stairVtx (vtx a) π k +
      zΘ (d * n) • stairVtx (vtx a) π (d * n) := by
    let g : ℕ → Fin d → Fin (n + 1) → ℝ := fun k =>
      if hk : k < d * n + 1 then w ⟨k, hk⟩ • stairVtx (vtx a) π k else 0
    have h1 : ∑ k : Fin (d * n + 1), w k • stairVtx (vtx a) π k.val =
        ∑ k ∈ Finset.range (d * n + 1), g k := by
      calc
        ∑ k : Fin (d * n + 1), w k • stairVtx (vtx a) π k.val
          = ∑ k : Fin (d * n + 1), g k.val :=
            Finset.sum_congr rfl fun k _ => by dsimp only [g]; rw [dif_pos k.isLt]
        _ = ∑ k ∈ Finset.range (d * n + 1), g k := Fin.sum_univ_eq_sum_range g _
    have hrange : Finset.range (d * n + 1) =
        insert 0 (insert (d * n) (Finset.Ico 1 (d * n))) := by
      ext k
      simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_Ico]
      omega
    rw [h1, hrange, Finset.sum_insert, Finset.sum_insert]
    · have hg0 : g 0 = (1 - zΘ 1) • stairVtx (vtx a) π 0 := by
        dsimp only [g]
        rw [dif_pos (Nat.zero_lt_succ _)]
        congr 1
        dsimp only [w, u]
        rw [dif_pos (by rfl), dif_neg (by simp), dif_pos (by simp [hdn])]
        rfl
      have hgdn : g (d * n) = zΘ (d * n) • stairVtx (vtx a) π (d * n) := by
        dsimp only [g]
        rw [dif_pos (Nat.lt_succ_self _)]
        congr 1
        dsimp only [w, u]
        rw [dif_neg (by simp; omega), dif_pos (by simp), dif_neg (by simp), dif_neg (by simp)]
        simp
      have hgmid : ∑ k ∈ Finset.Ico 1 (d * n), g k =
          ∑ k ∈ Finset.Ico 1 (d * n), (zΘ k - zΘ (k + 1)) • stairVtx (vtx a) π k := by
        apply Finset.sum_congr rfl
        intro k hk
        simp only [Finset.mem_Ico] at hk
        have hne0 : k ≠ 0 := by omega
        have hlt : k < d * n + 1 := by omega
        have hle1 : k ≤ d * n := by omega
        have hle2 : k + 1 ≤ d * n := by omega
        simp only [g, hlt, ↓reduceDIte, w, u, Fin.val_castSucc, Fin.val_succ, hne0, hle1, hle2,
          Nat.succ_ne_zero]
      rw [hg0, hgdn, hgmid]
      abel
    · simp
    · simp; omega
  -- Summation by parts helper
  have habel : ∀ f : ℕ → ℝ,
      ∑ k : Fin (d * n + 1), w k * f k.val =
        f 0 + ∑ t : Fin (d * n), u ⟨t.val + 1, by omega⟩ * (f (t.val + 1) - f t.val) := by
    intro f
    have hind : ∀ r : ℕ, ∀ (hr : r ≤ d * n),
        ∑ k : Fin (d * n + 1) with k.val ≤ r, w k * f k.val =
          f 0 - u ⟨r + 1, by omega⟩ * f r +
            ∑ t : Fin (d * n) with t.val < r,
              u ⟨t.val + 1, by omega⟩ * (f (t.val + 1) - f t.val) := by
      intro r
      induction r with
      | zero =>
        intro _
        have hfilt1 : Finset.univ.filter (fun k : Fin (d * n + 1) => k.val ≤ 0) = {0} := by
          ext k
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton,
            Fin.ext_iff, Fin.val_zero]
          omega
        have hfilt2 : Finset.univ.filter (fun t : Fin (d * n) => t.val < 0) = ∅ := by
          ext t; simp
        rw [hfilt1, hfilt2, Finset.sum_singleton, Finset.sum_empty, add_zero]
        have hu0 : u 0 = 1 := by simp [u]
        have hcast0 : (0 : Fin (d * n + 1)).castSucc = 0 := rfl
        have hsucc0 : (0 : Fin (d * n + 1)).succ = ⟨1, by omega⟩ := rfl
        simp only [w, hcast0, hsucc0, hu0, Fin.val_zero]
        ring
      | succ r ih =>
        intro hr
        let k₀ : Fin (d * n + 1) := ⟨r + 1, by omega⟩
        let t₀ : Fin (d * n) := ⟨r, by omega⟩
        have hfilt1 : Finset.univ.filter (fun k : Fin (d * n + 1) => k.val ≤ r + 1) =
            insert k₀ (Finset.univ.filter (fun k : Fin (d * n + 1) => k.val ≤ r)) := by
          ext k
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert, k₀, Fin.ext_iff]
          omega
        have hfilt2 : Finset.univ.filter (fun t : Fin (d * n) => t.val < r + 1) =
            insert t₀ (Finset.univ.filter (fun t : Fin (d * n) => t.val < r)) := by
          ext t
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert, t₀, Fin.ext_iff]
          omega
        rw [hfilt1, Finset.sum_insert, hfilt2, Finset.sum_insert, ih (by omega)]
        · have h1 : k₀.castSucc = ⟨r + 1, by omega⟩ := by ext; rfl
          have h2 : k₀.succ = ⟨r + 2, by omega⟩ := by ext; rfl
          simp only [w, h1, h2, k₀, t₀]
          ring
        · simp [t₀]
        · simp [k₀]
    have hfinal := hind (d * n) le_rfl
    have hfilt1 : Finset.univ.filter (fun k : Fin (d * n + 1) => k.val ≤ d * n) = Finset.univ := by
      ext k; simp; omega
    have hfilt2 : Finset.univ.filter (fun t : Fin (d * n) => t.val < d * n) = Finset.univ := by
      ext t; simp
    have hulast : u ⟨d * n + 1, by omega⟩ = 0 := by
      have : ¬ (d * n + 1 ≤ d * n) := by omega
      simp [u, this]
    rw [hfilt1, hfilt2, hulast, zero_mul, sub_zero] at hfinal
    exact hfinal
  -- Existence of the unique step for each (i, r) with 1 ≤ r ≤ n
  have hex_step : ∀ (i : Fin d) (r : Fin (n + 1)), 1 ≤ r.val →
      ∃ t : Fin (d * n), π t = i ∧ gridPt π (t.val + 1) i = r := by
    intro i r hr
    let S : Set ℕ := {k : ℕ | r.val ≤ (gridPt π k i).val}
    have hne : S.Nonempty := by
      refine ⟨d * n, ?_⟩
      show r.val ≤ (gridPt π (d * n) i).val
      rw [SortedStairAux.gridPt_last hπ i]; simp; omega
    let m := sInf S
    have hm_mem : m ∈ S := Nat.sInf_mem hne
    have hm_le : m ≤ d * n := Nat.sInf_le (by
      show r.val ≤ (gridPt π (d * n) i).val
      rw [SortedStairAux.gridPt_last hπ i]; simp; omega)
    have hm_pos : 1 ≤ m := by
      by_contra h0
      have hm0 : m = 0 := by omega
      have : r.val ≤ (gridPt π 0 i).val := hm0 ▸ hm_mem
      rw [SortedStairAux.gridPt_zero] at this
      simp only [Fin.val_zero] at this; omega
    let t : Fin (d * n) := ⟨m - 1, by omega⟩
    have htsucc : t.val + 1 = m := by dsimp [t]; omega
    have hm1_not : ¬ r.val ≤ (gridPt π t.val i).val := by
      intro hmem
      have := Nat.sInf_le (s := S) hmem
      omega
    have hpi : π t = i := by
      by_contra hne_i
      have heq := SortedStairAux.gridPt_succ_ne hπ t (Ne.symm hne_i)
      rw [htsucc] at heq
      have : r.val ≤ (gridPt π t.val i).val := by rw [← heq]; exact hm_mem
      exact hm1_not this
    have hsucc := SortedStairAux.gridPt_succ_eq hπ t
    rw [hpi, htsucc] at hsucc
    have hgrid_eq : gridPt π (t.val + 1) i = r := by
      ext
      rw [htsucc]
      change r.val ≤ (gridPt π m i).val at hm_mem
      omega
    exact ⟨t, hpi, hgrid_eq⟩
  -- Show s = ∑ k, w k • stairVtx (vtx a) π k.val
  have hs_eq : s = ∑ k : Fin (d * n + 1), w k • stairVtx (vtx a) π k.val := by
    ext i l
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
    rw [habel (fun k => stairVtx (vtx a) π k i l)]
    rw [SortedStairAux.s_eq_sum_Zmap ha (fun i' => (hQprops i').1) i l]
    have hf0 : stairVtx (vtx a) π 0 i l = a i 0 := by
      simp [stairVtx, SortedStairAux.gridPt_zero, vtx]
    rw [hf0]
    congr 1
    -- Simplify the sum over t : Fin (d * n) to only terms with π t = i ∧ gridPt π (t.val + 1) i ≤ l
    have hterm : ∀ t : Fin (d * n),
        u ⟨t.val + 1, by omega⟩ *
            (stairVtx (vtx a) π (t.val + 1) i l - stairVtx (vtx a) π t.val i l) =
          if π t = i ∧ gridPt π (t.val + 1) i ≤ l then
            Zmap a s i (gridPt π (t.val + 1) i) *
              (a i (gridPt π (t.val + 1) i) - a i ⟨(gridPt π (t.val + 1) i).val - 1, by omega⟩)
          else 0 := by
      intro t
      by_cases hpi : π t = i
      · have hsucc := SortedStairAux.gridPt_succ_eq hπ t
        rw [hpi] at hsucc
        have hu_eq : u ⟨t.val + 1, by omega⟩ = Zmap a s i (gridPt π (t.val + 1) i) := by
          have hne0 : t.val + 1 ≠ 0 := by omega
          have hle : t.val + 1 ≤ d * n := by omega
          have h1 : 1 ≤ t.val + 1 ∧ t.val + 1 ≤ d * n := ⟨by omega, hle⟩
          dsimp only [u]
          rw [dif_neg hne0, dif_pos hle]
          dsimp only [zΘ]
          rw [dif_pos h1]
          have hteq : (⟨t.val + 1 - 1, by omega⟩ : Fin (d * n)) = t := by ext; simp
          rw [hteq, hpi]
        have hprev : gridPt π t.val i = ⟨(gridPt π (t.val + 1) i).val - 1, by omega⟩ := by
          ext; dsimp; omega
        by_cases hle : gridPt π (t.val + 1) i ≤ l
        · simp only [hpi, hle, and_self, ↓reduceIte, hu_eq, stairVtx, vtx]
          have h1 : min l (gridPt π (t.val + 1) i) = gridPt π (t.val + 1) i := min_eq_right hle
          have h2 : min l (gridPt π t.val i) = gridPt π t.val i :=
            min_eq_right ((SortedStairAux.gridPt_mono π i (Nat.le_succ t.val)).trans hle)
          rw [h1, h2, hprev]
        · simp only [hpi, hle, and_false, ↓reduceIte, stairVtx, vtx]
          have hlt : l ≤ gridPt π t.val i := by
            rw [Fin.le_iff_val_le_val] at hle ⊢
            omega
          have h1 : min l (gridPt π (t.val + 1) i) = l :=
            min_eq_left (hlt.trans (SortedStairAux.gridPt_mono π i (Nat.le_succ t.val)))
          have h2 : min l (gridPt π t.val i) = l := min_eq_left hlt
          rw [h1, h2, sub_self, mul_zero]
      · simp only [hpi, false_and, ↓reduceIte, stairVtx]
        rw [SortedStairAux.gridPt_succ_ne hπ t (Ne.symm hpi), sub_self, mul_zero]
    simp_rw [hterm]
    rw [← Finset.sum_filter]
    symm
    refine Finset.sum_nbij (fun t => gridPt π (t.val + 1) i) ?_ ?_ ?_ ?_
    · intro t ht
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at ht ⊢
      have hsucc := SortedStairAux.gridPt_succ_eq hπ t
      rw [ht.1] at hsucc
      exact ⟨by omega, ht.2⟩
    · intro t₁ ht₁ t₂ ht₂ hEq
      simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and] at ht₁ ht₂
      by_contra hne
      rcases lt_or_gt_of_ne hne with hlt | hgt
      · have hle : t₁.val + 1 ≤ t₂.val := hlt
        have h1 := SortedStairAux.gridPt_mono π i hle
        have h2 := SortedStairAux.gridPt_succ_eq hπ t₂
        rw [ht₂.1] at h2
        have h1val : (gridPt π (t₁.val + 1) i).val ≤ (gridPt π t₂.val i).val := h1
        have hEqval : (gridPt π (t₁.val + 1) i).val = (gridPt π (t₂.val + 1) i).val :=
          congr_arg Fin.val hEq
        omega
      · have hle : t₂.val + 1 ≤ t₁.val := hgt
        have h1 := SortedStairAux.gridPt_mono π i hle
        have h2 := SortedStairAux.gridPt_succ_eq hπ t₁
        rw [ht₁.1] at h2
        have h1val : (gridPt π (t₂.val + 1) i).val ≤ (gridPt π t₁.val i).val := h1
        have hEqval : (gridPt π (t₁.val + 1) i).val = (gridPt π (t₂.val + 1) i).val :=
          congr_arg Fin.val hEq
        omega
    · intro r hr
      simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and] at hr
      rcases hex_step i r hr.1 with ⟨t, hpi, hgrid⟩
      refine ⟨t, ?_, hgrid⟩
      simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and]
      exact ⟨hpi, hgrid.symm ▸ hr.2⟩
    · intro t _; rfl
  refine ⟨hs_eq.trans hsum_eq_rhs, ?_⟩
  rw [stairSimplex, hs_eq]
  exact (convex_convexHull ℝ _).sum_mem (fun k _ => hw_nonneg k) hw_sum
    (fun k _ => subset_convexHull ℝ _ (Set.mem_range_self k))
