-- Prove2me | solution 1 for FulfillFlex.lemma_8_consequence
-- status  : ACCEPTED   (prove)
-- author  : @fl-39
-- created : 2026-12-04T23:02:10.870205+00:00
-- url     : https://prove2.me/submissions/a10a3954-2330-49e1-808e-736ac2e89a13

import Mathlib
import Definitions.hex_5c.hex_1a.Def_FulfillFlex_Assumption1
import Definitions.hex_40.hex_15.Def_FulfillFlex_Assumption2
import Definitions.hex_82.hex_47.Def_FulfillFlex_IsDLPOptimal
import Theorems.hex_56.hex_1c.Thm_FulfillFlex_lemma_8

open FulfillFlex

private lemma fix_single_dc {N : ℕ} {A : Set (DC N × DC N)} {c : DC N → DC N → ℝ}
    {p : DC N → ℝ} {α : DC N → unitInterval} {m r : DC N → ℝ}
    (hdiag : ∀ j, (j, j) ∈ A) (hA1 : Assumption1 A c p)
    {f : DC N → DC N → ℝ} {l : DC N → ℝ}
    (hopt : IsDLPOptimal A c p α m r f l)
    (hlem8 : ∀ u v, v ≠ u → 0 < f u v → f u u = m u)
    (j : DC N) :
    ∃ f' l', IsDLPOptimal A c p α m r f' l' ∧
      (∀ u v, v ≠ u → 0 < f' u v → f' u u = m u) ∧
      (f' j j < m j → f' j j = r j) ∧
      (∀ u, u ≠ j → f' u u = f u u) := by
  by_cases hlt : f j j < m j
  · have hf_out : ∀ v, v ≠ j → f j v = 0 := by
      intro v hv
      by_contra hne
      have hpos : 0 < f j v := lt_of_le_of_ne (hopt.1.flow_nonneg j v) (Ne.symm hne)
      linarith [hlem8 j v hv hpos]
    have hle_r : f j j ≤ r j := by
      have h1 : f j j ≤ ∑ v, f j v :=
        Finset.single_le_sum (fun v _ => hopt.1.flow_nonneg j v) (Finset.mem_univ j)
      exact le_trans h1 (hopt.1.capacity j)
    let δ : ℝ := min (m j - f j j) (r j - f j j)
    have hδ_nn : 0 ≤ δ := le_min (by linarith) (by linarith)
    have hδ_m : δ ≤ m j - f j j := min_le_left _ _
    have hδ_r : δ ≤ r j - f j j := min_le_right _ _
    let S : ℝ := ∑ k ∈ Finset.univ.erase j, f k j
    have hS_nn : 0 ≤ S := Finset.sum_nonneg fun k _ => hopt.1.flow_nonneg k j
    let δ_s : ℝ := min S δ
    let δ_l : ℝ := δ - δ_s
    have hδs_nn : 0 ≤ δ_s := le_min hS_nn hδ_nn
    have hδs_le_S : δ_s ≤ S := min_le_left _ _
    have hδs_le_δ : δ_s ≤ δ := min_le_right _ _
    have hδl_nn : 0 ≤ δ_l := sub_nonneg.mpr hδs_le_δ
    have hδl_le_l : δ_l ≤ l j := by
      have hdem := hopt.1.demand j
      have hsplit : ∑ k, f k j = f j j + S :=
        (Finset.add_sum_erase Finset.univ (fun k => f k j) (Finset.mem_univ j)).symm
      rcases le_total S δ with hSδ | hδS
      · have : δ_s = S := min_eq_left hSδ
        dsimp only [δ_l]; rw [this]; linarith
      · have : δ_s = δ := min_eq_right hδS
        dsimp only [δ_l]; rw [this, sub_self]; exact hopt.1.lost_nonneg j
    let scale : ℝ := if S = 0 then 1 else (S - δ_s) / S
    have hscale_nn : 0 ≤ scale := by
      by_cases hS0 : S = 0
      · simp [scale, hS0]
      · simp only [scale, hS0, ↓reduceIte]
        exact div_nonneg (sub_nonneg.mpr hδs_le_S) hS_nn
    have hscale_le1 : scale ≤ 1 := by
      by_cases hS0 : S = 0
      · simp [scale, hS0]
      · simp only [scale, hS0, ↓reduceIte]
        have hSpos : 0 < S := lt_of_le_of_ne hS_nn (Ne.symm hS0)
        rw [div_le_one hSpos]
        linarith
    let f' : DC N → DC N → ℝ := fun u v =>
      if v = j then
        if u = j then f j j + δ else scale * f u j
      else f u v
    let l' : DC N → ℝ := fun u => if u = j then l j - δ_l else l u
    have hS'_eq : ∑ k ∈ Finset.univ.erase j, f' k j = S - δ_s := by
      have h1 : ∑ k ∈ Finset.univ.erase j, f' k j =
          ∑ k ∈ Finset.univ.erase j, scale * f k j := by
        apply Finset.sum_congr rfl
        intro k hk
        have hkj : k ≠ j := Finset.ne_of_mem_erase hk
        simp [f', hkj]
      rw [h1, ← Finset.mul_sum]
      by_cases hS0 : S = 0
      · have hδs0 : δ_s = 0 := le_antisymm (hS0 ▸ hδs_le_S) hδs_nn
        simp [S, hS0, hδs0]
      · simp only [scale, hS0, ↓reduceIte]
        exact div_mul_cancel₀ (S - δ_s) hS0
    have hfeas' : DLPFeasible A α m r f' l' :=
      { demand := fun v => by
          by_cases hv : v = j
          · subst hv
            have h1 : ∑ u, f' u v = (f v v + δ) + (S - δ_s) := by
              rw [← Finset.add_sum_erase _ _ (Finset.mem_univ v), hS'_eq]
              simp [f']
            have h2 : ∑ u, f u v = f v v + S := by
              rw [← Finset.add_sum_erase _ _ (Finset.mem_univ v)]
            have h3 : l' v = l v - δ_l := by simp [l']
            have hdem := hopt.1.demand v
            dsimp only [δ_l] at h3
            linarith
          · have h1 : ∑ u, f' u v = ∑ u, f u v :=
              Finset.sum_congr rfl fun u _ => by simp [f', hv]
            have h2 : l' v = l v := by simp [l', hv]
            rw [h1, h2]; exact hopt.1.demand v
        spillover := fun v => by
          by_cases hv : v = j
          · subst hv
            rw [hS'_eq]
            have hdiag' : f' v v = f v v + δ := by simp [f']
            rw [hdiag']
            have hα1 : 0 ≤ 1 - (α v : ℝ) := sub_nonneg.mpr (α v).2.2
            have hα0 : 0 ≤ (α v : ℝ) := (α v).2.1
            rcases le_total S δ with hSδ | hδS
            · have : δ_s = S := min_eq_left hSδ
              rw [this, sub_self]
              exact mul_nonneg hα1 (by linarith)
            · have : δ_s = δ := min_eq_right hδS
              rw [this]
              have hsp := hopt.1.spillover v
              nlinarith
          · have h1 : ∑ u ∈ Finset.univ.erase v, f' u v =
                ∑ u ∈ Finset.univ.erase v, f u v :=
              Finset.sum_congr rfl fun u _ => by simp [f', hv]
            have h2 : f' v v = f v v := by simp [f', hv]
            rw [h1, h2]; exact hopt.1.spillover v
        capacity := fun u => by
          by_cases hu : u = j
          · subst hu
            have h1 : ∑ v, f' u v = f u u + δ := by
              rw [← Finset.add_sum_erase Finset.univ (fun v => f' u v) (Finset.mem_univ u)]
              have hz : ∑ v ∈ Finset.univ.erase u, f' u v = 0 :=
                Finset.sum_eq_zero fun v hv => by
                  have hvu : v ≠ u := Finset.ne_of_mem_erase hv
                  simp [f', hvu, hf_out v hvu]
              rw [hz, add_zero]
              simp [f']
            rw [h1]; linarith
          · have hle : ∑ v, f' u v ≤ ∑ v, f u v := by
              apply Finset.sum_le_sum
              intro v _
              by_cases hv : v = j
              · subst hv
                simp only [f', ↓reduceIte, hu]
                nlinarith [hopt.1.flow_nonneg u v]
              · simp [f', hv]
            exact le_trans hle (hopt.1.capacity u)
        link := fun u v huv => by
          by_cases hv : v = j
          · subst hv
            by_cases hu : u = v
            · exfalso; exact huv (hu ▸ hdiag v)
            · simp [f', hu, hopt.1.link u v huv]
          · simp [f', hv, hopt.1.link u v huv]
        flow_nonneg := fun u v => by
          by_cases hv : v = j
          · subst hv
            by_cases hu : u = v
            · subst hu; simp only [f', ↓reduceIte]; linarith [hopt.1.flow_nonneg u u]
            · simp only [f', ↓reduceIte, hu]
              exact mul_nonneg hscale_nn (hopt.1.flow_nonneg u v)
          · simp [f', hv, hopt.1.flow_nonneg u v]
        lost_nonneg := fun u => by
          by_cases hu : u = j
          · subst hu; simp only [l', ↓reduceIte]; linarith
          · simp [l', hu, hopt.1.lost_nonneg u] }
    have hobj' : dlpObjective c p f' l' ≤ dlpObjective c p f l := by
      have hrewrite : ∀ (g : DC N → DC N → ℝ) (q : DC N → ℝ),
          dlpObjective c p g q = ∑ v, (p v * q v + ∑ u, c u v * g u v) := by
        intro g q
        unfold dlpObjective
        rw [Finset.sum_add_distrib, Finset.sum_add_distrib, Finset.sum_comm]
      rw [hrewrite f' l', hrewrite f l]
      apply Finset.sum_le_sum
      intro v _
      by_cases hv : v = j
      · subst hv
        have hl'v : l' v = l v - δ_l := by simp [l']
        rw [hl'v]
        rw [← Finset.add_sum_erase _ (fun u => c u v * f' u v) (Finset.mem_univ v),
            ← Finset.add_sum_erase _ (fun u => c u v * f u v) (Finset.mem_univ v)]
        have hf'vv : f' v v = f v v + δ := by simp [f']
        rw [hf'vv]
        have hsp_diff : ∑ u ∈ Finset.univ.erase v, c u v * f u v -
            ∑ u ∈ Finset.univ.erase v, c u v * f' u v ≥ c v v * δ_s := by
          rw [← Finset.sum_sub_distrib]
          have h1 : ∑ u ∈ Finset.univ.erase v, c v v * (f u v - f' u v) = c v v * δ_s := by
            rw [← Finset.mul_sum, Finset.sum_sub_distrib, hS'_eq]
            dsimp only [S]; ring
          rw [← h1]
          apply Finset.sum_le_sum
          intro u hu
          have huv : u ≠ v := Finset.ne_of_mem_erase hu
          have hf'uv : f' u v = scale * f u v := by simp [f', huv]
          rw [hf'uv]
          have hdiff_nn : 0 ≤ f u v - scale * f u v := by
            nlinarith [hopt.1.flow_nonneg u v]
          by_cases hfuv0 : f u v = 0
          · simp [hfuv0]
          · have hlink : (u, v) ∈ A := by
              by_contra hnot
              exact hfuv0 (hopt.1.link u v hnot)
            have hc : c v v ≤ c u v := hA1.local_le_link u v hlink
            nlinarith
        have hpc : c v v ≤ p v := hA1.local_le_lost v
        dsimp only [δ_l] at *
        nlinarith
      · have h1 : l' v = l v := by simp [l', hv]
        have h2 : ∑ u, c u v * f' u v = ∑ u, c u v * f u v :=
          Finset.sum_congr rfl fun u _ => by simp [f', hv]
        rw [h1, h2]
    have hopt' : IsDLPOptimal A c p α m r f' l' :=
      ⟨hfeas', fun f'' l'' hf'' => le_trans hobj' (hopt.2 f'' l'' hf'')⟩
    refine ⟨f', l', hopt', ?_, ?_, ?_⟩
    · intro u v hvu hpos
      have huv_le : f' u v ≤ f u v := by
        by_cases hvj : v = j
        · subst hvj
          simp only [f', ↓reduceIte, Ne.symm hvu]
          nlinarith [hopt.1.flow_nonneg u v]
        · simp [f', hvj]
      have hfpos : 0 < f u v := lt_of_lt_of_le hpos huv_le
      have hu_ne : u ≠ j := by
        intro huj
        subst huj
        linarith [hf_out v hvu]
      have hf'uu : f' u u = f u u := by simp [f', hu_ne]
      rw [hf'uu]
      exact hlem8 u v hvu hfpos
    · intro hlt'
      have hf'jj : f' j j = f j j + δ := by simp [f']
      rw [hf'jj] at hlt' ⊢
      rcases le_total (m j - f j j) (r j - f j j) with hmr | hrm
      · have : δ = m j - f j j := min_eq_left hmr
        linarith
      · have : δ = r j - f j j := min_eq_right hrm
        linarith
    · intro u huj
      simp [f', huj]
  · refine ⟨f, l, hopt, hlem8, fun hlt' => (hlt hlt').elim, fun _ _ => rfl⟩

theorem solution {N : ℕ} (A : Set (DC N × DC N)) (c : DC N → DC N → ℝ) (p : DC N → ℝ)
    (α : DC N → unitInterval) (m r : DC N → ℝ) (hdiag : ∀ j, (j, j) ∈ A)
    (hA1 : Assumption1 A c p) (hA2 : Assumption2 A c) (hm : ∀ j, 0 ≤ m j) (hr : ∀ j, 0 ≤ r j) :
    ∃ f l, IsStructuredOptimal A c p α m r f l := by
  obtain ⟨f₀, l₀, hopt₀, hlem8₀⟩ := lemma_8 A c p α m r hdiag hA1 hA2 hm hr
  suffices h : ∀ S : Finset (DC N), ∃ f l,
      IsDLPOptimal A c p α m r f l ∧
      (∀ u v, v ≠ u → 0 < f u v → f u u = m u) ∧
      (∀ j ∈ S, f j j < m j → f j j = r j) by
    obtain ⟨f, l, hopt, hlem8, hcons⟩ := h Finset.univ
    exact ⟨f, l, hopt, hlem8, fun j hj => hcons j (Finset.mem_univ j) hj⟩
  intro S
  induction S using Finset.induction with
  | empty =>
    exact ⟨f₀, l₀, hopt₀, hlem8₀, fun _ h => (Finset.notMem_empty _ h).elim⟩
  | @insert j S' hjS' ih =>
    obtain ⟨f, l, hopt, hlem8, hcons⟩ := ih
    obtain ⟨f', l', hopt', hlem8', hj_fix, hother⟩ := fix_single_dc hdiag hA1 hopt hlem8 j
    refine ⟨f', l', hopt', hlem8', fun u hu hlt => ?_⟩
    rcases Finset.mem_insert.mp hu with rfl | huS'
    · exact hj_fix hlt
    · have huj : u ≠ j := fun h => hjS' (h ▸ huS')
      rw [hother u huj] at hlt ⊢
      exact hcons u huS' hlt
