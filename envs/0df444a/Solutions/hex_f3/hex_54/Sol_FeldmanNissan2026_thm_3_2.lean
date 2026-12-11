-- Prove2me | solution 1 for FeldmanNissan2026.thm_3_2
-- status  : ACCEPTED   (prove)
-- author  : @Max Petersen
-- created : 2026-12-11T00:07:51.324908+00:00
-- url     : https://prove2.me/submissions/1b288738-0873-43c9-8a79-d4a699ea162c

import Definitions.hex_b1.hex_bd.Def_FeldmanNissan2026_Defs
import Mathlib

set_option autoImplicit false

open FeldmanNissan2026

theorem mu2_ge_aux {v : Fin 6 → ℝ} {S B : Finset (Fin 6)} (hB : B ⊆ S) :
    min (val v B) (val v (S \ B)) ≤ mu2 v S := by
  unfold mu2
  exact Finset.le_sup' (s := S.powerset) (fun A => min (val v A) (val v (S \ A)))
    (Finset.mem_powerset.mpr hB)

theorem sqrt2_ge_one_aux : (1 : ℝ) ≤ Real.sqrt 2 := by
  have h : (1 : ℝ) = Real.sqrt 1 := by simp
  rw [h]; gcongr; norm_num

theorem sqrt2_gt_one_aux : (1 : ℝ) < Real.sqrt 2 := by
  have h : (1 : ℝ) = Real.sqrt 1 := by simp
  rw [h]; gcongr; norm_num

theorem vTight_nonneg_aux (i : Fin 6) : 0 ≤ vTight i := by
  fin_cases i <;> simp [vTight] <;> linarith [Real.sqrt_nonneg 2, sqrt2_ge_one_aux]

theorem val_mono_aux {A B : Finset (Fin 6)} (h : A ⊆ B) : val vTight A ≤ val vTight B := by
  unfold val
  exact Finset.sum_le_sum_of_subset_of_nonneg h (fun i _ _ => vTight_nonneg_aux i)

theorem val_le_of_subset_aux {A B : Finset (Fin 6)} (h : A ⊆ B) :
    val vTight A ≤ val vTight B := val_mono_aux h

-- lower bound: if a,b ∈ P, a≠b, and vTight a + vTight b ≥ T then T ≤ val P
theorem val_ge_pair_aux {P : Finset (Fin 6)} {a b : Fin 6} (ha : a ∈ P) (hb : b ∈ P) (hab : a ≠ b)
    (hval : (1 + Real.sqrt 2)/2 ≤ vTight a + vTight b) : (1 + Real.sqrt 2)/2 ≤ val vTight P := by
  have hsub : ({a, b} : Finset (Fin 6)) ⊆ P := by
    intro x hx; simp at hx; rcases hx with rfl | rfl; exact ha; exact hb
  have hle := val_mono_aux hsub
  have hpair : val vTight ({a, b} : Finset (Fin 6)) = vTight a + vTight b := by
    simp [val, Finset.sum_pair hab]
  linarith

theorem val_eq_aux (A : Finset (Fin 6)) : val vTight A = ∑ g ∈ A, vTight g := rfl

-- specific values
theorem v0 : vTight 0 = 1 := by simp [vTight]
theorem v1 : vTight 1 = 1 := by simp [vTight]
theorem v2 : vTight 2 = 1 := by simp [vTight]
theorem v3 : vTight 3 = (Real.sqrt 2 - 1)/2 := by simp [vTight]
theorem v4 : vTight 4 = 1/2 := by simp [vTight]
theorem v5 : vTight 5 = Real.sqrt 2 / 2 := by simp [vTight]

theorem sqrt2_le_two_aux : Real.sqrt 2 ≤ 2 := by
  have h : Real.sqrt 2 ≤ Real.sqrt 4 := Real.sqrt_le_sqrt (by norm_num)
  have h4 : Real.sqrt (4:ℝ) = 2 := by
    rw [show (4:ℝ) = 2^2 by norm_num]; exact Real.sqrt_sq (by norm_num)
  linarith [h, h4.le]

theorem pair_val_aux {a b : Fin 6} (hab : a ≠ b) :
    val vTight ({a,b} : Finset (Fin 6)) = vTight a + vTight b := by
  simp [val, Finset.sum_pair hab]

theorem third_elem_aux {Pj : Finset (Fin 6)} (hcard : 3 ≤ Pj.card) {u v : Fin 6} (huv : u ≠ v) :
    ∃ x ∈ Pj, x ≠ u ∧ x ≠ v := by
  by_contra hcon
  push Not at hcon
  have hsub : Pj ⊆ ({u, v} : Finset (Fin 6)) := by
    intro x hx
    simp only [Finset.mem_insert, Finset.mem_singleton]
    by_cases hxu : x = u
    · exact Or.inl hxu
    · exact Or.inr (hcon x hx hxu)
  have := Finset.card_le_card hsub
  simp [Finset.card_pair huv] at this
  omega


theorem card_four_le_aux {a : Fin 6} : ({a,3,4,5} : Finset (Fin 6)).card ≤ 4 := by
  have h1 : ({a,3,4,5} : Finset (Fin 6)).card ≤ ({3,4,5} : Finset (Fin 6)).card + 1 := Finset.card_insert_le _ _
  have h2 : ({3,4,5} : Finset (Fin 6)).card = 3 := by decide
  omega

theorem card_three_le_aux {a b c : Fin 6} : ({a,b,c} : Finset (Fin 6)).card ≤ 3 := by
  have h1 : ({a,b,c} : Finset (Fin 6)).card ≤ ({b,c} : Finset (Fin 6)).card + 1 := Finset.card_insert_le _ _
  have h2 : ({b,c} : Finset (Fin 6)).card ≤ ({c} : Finset (Fin 6)).card + 1 := Finset.card_insert_le _ _
  simp at h2
  omega


theorem good_split_aux {c : Fin 6} (hc012 : c = 0 ∨ c = 1 ∨ c = 2)
    {Z Pj : Finset (Fin 6)} (hZ : Z = {c}) (hPjcard : 3 ≤ Pj.card)
    (hPjdisj : ∀ g ∈ Pj, g ∉ Z) :
    ∃ B : Finset (Fin 6), B ⊆ (Z ∪ Pj) ∧ (1 + Real.sqrt 2)/2 ≤ val vTight B ∧
      (1 + Real.sqrt 2)/2 ≤ val vTight ((Z ∪ Pj) \ B) := by
  have hvc : vTight c = 1 := by rcases hc012 with rfl|rfl|rfl <;> simp [vTight]
  have hcPj : c ∉ Pj := fun hc => hPjdisj c hc (by rw [hZ]; simp)
  -- the two other unit goods
  obtain ⟨u, v, hu012, hv012, huvne, hu_ne_c, hv_ne_c, hunit_cover⟩ :
      ∃ u v : Fin 6, (u = 0 ∨ u = 1 ∨ u = 2) ∧ (v = 0 ∨ v = 1 ∨ v = 2) ∧ u ≠ v ∧ u ≠ c ∧ v ≠ c ∧
        ∀ g : Fin 6, (g = 0 ∨ g = 1 ∨ g = 2) → g = c ∨ g = u ∨ g = v := by
    rcases hc012 with rfl|rfl|rfl
    · exact ⟨1, 2, by simp, by simp, by simp, by simp, by simp, by intro g hg; fin_cases g <;> simp_all⟩
    · exact ⟨0, 2, by simp, by simp, by simp, by simp, by simp, by intro g hg; fin_cases g <;> simp_all⟩
    · exact ⟨0, 1, by simp, by simp, by simp, by simp, by simp, by intro g hg; fin_cases g <;> simp_all⟩
  have hvu : vTight u = 1 := by rcases hu012 with rfl|rfl|rfl <;> simp [vTight]
  have hvv : vTight v = 1 := by rcases hv012 with rfl|rfl|rfl <;> simp [vTight]
  -- pair values
  have hpair_cu : val vTight ({c,u} : Finset (Fin 6)) = 2 := by
    rw [pair_val_aux (Ne.symm hu_ne_c), hvc, hvu]; norm_num
  have hpair_cv : val vTight ({c,v} : Finset (Fin 6)) = 2 := by
    rw [pair_val_aux (Ne.symm hv_ne_c), hvc, hvv]; norm_num
  have hpair_u3 : val vTight ({u,3} : Finset (Fin 6)) = (1 + Real.sqrt 2)/2 := by
    have hne : u ≠ 3 := by rcases hu012 with rfl|rfl|rfl <;> simp
    rw [pair_val_aux hne, hvu, v3]; ring
  have hpair_v3 : val vTight ({v,3} : Finset (Fin 6)) = (1 + Real.sqrt 2)/2 := by
    have hne : v ≠ 3 := by rcases hv012 with rfl|rfl|rfl <;> simp
    rw [pair_val_aux hne, hvv, v3]; ring
  have hpair_c3 : val vTight ({c,3} : Finset (Fin 6)) = (1 + Real.sqrt 2)/2 := by
    have hne : c ≠ 3 := by rcases hc012 with rfl|rfl|rfl <;> simp
    rw [pair_val_aux hne, hvc, v3]; ring
  have hpair_c4 : (1 + Real.sqrt 2)/2 ≤ val vTight ({c,4} : Finset (Fin 6)) := by
    have hne : c ≠ 4 := by rcases hc012 with rfl|rfl|rfl <;> simp
    rw [pair_val_aux hne, hvc, v4]
    have := sqrt2_le_two_aux; linarith
  have hpair_c5 : (1 + Real.sqrt 2)/2 ≤ val vTight ({c,5} : Finset (Fin 6)) := by
    have hne : c ≠ 5 := by rcases hc012 with rfl|rfl|rfl <;> simp
    rw [pair_val_aux hne, hvc, v5]
    have := Real.sqrt_nonneg 2; linarith
  have hpair_45 : val vTight ({4,5} : Finset (Fin 6)) = (1 + Real.sqrt 2)/2 := by
    rw [pair_val_aux (by simp : (4:Fin 6) ≠ 5), v4, v5]; ring
  -- helper: if B = {a,b} ⊆ Z∪Pj and complement contains pair {p,q} with val ≥ T, done. Generic closer:
  -- We'll prove each case by providing B and pair subset for complement, using val_mono.
  have hsqrt2le := sqrt2_le_two_aux
  by_cases huP : u ∈ Pj <;> by_cases hvP : v ∈ Pj
  · -- Case A: both u,v ∈ Pj. B={c,u}, complement ⊇ {v,x}, x third element of Pj.
    obtain ⟨x, hxP, hxu, hxv⟩ := third_elem_aux hPjcard huvne
    have hx_ne_c : x ≠ c := fun hh => hcPj (hh ▸ hxP)
    have hx345 : x = 3 ∨ x = 4 ∨ x = 5 := by
      by_contra hcon
      push Not at hcon
      obtain ⟨h3, h4, h5⟩ := hcon
      -- x.val < 6 and x ≠ 3,4,5 ⇒ x.val ∈ {0,1,2} ⇒ x ∈ {0,1,2} as Fin
      have hxlt : x.val < 6 := x.isLt
      have hx012 : x = 0 ∨ x = 1 ∨ x = 2 := by
        have h01 : x.val = 0 ∨ x.val = 1 ∨ x.val = 2 := by
          have e3 : x.val ≠ 3 := fun hh => h3 (Fin.ext hh)
          have e4 : x.val ≠ 4 := fun hh => h4 (Fin.ext hh)
          have e5 : x.val ≠ 5 := fun hh => h5 (Fin.ext hh)
          omega
        rcases h01 with hh|hh|hh
        · exact Or.inl (Fin.ext hh)
        · exact Or.inr (Or.inl (Fin.ext hh))
        · exact Or.inr (Or.inr (Fin.ext hh))
      rcases hunit_cover x hx012 with hh|hh|hh
      · exact hx_ne_c hh
      · exact hxu hh
      · exact hxv hh
    have hvx : (1 + Real.sqrt 2)/2 ≤ vTight v + vTight x := by
      rw [hvv]
      rcases hx345 with rfl|rfl|rfl <;> simp [vTight] <;> linarith [hsqrt2le, Real.sqrt_nonneg 2]
    refine ⟨{c,u}, ?_, ?_, ?_⟩
    · intro g hg; simp at hg; rcases hg with rfl|rfl
      · exact Finset.mem_union_left _ (by rw [hZ]; simp)
      · exact Finset.mem_union_right _ huP
    · rw [hpair_cu]; linarith [Real.sqrt_nonneg 2, sqrt2_ge_one_aux]
    · have hsub : ({v,x} : Finset (Fin 6)) ⊆ (Z ∪ Pj) \ {c,u} := by
        intro g hg; simp at hg; rcases hg with rfl|rfl
        · simp only [Finset.mem_sdiff, Finset.mem_union, Finset.mem_insert, Finset.mem_singleton]
          refine ⟨Or.inr hvP, ?_⟩
          simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
          exact ⟨hv_ne_c, fun hh => huvne hh.symm⟩
        · simp only [Finset.mem_sdiff, Finset.mem_union, Finset.mem_insert, Finset.mem_singleton]
          refine ⟨Or.inr hxP, ?_⟩
          simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
          exact ⟨hx_ne_c, hxu⟩
      have hle := val_mono_aux hsub
      have hne_vx : v ≠ x := fun hh => hxv hh.symm
      rw [pair_val_aux hne_vx] at hle
      linarith [hle, hvx]
  · -- Case B1: u∈Pj, v∉Pj
    by_cases h5P : (5:Fin 6) ∈ Pj <;> by_cases h3P : (3:Fin 6) ∈ Pj
    · -- B={u,3}, complement ⊇ {c,5}
      refine ⟨{u,3}, ?_, ?_, ?_⟩
      · intro g hg; simp at hg; rcases hg with rfl|rfl
        · exact Finset.mem_union_right _ huP
        · exact Finset.mem_union_right _ h3P
      · rw [hpair_u3]
      · have hsub : ({c,5} : Finset (Fin 6)) ⊆ (Z ∪ Pj) \ {u,3} := by
          intro g hg; simp at hg; rcases hg with rfl|rfl
          · simp only [Finset.mem_sdiff, Finset.mem_union, Finset.mem_insert, Finset.mem_singleton]
            refine ⟨Or.inl (by rw [hZ]; simp), ?_⟩
            simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
            exact ⟨hu_ne_c.symm, by rcases hc012 with rfl|rfl|rfl <;> simp⟩
          · simp only [Finset.mem_sdiff, Finset.mem_union, Finset.mem_insert, Finset.mem_singleton]
            refine ⟨Or.inr h5P, ?_⟩
            simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
            exact ⟨by rcases hu012 with rfl|rfl|rfl <;> simp, by simp⟩
        have hle := val_mono_aux hsub
        linarith [hle, hpair_c5]
    · -- 3∉Pj, 5∈Pj, u∈Pj, v∉Pj ⇒ Pj⊆{u,4,5}, card≥3 ⇒ 4∈Pj. B={c,u}, complement⊇{4,5}
      have h4P : (4:Fin 6) ∈ Pj := by
        by_contra h4
        have hsub : Pj ⊆ ({u,4,5} : Finset (Fin 6)) := by
          intro g hg
          have hg_ne_c : g ≠ c := fun hh => hcPj (hh ▸ hg)
          -- g ∈ Pj, g≠c, and g≠v (else v∈Pj), g≠3,g≠4
          fin_cases g
          · rcases hunit_cover 0 (by simp) with hh|hh|hh
            · exact absurd hh hg_ne_c
            · simp [hh]
            · exact absurd (hh ▸ hg) hvP
          · rcases hunit_cover 1 (by simp) with hh|hh|hh
            · exact absurd hh hg_ne_c
            · simp [hh]
            · exact absurd (hh ▸ hg) hvP
          · rcases hunit_cover 2 (by simp) with hh|hh|hh
            · exact absurd hh hg_ne_c
            · simp [hh]
            · exact absurd (hh ▸ hg) hvP
          · exact absurd hg h3P
          · exact absurd hg h4
          · simp
        have hcardle := Finset.card_le_card hsub
        have hcard_trip : ({u,4,5} : Finset (Fin 6)).card = 3 := by
          rw [Finset.card_insert_of_notMem (by simp only [Finset.mem_insert, Finset.mem_singleton, not_or]; exact ⟨by rcases hu012 with rfl|rfl|rfl <;> simp, by rcases hu012 with rfl|rfl|rfl <;> simp⟩)]
          decide
        have heq : Pj = ({u,4,5} : Finset (Fin 6)) := Finset.eq_of_subset_of_card_le hsub (by omega)
        have h4mem : (4:Fin 6) ∈ Pj := by rw [heq]; simp
        exact h4 h4mem
      refine ⟨{c,u}, ?_, ?_, ?_⟩
      · intro g hg; simp at hg; rcases hg with rfl|rfl
        · exact Finset.mem_union_left _ (by rw [hZ]; simp)
        · exact Finset.mem_union_right _ huP
      · rw [hpair_cu]; linarith [Real.sqrt_nonneg 2, sqrt2_ge_one_aux]
      · have hsub : ({4,5} : Finset (Fin 6)) ⊆ (Z ∪ Pj) \ {c,u} := by
          intro g hg; simp at hg; rcases hg with rfl|rfl
          · simp only [Finset.mem_sdiff, Finset.mem_union, Finset.mem_insert, Finset.mem_singleton]
            refine ⟨Or.inr h4P, ?_⟩
            simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
            exact ⟨by rcases hc012 with rfl|rfl|rfl <;> simp, by rcases hu012 with rfl|rfl|rfl <;> simp⟩
          · simp only [Finset.mem_sdiff, Finset.mem_union, Finset.mem_insert, Finset.mem_singleton]
            refine ⟨Or.inr h5P, ?_⟩
            simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
            exact ⟨by rcases hc012 with rfl|rfl|rfl <;> simp, by rcases hu012 with rfl|rfl|rfl <;> simp⟩
        have hle := val_mono_aux hsub
        rw [hpair_45] at hle; exact hle
    · -- 5∉Pj, 3∈Pj: B={u,3}, complement ⊇{c,4} (4∈Pj forced)
      have h4P : (4:Fin 6) ∈ Pj := by
        by_contra h4
        have hsub : Pj ⊆ ({u,3,4} : Finset (Fin 6)) := by
          intro g hg
          have hg_ne_c : g ≠ c := fun hh => hcPj (hh ▸ hg)
          fin_cases g
          · rcases hunit_cover 0 (by simp) with hh|hh|hh
            · exact absurd hh hg_ne_c
            · simp [hh]
            · exact absurd (hh ▸ hg) hvP
          · rcases hunit_cover 1 (by simp) with hh|hh|hh
            · exact absurd hh hg_ne_c
            · simp [hh]
            · exact absurd (hh ▸ hg) hvP
          · rcases hunit_cover 2 (by simp) with hh|hh|hh
            · exact absurd hh hg_ne_c
            · simp [hh]
            · exact absurd (hh ▸ hg) hvP
          · simp
          · exact absurd hg h4
          · exact absurd hg h5P
        have hcardle := Finset.card_le_card hsub
        have hcard_trip : ({u,3,4} : Finset (Fin 6)).card = 3 := by
          rw [Finset.card_insert_of_notMem (by simp only [Finset.mem_insert, Finset.mem_singleton, not_or]; exact ⟨by rcases hu012 with rfl|rfl|rfl <;> simp, by rcases hu012 with rfl|rfl|rfl <;> simp⟩)]
          decide
        have heq : Pj = ({u,3,4} : Finset (Fin 6)) := Finset.eq_of_subset_of_card_le hsub (by omega)
        have h4mem : (4:Fin 6) ∈ Pj := by rw [heq]; simp
        exact h4 h4mem
      refine ⟨{u,3}, ?_, ?_, ?_⟩
      · intro g hg; simp at hg; rcases hg with rfl|rfl
        · exact Finset.mem_union_right _ huP
        · exact Finset.mem_union_right _ h3P
      · rw [hpair_u3]
      · have hsub : ({c,4} : Finset (Fin 6)) ⊆ (Z ∪ Pj) \ {u,3} := by
          intro g hg; simp at hg; rcases hg with rfl|rfl
          · simp only [Finset.mem_sdiff, Finset.mem_union, Finset.mem_insert, Finset.mem_singleton]
            refine ⟨Or.inl (by rw [hZ]; simp), ?_⟩
            simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
            exact ⟨hu_ne_c.symm, by rcases hc012 with rfl|rfl|rfl <;> simp⟩
          · simp only [Finset.mem_sdiff, Finset.mem_union, Finset.mem_insert, Finset.mem_singleton]
            refine ⟨Or.inr h4P, ?_⟩
            simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
            exact ⟨by rcases hu012 with rfl|rfl|rfl <;> simp, by simp⟩
        have hle := val_mono_aux hsub
        linarith [hle, hpair_c4]
    · -- 5∉,3∉: Pj⊆{u,4}?? card≥3 impossible... Pj elements are among univ\{c}, excluding v,3,5: only u,4 remain (plus? units c,u,v excluded c,v) => card≤2 contradiction
      exfalso
      have hsub : Pj ⊆ ({u,4} : Finset (Fin 6)) := by
        intro g hg
        have hg_ne_c : g ≠ c := fun hh => hcPj (hh ▸ hg)
        fin_cases g
        · rcases hunit_cover 0 (by simp) with hh|hh|hh
          · exact absurd hh hg_ne_c
          · simp [hh]
          · exact absurd (hh ▸ hg) hvP
        · rcases hunit_cover 1 (by simp) with hh|hh|hh
          · exact absurd hh hg_ne_c
          · simp [hh]
          · exact absurd (hh ▸ hg) hvP
        · rcases hunit_cover 2 (by simp) with hh|hh|hh
          · exact absurd hh hg_ne_c
          · simp [hh]
          · exact absurd (hh ▸ hg) hvP
        · exact absurd hg h3P
        · simp
        · exact absurd hg h5P
      have hcardle := Finset.card_le_card hsub
      have hne : u ≠ 4 := by rcases hu012 with rfl|rfl|rfl <;> simp
      simp [Finset.card_pair hne] at hcardle
      omega
  · -- Case B2 symmetric: u∉Pj, v∈Pj. Mirror of B1 with u↔v (hfeas...). Reuse by swapping names manually.
    by_cases h5P : (5:Fin 6) ∈ Pj <;> by_cases h3P : (3:Fin 6) ∈ Pj
    · refine ⟨{v,3}, ?_, ?_, ?_⟩
      · intro g hg; simp at hg; rcases hg with rfl|rfl
        · exact Finset.mem_union_right _ hvP
        · exact Finset.mem_union_right _ h3P
      · rw [hpair_v3]
      · have hsub : ({c,5} : Finset (Fin 6)) ⊆ (Z ∪ Pj) \ {v,3} := by
          intro g hg; simp at hg; rcases hg with rfl|rfl
          · simp only [Finset.mem_sdiff, Finset.mem_union, Finset.mem_insert, Finset.mem_singleton]
            refine ⟨Or.inl (by rw [hZ]; simp), ?_⟩
            simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
            exact ⟨hv_ne_c.symm, by rcases hc012 with rfl|rfl|rfl <;> simp⟩
          · simp only [Finset.mem_sdiff, Finset.mem_union, Finset.mem_insert, Finset.mem_singleton]
            refine ⟨Or.inr h5P, ?_⟩
            simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
            exact ⟨by rcases hv012 with rfl|rfl|rfl <;> simp, by simp⟩
        have hle := val_mono_aux hsub
        linarith [hle, hpair_c5]
    · have h4P : (4:Fin 6) ∈ Pj := by
        by_contra h4
        have hsub : Pj ⊆ ({v,4,5} : Finset (Fin 6)) := by
          intro g hg
          have hg_ne_c : g ≠ c := fun hh => hcPj (hh ▸ hg)
          fin_cases g
          · rcases hunit_cover 0 (by simp) with hh|hh|hh
            · exact absurd hh hg_ne_c
            · exact absurd (hh ▸ hg) huP
            · simp [hh]
          · rcases hunit_cover 1 (by simp) with hh|hh|hh
            · exact absurd hh hg_ne_c
            · exact absurd (hh ▸ hg) huP
            · simp [hh]
          · rcases hunit_cover 2 (by simp) with hh|hh|hh
            · exact absurd hh hg_ne_c
            · exact absurd (hh ▸ hg) huP
            · simp [hh]
          · exact absurd hg h3P
          · exact absurd hg h4
          · simp
        have hcardle := Finset.card_le_card hsub
        have hcard_trip : ({v,4,5} : Finset (Fin 6)).card = 3 := by
          rw [Finset.card_insert_of_notMem (by simp only [Finset.mem_insert, Finset.mem_singleton, not_or]; exact ⟨by rcases hv012 with rfl|rfl|rfl <;> simp, by rcases hv012 with rfl|rfl|rfl <;> simp⟩)]
          decide
        have heq : Pj = ({v,4,5} : Finset (Fin 6)) := Finset.eq_of_subset_of_card_le hsub (by omega)
        have h4mem : (4:Fin 6) ∈ Pj := by rw [heq]; simp
        exact h4 h4mem
      refine ⟨{c,v}, ?_, ?_, ?_⟩
      · intro g hg; simp at hg; rcases hg with rfl|rfl
        · exact Finset.mem_union_left _ (by rw [hZ]; simp)
        · exact Finset.mem_union_right _ hvP
      · rw [hpair_cv]; linarith [Real.sqrt_nonneg 2, sqrt2_ge_one_aux]
      · have hsub : ({4,5} : Finset (Fin 6)) ⊆ (Z ∪ Pj) \ {c,v} := by
          intro g hg; simp at hg; rcases hg with rfl|rfl
          · simp only [Finset.mem_sdiff, Finset.mem_union, Finset.mem_insert, Finset.mem_singleton]
            refine ⟨Or.inr h4P, ?_⟩
            simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
            exact ⟨by rcases hc012 with rfl|rfl|rfl <;> simp, by rcases hv012 with rfl|rfl|rfl <;> simp⟩
          · simp only [Finset.mem_sdiff, Finset.mem_union, Finset.mem_insert, Finset.mem_singleton]
            refine ⟨Or.inr h5P, ?_⟩
            simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
            exact ⟨by rcases hc012 with rfl|rfl|rfl <;> simp, by rcases hv012 with rfl|rfl|rfl <;> simp⟩
        have hle := val_mono_aux hsub
        rw [hpair_45] at hle; exact hle
    · have h4P : (4:Fin 6) ∈ Pj := by
        by_contra h4
        have hsub : Pj ⊆ ({v,3,4} : Finset (Fin 6)) := by
          intro g hg
          have hg_ne_c : g ≠ c := fun hh => hcPj (hh ▸ hg)
          fin_cases g
          · rcases hunit_cover 0 (by simp) with hh|hh|hh
            · exact absurd hh hg_ne_c
            · exact absurd (hh ▸ hg) huP
            · simp [hh]
          · rcases hunit_cover 1 (by simp) with hh|hh|hh
            · exact absurd hh hg_ne_c
            · exact absurd (hh ▸ hg) huP
            · simp [hh]
          · rcases hunit_cover 2 (by simp) with hh|hh|hh
            · exact absurd hh hg_ne_c
            · exact absurd (hh ▸ hg) huP
            · simp [hh]
          · simp
          · exact absurd hg h4
          · exact absurd hg h5P
        have hcardle := Finset.card_le_card hsub
        have hcard_trip : ({v,3,4} : Finset (Fin 6)).card = 3 := by
          rw [Finset.card_insert_of_notMem (by simp only [Finset.mem_insert, Finset.mem_singleton, not_or]; exact ⟨by rcases hv012 with rfl|rfl|rfl <;> simp, by rcases hv012 with rfl|rfl|rfl <;> simp⟩)]
          decide
        have heq : Pj = ({v,3,4} : Finset (Fin 6)) := Finset.eq_of_subset_of_card_le hsub (by omega)
        have h4mem : (4:Fin 6) ∈ Pj := by rw [heq]; simp
        exact h4 h4mem
      refine ⟨{v,3}, ?_, ?_, ?_⟩
      · intro g hg; simp at hg; rcases hg with rfl|rfl
        · exact Finset.mem_union_right _ hvP
        · exact Finset.mem_union_right _ h3P
      · rw [hpair_v3]
      · have hsub : ({c,4} : Finset (Fin 6)) ⊆ (Z ∪ Pj) \ {v,3} := by
          intro g hg; simp at hg; rcases hg with rfl|rfl
          · simp only [Finset.mem_sdiff, Finset.mem_union, Finset.mem_insert, Finset.mem_singleton]
            refine ⟨Or.inl (by rw [hZ]; simp), ?_⟩
            simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
            exact ⟨hv_ne_c.symm, by rcases hc012 with rfl|rfl|rfl <;> simp⟩
          · simp only [Finset.mem_sdiff, Finset.mem_union, Finset.mem_insert, Finset.mem_singleton]
            refine ⟨Or.inr h4P, ?_⟩
            simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
            exact ⟨by rcases hv012 with rfl|rfl|rfl <;> simp, by simp⟩
        have hle := val_mono_aux hsub
        linarith [hle, hpair_c4]
    · exfalso
      have hsub : Pj ⊆ ({v,4} : Finset (Fin 6)) := by
        intro g hg
        have hg_ne_c : g ≠ c := fun hh => hcPj (hh ▸ hg)
        fin_cases g
        · rcases hunit_cover 0 (by simp) with hh|hh|hh
          · exact absurd hh hg_ne_c
          · exact absurd (hh ▸ hg) huP
          · simp [hh]
        · rcases hunit_cover 1 (by simp) with hh|hh|hh
          · exact absurd hh hg_ne_c
          · exact absurd (hh ▸ hg) huP
          · simp [hh]
        · rcases hunit_cover 2 (by simp) with hh|hh|hh
          · exact absurd hh hg_ne_c
          · exact absurd (hh ▸ hg) huP
          · simp [hh]
        · exact absurd hg h3P
        · simp
        · exact absurd hg h5P
      have hcardle := Finset.card_le_card hsub
      have hne : v ≠ 4 := by rcases hv012 with rfl|rfl|rfl <;> simp
      simp [Finset.card_pair hne] at hcardle
      omega
  · -- Case C: neither u nor v in Pj ⇒ Pj={3,4,5}
    have hPj345 : Pj ⊆ ({3,4,5} : Finset (Fin 6)) := by
      intro g hg
      have hg_ne_c : g ≠ c := fun hh => hcPj (hh ▸ hg)
      fin_cases g
      · rcases hunit_cover 0 (by simp) with hh|hh|hh
        · exact absurd hh hg_ne_c
        · exact absurd (hh ▸ hg) huP
        · exact absurd (hh ▸ hg) hvP
      · rcases hunit_cover 1 (by simp) with hh|hh|hh
        · exact absurd hh hg_ne_c
        · exact absurd (hh ▸ hg) huP
        · exact absurd (hh ▸ hg) hvP
      · rcases hunit_cover 2 (by simp) with hh|hh|hh
        · exact absurd hh hg_ne_c
        · exact absurd (hh ▸ hg) huP
        · exact absurd (hh ▸ hg) hvP
      · simp
      · simp
      · simp
    have heq : Pj = ({3,4,5} : Finset (Fin 6)) := by
      apply Finset.eq_of_subset_of_card_le hPj345
      simp; omega
    have h3P : (3:Fin 6) ∈ Pj := by rw [heq]; simp
    have h4P : (4:Fin 6) ∈ Pj := by rw [heq]; simp
    have h5P : (5:Fin 6) ∈ Pj := by rw [heq]; simp
    refine ⟨{c,3}, ?_, ?_, ?_⟩
    · intro g hg; simp at hg; rcases hg with rfl|rfl
      · exact Finset.mem_union_left _ (by rw [hZ]; simp)
      · exact Finset.mem_union_right _ h3P
    · rw [hpair_c3]
    · have hsub : ({4,5} : Finset (Fin 6)) ⊆ (Z ∪ Pj) \ {c,3} := by
        intro g hg; simp at hg; rcases hg with rfl|rfl
        · simp only [Finset.mem_sdiff, Finset.mem_union, Finset.mem_insert, Finset.mem_singleton]
          refine ⟨Or.inr h4P, ?_⟩
          simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
          exact ⟨by rcases hc012 with rfl|rfl|rfl <;> simp, by simp⟩
        · simp only [Finset.mem_sdiff, Finset.mem_union, Finset.mem_insert, Finset.mem_singleton]
          refine ⟨Or.inr h5P, ?_⟩
          simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
          exact ⟨by rcases hc012 with rfl|rfl|rfl <;> simp, by simp⟩
      have hle := val_mono_aux hsub
      rw [hpair_45] at hle; exact hle

theorem solution (α : ℝ) (h1 : γ < α) (h2 : α ≤ 1) :
    ¬ IsFeasible vTight 3 α ({3, 4, 5} : Finset (Fin 6)) ∧
      ∀ Z : Finset (Fin 6), Z ⊆ ({0, 1, 2} : Finset (Fin 6)) →
        ¬ (IsFeasible vTight 3 α Z ∧ IsFeasible vTight 3 α ({0, 1, 2} \ Z)) := by
  have hγpos : 0 < γ := by
    unfold γ; have h1lt := sqrt2_gt_one_aux; linarith [h1lt]
  have hαpos : 0 < α := lt_trans hγpos h1
  have hsqrt2sq : (Real.sqrt 2)^2 = 2 := Real.sq_sqrt (by norm_num)
  have hT : γ * ((1 + Real.sqrt 2)/2) = 1 := by
    unfold γ; nlinarith [hsqrt2sq]
  have hT2 : γ * (1 + Real.sqrt 2 / 2) = Real.sqrt 2 := by
    unfold γ
    have : (2 * (Real.sqrt 2 - 1)) * (1 + Real.sqrt 2 / 2) = Real.sqrt 2 := by
      nlinarith [hsqrt2sq]
    linarith [this]
  -- key numeric: α * T > 1 and α * (1+√2/2) > √2
  have hαT : 1 < α * ((1 + Real.sqrt 2)/2) := by
    have := mul_lt_mul_of_pos_right h1 (show (0:ℝ) < (1 + Real.sqrt 2)/2 by positivity)
    rw [hT] at this; exact this
  have hαT2 : Real.sqrt 2 < α * (1 + Real.sqrt 2 / 2) := by
    have := mul_lt_mul_of_pos_right h1 (show (0:ℝ) < 1 + Real.sqrt 2 / 2 by positivity)
    rw [hT2] at this; exact this
  constructor
  · -- Part 1
    rintro ⟨Y, hY, hfeas⟩
    -- pigeonhole on {0,1,2} into Fin 2 fibres
    have hmaps : ∀ g ∈ ({0,1,2} : Finset (Fin 6)), Y g ∈ Finset.univ.image (fun j : Fin 2 => some j) := by
      intro g hg
      have hne : Y g ≠ none := by
        intro hh
        have hmem : g ∈ ({3,4,5} : Finset (Fin 6)) := (hY g).mp hh
        simp at hg hmem
        rcases hg with rfl|rfl|rfl <;> revert hmem <;> decide
      simp only [Finset.mem_image, Finset.mem_univ, true_and]
      cases h : Y g with
      | none => exact absurd h hne
      | some j => exact ⟨j, rfl⟩
    have hcardlt : (Finset.univ.image (fun j : Fin 2 => some j)).card < ({0,1,2} : Finset (Fin 6)).card := by
      have h1 : (Finset.univ.image (fun j : Fin 2 => some j)).card ≤ 2 := by
        calc _ ≤ Finset.univ.card := Finset.card_image_le
        _ = 2 := by simp
      have h2 : ({0,1,2} : Finset (Fin 6)).card = 3 := by decide
      omega
    obtain ⟨a, ha, b, hb, hab, hYab⟩ :=
      Finset.exists_ne_map_eq_of_card_lt_of_maps_to hcardlt hmaps
    -- Y a = some j
    obtain ⟨j, hj⟩ : ∃ j, Y a = some j := by
      have hne : Y a ≠ none := by
        intro hh
        have hmem : a ∈ ({3,4,5} : Finset (Fin 6)) := (hY a).mp hh
        simp at ha hmem
        rcases ha with rfl|rfl|rfl <;> revert hmem <;> decide
      cases h : Y a with
      | none => exact absurd h hne
      | some j => exact ⟨j, rfl⟩
    have hYb : Y b = some j := by rw [← hYab, hj]
    -- Pj = {g | Y g = some j} ∩ univ ; U = {3,4,5} ∪ Pj
    set Pj := Finset.univ.filter (fun g => Y g = some j) with hPj
    have haP : a ∈ Pj := by simp [hPj, hj]
    have hbP : b ∈ Pj := by simp [hPj, hYb]
    have hfeasj := hfeas j
    -- B = {a,5} ⊆ U
    have hBU : ({a, 5} : Finset (Fin 6)) ⊆ ({3,4,5} : Finset (Fin 6)) ∪ Pj := by
      intro x hx; simp at hx; rcases hx with rfl|rfl
      · exact Finset.mem_union_right _ haP
      · exact Finset.mem_union_left _ (by simp)
    have hmu := mu2_ge_aux (v := vTight) (S := ({3,4,5} : Finset (Fin 6)) ∪ Pj) (B := {a,5}) hBU
    -- val B ≥ 1 + √2/2 : a ∈ {0,1,2} so vTight a =1
    have hva : vTight a = 1 := by
      simp at ha; rcases ha with rfl|rfl|rfl <;> simp [vTight]
    have hvalB : val vTight ({a,5} : Finset (Fin 6)) = 1 + Real.sqrt 2 / 2 := by
      have hne : a ≠ 5 := by simp at ha; rcases ha with rfl|rfl|rfl <;> simp
      simp [val, Finset.sum_pair hne, hva, v5]
    have hvalA : val vTight ({3,4,5} : Finset (Fin 6)) = Real.sqrt 2 := by
      simp [val, vTight]; ring
    have hmin : (1 + Real.sqrt 2 / 2) ≤ mu2 vTight (({3,4,5} : Finset (Fin 6)) ∪ Pj) := by
      have hle : min (val vTight ({a,5} : Finset (Fin 6))) (val vTight ((({3,4,5} : Finset (Fin 6)) ∪ Pj) \ {a,5}))
          ≤ mu2 vTight (({3,4,5} : Finset (Fin 6)) ∪ Pj) := hmu
      -- need other side ≥ 1+√2/2 as well: complement contains b and 5? 5 ∈ B so removed. Hmm complement contains b (val1), 3,4 (0.207+0.5) ... remaining in A\{a,5} = {3,4} plus b plus maybe other of {0,1,2}
      -- val complement ≥ val {b,3,4} = 1 + 0.207+0.5 = 1.707 = 1+√2/2 ✓ (since (√2-1)/2+1/2 = √2/2)
      have hsub2 : ({b,3,4} : Finset (Fin 6)) ⊆ (({3,4,5} : Finset (Fin 6)) ∪ Pj) \ {a,5} := by
        intro x hx; simp at hx
        rcases hx with rfl|rfl|rfl
        · simp only [Finset.mem_sdiff, Finset.mem_union, Finset.mem_insert, Finset.mem_singleton]
          refine ⟨Or.inr hbP, ?_⟩; simp only [Finset.mem_insert, Finset.mem_singleton, not_or]; exact ⟨fun hh => hab hh.symm, fun hh => by rw [hh] at hb; simp at hb⟩
        · simp only [Finset.mem_sdiff, Finset.mem_union, Finset.mem_insert, Finset.mem_singleton]
          exact ⟨Or.inl (by simp), by simp [show (3:Fin 6) ≠ a from by simp at ha; rcases ha with rfl|rfl|rfl <;> simp]⟩
        · simp only [Finset.mem_sdiff, Finset.mem_union, Finset.mem_insert, Finset.mem_singleton]
          exact ⟨Or.inl (by simp), by simp [show (4:Fin 6) ≠ a from by simp at ha; rcases ha with rfl|rfl|rfl <;> simp]⟩
      have hvalsub := val_mono_aux hsub2
      have hvalb34 : val vTight ({b,3,4} : Finset (Fin 6)) = 1 + Real.sqrt 2 / 2 := by
        have hbv : vTight b = 1 := by simp at hb; rcases hb with rfl|rfl|rfl <;> simp [vTight]
        have hb3 : b ≠ 3 := by simp at hb; rcases hb with rfl|rfl|rfl <;> simp
        have hb4 : b ≠ 4 := by simp at hb; rcases hb with rfl|rfl|rfl <;> simp
        have h34 : (3:Fin 6) ≠ 4 := by simp
        have hsum : val vTight ({b,3,4} : Finset (Fin 6)) = vTight b + vTight 3 + vTight 4 := by
          unfold val
          rw [Finset.sum_insert (by simp [hb3, hb4] : b ∉ ({3,4} : Finset (Fin 6))), Finset.sum_pair h34]; ring
        rw [hsum, hbv, v3, v4]; ring
      have hcomp : (1 + Real.sqrt 2 / 2) ≤ val vTight ((({3,4,5} : Finset (Fin 6)) ∪ Pj) \ {a,5}) := by
        rw [← hvalb34]; exact hvalsub
      rw [hvalB] at hle
      have : min (1 + Real.sqrt 2 / 2) (val vTight ((({3,4,5} : Finset (Fin 6)) ∪ Pj) \ {a,5})) = 1 + Real.sqrt 2 / 2 :=
        min_eq_left hcomp
      rw [this] at hle; exact hle
    have hle2 : α * (1 + Real.sqrt 2 / 2) ≤ α * mu2 vTight (({3,4,5} : Finset (Fin 6)) ∪ Pj) :=
      mul_le_mul_of_nonneg_left hmin (le_of_lt hαpos)
    rw [hvalA] at hfeasj
    linarith [hαT2, hle2, hfeasj]
  · -- Part 2
    intro Z hZ hboth
    obtain ⟨hZfeas, hCfeas⟩ := hboth
    -- cases on Z.card
    have hZcard_le : Z.card ≤ 3 := by
      have := Finset.card_le_card hZ
      simp at this ⊢; omega
    -- elements of Z are in {0,1,2}
    have hZelem : ∀ g ∈ Z, g = 0 ∨ g = 1 ∨ g = 2 := by
      intro g hg; have := hZ hg; simp at this; tauto
    interval_cases hc : Z.card
    · -- Z = ∅
      have hZ0 : Z = ∅ := Finset.card_eq_zero.mp hc
      obtain ⟨Y, hY, hfeas⟩ := hZfeas
      subst hZ0
      -- val ∅ =0 in hfeas; pick part with ≥2 elements? Partition of univ (6 elements) into 2 parts: one has ≥3, in particular ≥2 distinct a,b.
      -- Use pigeonhole with S=univ? Y g = none ↔ g∈∅ false, so Y g = some j for all g.
      -- Find j and a≠b with Y a = Y b = some j via exists_ne_map_eq_of_card_lt_of_maps_to with univ Fin6 → Fin2-valued map? Y maps to Option; restrict.
      have hmaps : ∀ g ∈ (Finset.univ : Finset (Fin 6)), Y g ∈ Finset.univ.image (fun j : Fin 2 => some j) := by
        intro g _
        have hne : Y g ≠ none := by
          intro hh; have hg0 := Iff.mp (hY g) hh; simp at hg0
        simp only [Finset.mem_image, Finset.mem_univ, true_and]
        cases h : Y g with
        | none => exact absurd h hne
        | some j => exact ⟨j, rfl⟩
      have hcardlt : (Finset.univ.image (fun j : Fin 2 => some j)).card < (Finset.univ : Finset (Fin 6)).card := by
        have h1 : (Finset.univ.image (fun j : Fin 2 => some j)).card ≤ 2 := by
          calc _ ≤ Finset.univ.card := Finset.card_image_le
          _ = 2 := by simp
        simp; omega
      obtain ⟨a, -, b, -, hab, hYab⟩ :=
        Finset.exists_ne_map_eq_of_card_lt_of_maps_to hcardlt hmaps
      obtain ⟨j, hj⟩ : ∃ j, Y a = some j := by
        have hne : Y a ≠ none := by intro hh; have ha0 := Iff.mp (hY a) hh; simp at ha0
        cases h : Y a with
        | none => exact absurd h hne
        | some j => exact ⟨j, rfl⟩
      have hYb : Y b = some j := by rw [← hYab, hj]
      set Pj := Finset.univ.filter (fun g => Y g = some j) with hPj
      have haP : a ∈ Pj := by simp [hPj, hj]
      have hbP : b ∈ Pj := by simp [hPj, hYb]
      have hfeasj := hfeas j
      -- val ∅ =0, so α*mu2 ≤0, but mu2 ≥ min(val{a}, val(Pj\{a})) >0
      have hval0 : val vTight (∅ : Finset (Fin 6)) = 0 := by simp [val]
      -- U = ∅ ∪ Pj = Pj
      simp only [Finset.empty_union, hval0] at hfeasj
      have hmu := mu2_ge_aux (v := vTight) (S := Pj) (B := {a}) (by
        intro x hx; simp at hx; rw [hx]; exact haP)
      have hval_a : 0 < vTight a := by
        fin_cases a <;> simp [vTight] <;> linarith [sqrt2_ge_one_aux, Real.sqrt_nonneg 2]
      have hval_comp : 0 < val vTight (Pj \ {a}) := by
        have hsub : ({b} : Finset (Fin 6)) ⊆ Pj \ {a} := by
          intro x hx; simp at hx; rw [hx]
          simp [hbP, hab.symm]
        have hle := val_mono_aux hsub
        have hbv : 0 < vTight b := by
          fin_cases b <;> simp [vTight] <;> linarith [sqrt2_ge_one_aux, Real.sqrt_nonneg 2]
        simp [val] at hle ⊢; linarith [hle, hbv]
      have hmu_pos : 0 < mu2 vTight Pj := by
        have hminpos : 0 < min (val vTight ({a} : Finset (Fin 6))) (val vTight (Pj \ {a})) := by
          apply lt_min
          · simp [val, hval_a]
          · exact hval_comp
        linarith [hmu, hminpos]
      have : 0 < α * mu2 vTight Pj := mul_pos hαpos hmu_pos
      linarith [hfeasj, this]
    · -- Z.card =1 : singleton {c}, c∈{0,1,2}; complement in {0,1,2} has card2, use its feasibility? Wait both feas claimed; derive contradiction from Z feas (val=1, need mu2≥T for big part)
      obtain ⟨c, hcZ⟩ : ∃ c, Z = {c} := Finset.card_eq_one.mp hc
      have hc012 : c = 0 ∨ c = 1 ∨ c = 2 := hZelem c (by rw [hcZ]; simp)
      obtain ⟨Y, hY, hfeas⟩ := hZfeas
      -- val Z =1
      have hvalZ : val vTight Z = 1 := by
        rw [hcZ]; simp [val]; rcases hc012 with rfl|rfl|rfl <;> simp [vTight]
      -- rest = univ \ Z has card 5; map rest → Fin2 options; pigeonhole: some fibre has ≥3 elements of rest
      -- Instead of abstract card argument, use: fibres F0,F1 partition rest. |F0|+|F1|=5 so one ≥3.
      set F0 := Finset.univ.filter (fun g => Y g = some (0 : Fin 2)) with hF0
      set F1 := Finset.univ.filter (fun g => Y g = some (1 : Fin 2)) with hF1
      have hrest : ∀ g, g ∉ Z → Y g = some (0:Fin 2) ∨ Y g = some (1:Fin 2) := by
        intro g hg
        have hne : Y g ≠ none := by
          intro hh; exact hg ((hY g).mp hh)
        cases h : Y g with
        | none => exact absurd h hne
        | some j =>
          have hj01 : j.val = 0 ∨ j.val = 1 := by have hlt := j.isLt; omega
          rcases hj01 with hv|hv
          · left; congr 1; ext; exact hv
          · right; congr 1; ext; exact hv
      have hcard_rest : (Finset.univ \ Z).card = 5 := by
        rw [Finset.card_sdiff_of_subset (Finset.subset_univ Z)]
        simp [hc]
      have hdisj : Disjoint F0 F1 := by
        rw [Finset.disjoint_left]
        intro x hx0 hx1
        simp [hF0] at hx0; simp [hF1] at hx1
        rw [hx0] at hx1; simp at hx1
      have hunion : (Finset.univ \ Z) = F0 ∪ F1 := by
        ext g
        simp only [Finset.mem_sdiff, Finset.mem_univ, true_and, Finset.mem_union, hF0, hF1, Finset.mem_filter]
        constructor
        · intro hg
          rcases hrest g hg with h|h
          · exact Or.inl h
          · exact Or.inr h
        · rintro (h|h)
          · intro hgZ; have hh2 := Iff.mpr (hY g) hgZ; rw [h] at hh2; simp at hh2
          · intro hgZ; have hh2 := Iff.mpr (hY g) hgZ; rw [h] at hh2; simp at hh2
      have hcard_union : F0.card + F1.card = 5 := by
        have := congrArg Finset.card hunion
        rw [Finset.card_union_of_disjoint hdisj, hcard_rest] at this
        -- this : 5 = F0.card+F1.card? orientation
        omega
      -- choose j with card ≥3
      obtain ⟨j, hjcard, hjF⟩ : ∃ j : Fin 2, 3 ≤ (if j = 0 then F0.card else F1.card) ∧
          (Finset.univ.filter (fun g => Y g = some j)) = (if j = 0 then F0 else F1) := by
        by_cases h0 : 3 ≤ F0.card
        · exact ⟨0, by rw [if_pos rfl]; exact h0, by rw [if_pos rfl]⟩
        · have h1c : 3 ≤ F1.card := by omega
          exact ⟨1, by rw [if_neg (show (1:Fin 2) ≠ 0 from by simp)]; exact h1c, by rw [if_neg (show (1:Fin 2) ≠ 0 from by simp)]⟩
      -- set Pj, U = Z ∪ Pj; Pj ⊆ univ\Z, card≥3, Pj ∩ Z = ∅, Z={c} with c∈{0,1,2}
      set Pj := Finset.univ.filter (fun g => Y g = some j) with hPj
      have hPjcard : 3 ≤ Pj.card := by
        rw [hjF]; by_cases hj0 : j = 0 <;> simp [hj0] at hjcard ⊢ <;> exact hjcard
      have hPj_disj : ∀ g ∈ Pj, g ∉ Z := by
        intro g hg hgZ
        have hgY : Y g = some j := by simp [hPj] at hg; exact hg
        have := (hY g).mpr hgZ
        rw [hgY] at this; simp at this
      have hfeasj := hfeas j
      rw [hvalZ] at hfeasj
      -- U = Z ∪ (univ.filter ...) ; in IsFeasible def it's univ.filter (fun g => Y g = some j)?? check: `Finset.univ.filter fun g => Y g = some j` yes.
      -- good split lemma applied with this Pj and singleton {c}
      -- Reduce to: ∃ B ⊆ U, T ≤ val B ∧ T ≤ val (U\B)
      obtain ⟨B, hBU, hB1, hB2⟩ := good_split_aux hc012 hcZ hPjcard hPj_disj
      have hmu := mu2_ge_aux (v := vTight) (S := Z ∪ Pj) (B := B) hBU
      have hminT : (1 + Real.sqrt 2)/2 ≤ mu2 vTight (Z ∪ Pj) := by
        have : (1 + Real.sqrt 2)/2 ≤ min (val vTight B) (val vTight ((Z ∪ Pj) \ B)) := le_min hB1 hB2
        linarith [this, hmu]
      have hle2 : α * ((1 + Real.sqrt 2)/2) ≤ α * mu2 vTight (Z ∪ Pj) :=
        mul_le_mul_of_nonneg_left hminT (le_of_lt hαpos)
      -- hfeasj : α * mu2 vTight (Z ∪ univ.filter ...) ≤ 1 ; univ.filter = Pj by def
      have hPjeq : Pj = Finset.univ.filter (fun g => Y g = some j) := rfl
      rw [← hPjeq] at hfeasj
      linarith [hαT, hle2, hfeasj]
    · -- Z.card =2 : complement C = {0,1,2}\Z has card1, val=1; apply symmetric argument to C feas.
      -- Symmetric: derive contradiction from hCfeas alone using same singleton argument with Z' = C.
      -- C = {0,1,2} \ Z, card = 3-2=1
      have hCcard : ({0,1,2} \ Z : Finset (Fin 6)).card = 1 := by
        have hsub : Z ⊆ ({0,1,2} : Finset (Fin 6)) := hZ
        have hcard3 : ({0,1,2} : Finset (Fin 6)).card = 3 := by decide
        rw [Finset.card_sdiff_of_subset hsub, hcard3, hc]
      obtain ⟨c, hcC⟩ : ∃ c, ({0,1,2} \ Z : Finset (Fin 6)) = {c} := Finset.card_eq_one.mp hCcard
      have hc012 : c = 0 ∨ c = 1 ∨ c = 2 := by
        have hcZ : c ∈ ({0,1,2} \ Z : Finset (Fin 6)) := by rw [hcC]; simp
        simp at hcZ; tauto
      obtain ⟨Y, hY, hfeas⟩ := hCfeas
      have hvalC : val vTight ({0,1,2} \ Z : Finset (Fin 6)) = 1 := by
        rw [hcC]; simp [val]; rcases hc012 with rfl|rfl|rfl <;> simp [vTight]
      -- repeat singleton argument with Z' := {0,1,2}\Z in place of Z
      set Z' := ({0,1,2} \ Z : Finset (Fin 6)) with hZ'
      have hZ'card : Z'.card = 1 := hCcard
      set F0 := Finset.univ.filter (fun g => Y g = some (0 : Fin 2)) with hF0
      set F1 := Finset.univ.filter (fun g => Y g = some (1 : Fin 2)) with hF1
      have hrest : ∀ g, g ∉ Z' → Y g = some (0:Fin 2) ∨ Y g = some (1:Fin 2) := by
        intro g hg
        have hne : Y g ≠ none := fun hh => hg ((hY g).mp hh)
        cases h : Y g with
        | none => exact absurd h hne
        | some j =>
          have hj01 : j.val = 0 ∨ j.val = 1 := by have hlt := j.isLt; omega
          rcases hj01 with hv|hv
          · left; congr 1; ext; exact hv
          · right; congr 1; ext; exact hv
      have hcard_rest : (Finset.univ \ Z').card = 5 := by
        rw [Finset.card_sdiff_of_subset (Finset.subset_univ Z')]; simp [hZ'card]
      have hdisj : Disjoint F0 F1 := by
        rw [Finset.disjoint_left]; intro x hx0 hx1
        simp [hF0] at hx0; simp [hF1] at hx1; rw [hx0] at hx1; simp at hx1
      have hunion : (Finset.univ \ Z') = F0 ∪ F1 := by
        ext g
        simp only [Finset.mem_sdiff, Finset.mem_univ, true_and, Finset.mem_union, hF0, hF1, Finset.mem_filter]
        constructor
        · intro hg; rcases hrest g hg with h|h
          · exact Or.inl h
          · exact Or.inr h
        · rintro (h|h)
          · intro hgZ; have hh2 := Iff.mpr (hY g) hgZ; rw [h] at hh2; simp at hh2
          · intro hgZ; have hh2 := Iff.mpr (hY g) hgZ; rw [h] at hh2; simp at hh2
      have hcard_union : F0.card + F1.card = 5 := by
        have hcc := congrArg Finset.card hunion
        rw [Finset.card_union_of_disjoint hdisj, hcard_rest] at hcc; omega
      obtain ⟨j, hjcard, hjF⟩ : ∃ j : Fin 2, 3 ≤ (if j = 0 then F0.card else F1.card) ∧
          (Finset.univ.filter (fun g => Y g = some j)) = (if j = 0 then F0 else F1) := by
        by_cases h0 : 3 ≤ F0.card
        · exact ⟨0, by rw [if_pos rfl]; exact h0, by rw [if_pos rfl]⟩
        · have h1c : 3 ≤ F1.card := by omega
          exact ⟨1, by rw [if_neg (show (1:Fin 2) ≠ 0 from by simp)]; exact h1c, by rw [if_neg (show (1:Fin 2) ≠ 0 from by simp)]⟩
      set Pj := Finset.univ.filter (fun g => Y g = some j) with hPj
      have hPjcard : 3 ≤ Pj.card := by rw [hjF]; by_cases hj0 : j = 0 <;> simp [hj0] at hjcard ⊢ <;> exact hjcard
      have hPj_disj : ∀ g ∈ Pj, g ∉ Z' := by
        intro g hg hgZ'
        have hgY : Y g = some j := by simp [hPj] at hg; exact hg
        have := (hY g).mpr hgZ'; rw [hgY] at this; simp at this
      have hfeasj := hfeas j
      rw [hvalC] at hfeasj
      obtain ⟨B, hBU, hB1, hB2⟩ := good_split_aux hc012 hcC hPjcard hPj_disj
      have hmu := mu2_ge_aux (v := vTight) (S := Z' ∪ Pj) (B := B) hBU
      have hminT : (1 + Real.sqrt 2)/2 ≤ mu2 vTight (Z' ∪ Pj) := by
        have : (1 + Real.sqrt 2)/2 ≤ min (val vTight B) (val vTight ((Z' ∪ Pj) \ B)) := le_min hB1 hB2
        linarith [this, hmu]
      have hle2 : α * ((1 + Real.sqrt 2)/2) ≤ α * mu2 vTight (Z' ∪ Pj) :=
        mul_le_mul_of_nonneg_left hminT (le_of_lt hαpos)
      have hPjeq : Pj = Finset.univ.filter (fun g => Y g = some j) := rfl
      rw [← hPjeq] at hfeasj
      -- Z' is definitionally the complement appearing in hfeasj
      linarith [hαT, hle2, hfeasj]
    · -- Z.card =3? interval_cases with hc and hZcard_le gave cases 0,1,2,3? check: 3 ≤3 possible
      -- Z = {0,1,2}; complement empty; contradiction from complement feas (val 0) as in card0 case symmetric.
      have hZ3 : Z = ({0,1,2} : Finset (Fin 6)) := by
        apply Finset.eq_of_subset_of_card_le hZ
        simp [hc]
      obtain ⟨Y, hY, hfeas⟩ := hCfeas
      have hC0 : ({0,1,2} \ Z : Finset (Fin 6)) = ∅ := by rw [hZ3]; simp
      rw [hC0] at hfeas
      -- identical to card0 argument with Z' = ∅ and feasibility hfeas for ∅
      have hmaps : ∀ g ∈ (Finset.univ : Finset (Fin 6)), Y g ∈ Finset.univ.image (fun j : Fin 2 => some j) := by
        intro g _
        have hne : Y g ≠ none := by intro hh; have hg0 := Iff.mp (hY g) hh; rw [hZ3] at hg0; simp at hg0
        simp only [Finset.mem_image, Finset.mem_univ, true_and]
        cases h : Y g with
        | none => exact absurd h hne
        | some j => exact ⟨j, rfl⟩
      have hcardlt : (Finset.univ.image (fun j : Fin 2 => some j)).card < (Finset.univ : Finset (Fin 6)).card := by
        have h1 : (Finset.univ.image (fun j : Fin 2 => some j)).card ≤ 2 := by
          calc _ ≤ Finset.univ.card := Finset.card_image_le
          _ = 2 := by simp
        simp; omega
      obtain ⟨a, -, b, -, hab, hYab⟩ :=
        Finset.exists_ne_map_eq_of_card_lt_of_maps_to hcardlt hmaps
      obtain ⟨j, hj⟩ : ∃ j, Y a = some j := by
        have hne : Y a ≠ none := by intro hh; have ha0 := Iff.mp (hY a) hh; rw [hZ3] at ha0; simp at ha0
        cases h : Y a with
        | none => exact absurd h hne
        | some j => exact ⟨j, rfl⟩
      have hYb : Y b = some j := by rw [← hYab, hj]
      set Pj := Finset.univ.filter (fun g => Y g = some j) with hPj
      have haP : a ∈ Pj := by simp [hPj, hj]
      have hbP : b ∈ Pj := by simp [hPj, hYb]
      have hfeasj := hfeas j
      have hval0 : val vTight (∅ : Finset (Fin 6)) = 0 := by simp [val]
      simp only [Finset.empty_union, hval0] at hfeasj
      have hmu := mu2_ge_aux (v := vTight) (S := Pj) (B := {a}) (by intro x hx; simp at hx; rw [hx]; exact haP)
      have hval_a : 0 < vTight a := by fin_cases a <;> simp [vTight] <;> linarith [sqrt2_ge_one_aux, Real.sqrt_nonneg 2]
      have hval_comp : 0 < val vTight (Pj \ {a}) := by
        have hsub : ({b} : Finset (Fin 6)) ⊆ Pj \ {a} := by intro x hx; simp at hx; rw [hx]; simp [hbP, hab.symm]
        have hle := val_mono_aux hsub
        have hbv : 0 < vTight b := by fin_cases b <;> simp [vTight] <;> linarith [sqrt2_ge_one_aux, Real.sqrt_nonneg 2]
        simp [val] at hle ⊢; linarith [hle, hbv]
      have hmu_pos : 0 < mu2 vTight Pj := by
        have hminpos : 0 < min (val vTight ({a} : Finset (Fin 6))) (val vTight (Pj \ {a})) := lt_min (by simp [val, hval_a]) hval_comp
        linarith [hmu, hminpos]
      have : 0 < α * mu2 vTight Pj := mul_pos hαpos hmu_pos
      linarith [hfeasj, this]

#print axioms solution
