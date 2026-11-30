-- Prove2me | solution 1 for MegiddoLP.LL.mm_spec
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-28T13:14:22.52579+00:00
-- url     : https://prove2.me/submissions/9d0170d4-0460-465c-8e2d-b973fff1bb72

import Theorems.hex_17.hex_3f.Thm_MegiddoLP_LL_mds_spec


namespace MegiddoLP.LL.MM
open MegiddoLP.LL

theorem dotN_congr {D : ℕ} (r : ℕ → ℝ) {u u' : ℕ → ℝ} (h : ∀ l < D, u l = u' l) :
    dotN D r u = dotN D r u' := by
  unfold dotN
  exact Finset.sum_congr rfl fun l hl => by rw [h l (Finset.mem_range.1 hl)]

theorem dotN_comb (D : ℕ) (r y z : ℕ → ℝ) (a b : ℝ) :
    dotN D r (fun l => a * y l + b * z l) = a * dotN D r y + b * dotN D r z := by
  unfold dotN
  rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun l _ => by ring

theorem dotN_sub_div (D : ℕ) (r y z : ℕ → ℝ) (k : ℝ) :
    dotN D r (fun l => (y l - z l) / k) = (dotN D r y - dotN D r z) / k := by
  unfold dotN
  rw [← Finset.sum_sub_distrib, Finset.sum_div]
  exact Finset.sum_congr rfl fun l _ => by ring

theorem dotN_zero_right (D : ℕ) (r : ℕ → ℝ) : dotN D r (fun _ => 0) = 0 := by
  simp [dotN]

theorem gval_comb (D : ℕ) (r y z : ℕ → ℝ) (t : ℝ) :
    gval D r (fun l => (1 - t) * y l + t * z l) = (1 - t) * gval D r y + t * gval D r z := by
  unfold gval; rw [dotN_comb]; ring

theorem gval_congr {D : ℕ} (r : ℕ → ℝ) {u u' : ℕ → ℝ} (h : ∀ l < D, u l = u' l) :
    gval D r u = gval D r u' := by
  unfold gval; rw [dotN_congr r h]

theorem gval_row_congr {D : ℕ} {r r' : ℕ → ℝ} (h : ∀ l ≤ D, r l = r' l) (y : ℕ → ℝ) :
    gval D r y = gval D r' y := by
  unfold gval dotN
  rw [h D le_rfl]
  congr 1
  exact Finset.sum_congr rfl fun l hl => by rw [h l (Finset.mem_range.1 hl).le]

theorem gval_trunc (D : ℕ) (r : ℕ → ℝ) (y : ℕ → ℝ) : gval D (trunc (D + 1) r) y = gval D r y :=
  gval_row_congr (fun l hl => by simp [trunc, Nat.lt_succ_of_le hl]) y

theorem mmspec_congr_x {D : ℕ} {G : List Row} {fin val : ℝ} {x x' : ℕ → ℝ}
    (h : MMSpec D G fin val x) (hx : ∀ l < D, x l = x' l) : MMSpec D G fin val x' := by
  rcases h with h | ⟨h1, h2, h3⟩
  · exact Or.inl h
  · exact Or.inr ⟨h1, fun r hr => by rw [← gval_congr r hx]; exact h2 r hr, h3⟩

theorem mmspec_rows_congr {D : ℕ} {G G' : List Row} {fin val : ℝ} {x : ℕ → ℝ}
    (h1 : ∀ r' ∈ G', ∃ r ∈ G, ∀ y, gval D r' y = gval D r y)
    (h2 : ∀ r ∈ G, ∃ r' ∈ G', ∀ y, gval D r' y = gval D r y)
    (h : MMSpec D G' fin val x) : MMSpec D G fin val x := by
  rcases h with ⟨hf, hu⟩ | ⟨hf, hx, hv⟩
  · refine Or.inl ⟨hf, fun M => ?_⟩
    obtain ⟨y, hy⟩ := hu M
    refine ⟨y, fun r hr => ?_⟩
    obtain ⟨r', hr', he⟩ := h2 r hr
    rw [← he]; exact hy r' hr'
  · refine Or.inr ⟨hf, fun r hr => ?_, fun y => ?_⟩
    · obtain ⟨r', hr', he⟩ := h2 r hr
      rw [← he]; exact hx r' hr'
    · obtain ⟨r', hr', hle⟩ := hv y
      obtain ⟨r, hr, he⟩ := h1 r' hr'
      exact ⟨r, hr, by rw [← he]; exact hle⟩

theorem mmspec_nil (D : ℕ) (val : ℝ) (x : ℕ → ℝ) : MMSpec D [] 0 val x :=
  Or.inl ⟨le_rfl, fun _ => ⟨fun _ => 0, by simp⟩⟩

theorem mmspec_single_const {N : ℕ} {r : Row} (h : ∑ l ∈ Finset.range N, r l * r l ≤ 0)
    {x : ℕ → ℝ} : MMSpec N [r] 1 (r N) x := by
  have hz : ∀ l ∈ Finset.range N, r l = 0 := by
    have h0 : ∑ l ∈ Finset.range N, r l * r l = 0 :=
      le_antisymm h (Finset.sum_nonneg fun l _ => mul_self_nonneg _)
    intro l hl
    have := (Finset.sum_eq_zero_iff_of_nonneg (fun l _ => mul_self_nonneg (r l))).1 h0 l hl
    exact mul_self_eq_zero.1 this
  have hd : ∀ y, dotN N r y = 0 := fun y =>
    Finset.sum_eq_zero fun l hl => by rw [hz l hl, zero_mul]
  refine Or.inr ⟨one_pos, fun r' hr' => ?_, fun y => ⟨r, by simp, ?_⟩⟩
  · rw [List.mem_singleton.1 hr']; simp [gval, hd]
  · simp [gval, hd]

theorem mmspec_single_unb {N : ℕ} {r : Row} (h : ¬ ∑ l ∈ Finset.range N, r l * r l ≤ 0)
    {fin val : ℝ} (hf : fin ≤ 0) {x : ℕ → ℝ} : MMSpec N [r] fin val x := by
  push Not at h
  refine Or.inl ⟨hf, fun M => ?_⟩
  set S := ∑ l ∈ Finset.range N, r l * r l
  refine ⟨fun l => (r N - M + 1) / S * r l, fun r' hr' => ?_⟩
  rw [List.mem_singleton.1 hr']
  have : dotN N r (fun l => (r N - M + 1) / S * r l) = r N - M + 1 := by
    unfold dotN
    have : ∑ j ∈ Finset.range N, r j * ((r N - M + 1) / S * r j) =
        (r N - M + 1) / S * S := by
      rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun l _ => by ring
    rw [this]; field_simp
  unfold gval; rw [this]; linarith

theorem exists_bound_lt {α : Type*} (l : List α) (g : α → ℝ) (θ : ℝ) (h : ∀ a ∈ l, g a < θ) :
    ∃ m < θ, ∀ a ∈ l, g a ≤ m := by
  induction l with
  | nil => exact ⟨θ - 1, by linarith, by simp⟩
  | cons a l ih =>
    obtain ⟨m, hm, hm'⟩ := ih (fun b hb => h b (List.mem_cons_of_mem a hb))
    refine ⟨max (g a) m, max_lt (h a (by simp)) hm, ?_⟩
    intro b hb
    rcases List.mem_cons.1 hb with rfl | hb
    · exact le_max_left _ _
    · exact le_trans (hm' b hb) (le_max_right _ _)

noncomputable def gmax (D : ℕ) (r0 : Row) (G : List Row) (y : ℕ → ℝ) : ℝ :=
  G.foldr (fun r a => max (gval D r y) a) (gval D r0 y)

theorem le_gmax (D : ℕ) (r0 : Row) (G : List Row) (y : ℕ → ℝ) :
    gval D r0 y ≤ gmax D r0 G y ∧ ∀ r ∈ G, gval D r y ≤ gmax D r0 G y := by
  induction G with
  | nil => simp [gmax]
  | cons r G ih =>
    simp only [gmax, List.foldr_cons] at ih ⊢
    refine ⟨ih.1.trans (le_max_right _ _), fun r' hr' => ?_⟩
    rcases List.mem_cons.1 hr' with rfl | hr'
    · exact le_max_left _ _
    · exact (ih.2 r' hr').trans (le_max_right _ _)

theorem gmax_le {D : ℕ} {r0 : Row} {G : List Row} {y : ℕ → ℝ} {M : ℝ} (h0 : gval D r0 y ≤ M)
    (h : ∀ r ∈ G, gval D r y ≤ M) : gmax D r0 G y ≤ M := by
  induction G with
  | nil => simpa [gmax] using h0
  | cons r G ih =>
    simp only [gmax, List.foldr_cons] at ih ⊢
    exact max_le (h r (by simp)) (ih fun r' hr' => h r' (List.mem_cons_of_mem _ hr'))

theorem gmax_cont (D : ℕ) (r0 : Row) (G : List Row) (y0 z : ℕ → ℝ) :
    Continuous fun t : ℝ => gmax D r0 G (fun l => (1 - t) * y0 l + t * z l) := by
  induction G with
  | nil =>
    simp only [gmax, List.foldr_nil, gval_comb]
    fun_prop
  | cons r G ih =>
    simp only [gmax, List.foldr_cons] at ih ⊢
    refine Continuous.max ?_ ih
    simp only [gval_comb]
    fun_prop

theorem below_transfer {D : ℕ} {G G' : List Row} {θ : ℝ}
    (h1 : ∀ r' ∈ G', ∃ r ∈ G, ∀ y, gval D r' y = gval D r y)
    (h2 : ∀ y, (∀ r ∈ G, gval D r y < θ) → ∀ r ∈ G, ∃ r' ∈ G', gval D r y ≤ gval D r' y)
    (y0 : ℕ → ℝ) (hy0 : ∀ r ∈ G, gval D r y0 < θ)
    (z : ℕ → ℝ) (hz : ∀ r' ∈ G', gval D r' z < θ) : ∀ r ∈ G, gval D r z < θ := by
  rcases G with _ | ⟨r0, G0⟩
  · simp
  by_contra hcon
  push Not at hcon
  obtain ⟨r1, hr1, hr1z⟩ := hcon
  obtain ⟨m1, hm1, hm1'⟩ := exists_bound_lt (r0 :: G0) (fun r => gval D r y0) θ hy0
  obtain ⟨m2, hm2, hm2'⟩ := exists_bound_lt G' (fun r => gval D r z) θ hz
  have hm : max m1 m2 < θ := max_lt hm1 hm2
  set m := max m1 m2 with hmdef
  set h : ℝ → ℝ := fun t => gmax D r0 (r0 :: G0) (fun l => (1 - t) * y0 l + t * z l) with hh
  have hcont : ContinuousOn h (Set.Icc 0 1) := (gmax_cont D r0 (r0 :: G0) y0 z).continuousOn
  have hw0 : (fun l => (1 - (0:ℝ)) * y0 l + 0 * z l) = y0 := by funext l; ring
  have hw1 : (fun l => (1 - (1:ℝ)) * y0 l + 1 * z l) = z := by funext l; ring
  have h0 : h 0 ≤ m := by
    simp only [hh, hw0]
    exact gmax_le ((hm1' r0 (by simp)).trans (le_max_left _ _))
      (fun r hr => (hm1' r hr).trans (le_max_left _ _))
  have h1' : θ ≤ h 1 := by
    simp only [hh, hw1]
    exact hr1z.trans ((le_gmax D r0 _ z).2 r1 hr1)
  obtain ⟨t, ⟨ht0, ht1⟩, hteq⟩ := intermediate_value_Icc zero_le_one hcont
    (show (m + θ) / 2 ∈ Set.Icc (h 0) (h 1) from ⟨by linarith, by linarith⟩)
  simp only [hh] at hteq
  set w : ℕ → ℝ := fun l => (1 - t) * y0 l + t * z l with hw
  have hb : ∀ r ∈ r0 :: G0, gval D r w < θ := fun r hr =>
    lt_of_le_of_lt (((le_gmax D r0 _ w).2 r hr).trans hteq.le) (by linarith)
  have hdom : ∀ r ∈ r0 :: G0, gval D r w ≤ m := by
    intro r hr
    obtain ⟨r', hr', hle⟩ := h2 w hb r hr
    obtain ⟨r'', hr'', he⟩ := h1 r' hr'
    have e1 : gval D r' y0 ≤ m := by rw [he]; exact (hm1' r'' hr'').trans (le_max_left _ _)
    have e2 : gval D r' z ≤ m := (hm2' r' hr').trans (le_max_right _ _)
    have : gval D r' w = (1 - t) * gval D r' y0 + t * gval D r' z := gval_comb D r' y0 z t
    have ht1' : 0 ≤ 1 - t := by linarith
    nlinarith
  have : gmax D r0 (r0 :: G0) w ≤ m := gmax_le (hdom r0 (by simp)) hdom
  linarith

theorem mmspec_transfer {D : ℕ} {G G' : List Row} {θ : ℝ}
    (h1 : ∀ r' ∈ G', ∃ r ∈ G, ∀ y, gval D r' y = gval D r y)
    (h2 : ∀ y, (∀ r ∈ G, gval D r y < θ) → ∀ r ∈ G, ∃ r' ∈ G', gval D r y ≤ gval D r' y)
    (h3 : ∃ y0, ∀ r ∈ G, gval D r y0 < θ) {fin val : ℝ} {x : ℕ → ℝ}
    (h : MMSpec D G' fin val x) : MMSpec D G fin val x := by
  obtain ⟨y0, hy0⟩ := h3
  rcases h with ⟨hf, hu⟩ | ⟨hf, hx, hv⟩
  · refine Or.inl ⟨hf, fun M => ?_⟩
    obtain ⟨y, hy⟩ := hu (min M θ)
    have hyG := below_transfer h1 h2 y0 hy0 y
      (fun r' hr' => lt_of_lt_of_le (hy r' hr') (min_le_right _ _))
    refine ⟨y, fun r hr => ?_⟩
    obtain ⟨r', hr', hle⟩ := h2 y hyG r hr
    exact lt_of_le_of_lt hle (lt_of_lt_of_le (hy r' hr') (min_le_left _ _))
  · refine Or.inr ⟨hf, ?_, ?_⟩
    · obtain ⟨r', hr', hv'⟩ := hv y0
      obtain ⟨r, hr, hrr⟩ := h1 r' hr'
      have hvθ : val < θ := lt_of_le_of_lt (hv'.trans (hrr y0).le) (hy0 r hr)
      have hxG := below_transfer h1 h2 y0 hy0 x (fun r' hr' => lt_of_le_of_lt (hx r' hr') hvθ)
      intro r hr
      obtain ⟨r', hr', hle⟩ := h2 x hxG r hr
      exact hle.trans (hx r' hr')
    · intro y
      obtain ⟨r', hr', hv'⟩ := hv y
      obtain ⟨r, hr, hrr⟩ := h1 r' hr'
      exact ⟨r, hr, hv'.trans (hrr y).le⟩

def idx (j l : ℕ) : ℕ := if l < j then l else l + 1

noncomputable def emb (D j : ℕ) (c : ℕ → ℝ) (β : ℝ) (z : ℕ → ℝ) : ℕ → ℝ :=
  fun l => if l < j then z l else if l = j then
    (β - ∑ i ∈ Finset.range D, c (idx j i) * z i) / c j else z (l - 1)

def proj (j : ℕ) (y : ℕ → ℝ) : ℕ → ℝ := fun l => y (idx j l)

noncomputable def rrow (D j : ℕ) (c : ℕ → ℝ) (β : ℝ) (r : Row) (b0 : ℝ) : Row :=
  fun l => if l < D then r (idx j l) - r j * c (idx j l) / c j
    else if l = D then b0 - r j * β / c j else 0

theorem sum_split (D j : ℕ) (hj : j ≤ D) (f : ℕ → ℝ) :
    ∑ l ∈ Finset.range (D + 1), f l = f j + ∑ l ∈ Finset.range D, f (idx j l) := by
  induction D with
  | zero =>
    have : j = 0 := by omega
    subst this; simp
  | succ D ih =>
    rcases Nat.lt_or_ge j (D + 1) with h | h
    · rw [Finset.sum_range_succ, ih (by omega), Finset.sum_range_succ (fun l => f (idx j l))]
      have : idx j D = D + 1 := by simp [idx]; omega
      rw [this]; ring
    · have hj' : j = D + 1 := by omega
      subst hj'
      rw [Finset.sum_range_succ]
      have : ∑ l ∈ Finset.range (D + 1), f (idx (D + 1) l) = ∑ l ∈ Finset.range (D + 1), f l :=
        Finset.sum_congr rfl fun l hl => by
          simp [idx, Finset.mem_range.1 hl]
      rw [this]; ring

theorem emb_idx (D j : ℕ) (c : ℕ → ℝ) (β : ℝ) (z : ℕ → ℝ) (l : ℕ) :
    emb D j c β z (idx j l) = z l := by
  unfold emb idx
  by_cases h : l < j
  · simp [h]
  · have h1 : ¬ l + 1 < j := by omega
    have h2 : l + 1 ≠ j := by omega
    simp [h, h1, h2]

theorem dotN_emb {D j : ℕ} (hj : j ≤ D) (c : ℕ → ℝ) (β : ℝ) (r z : ℕ → ℝ) :
    dotN (D + 1) r (emb D j c β z) =
      r j * ((β - ∑ i ∈ Finset.range D, c (idx j i) * z i) / c j) +
        ∑ l ∈ Finset.range D, r (idx j l) * z l := by
  unfold dotN
  rw [sum_split D j hj]
  simp only [emb_idx]
  congr 1
  simp [emb]

theorem dotN_c_emb {D j : ℕ} (hj : j ≤ D) {c : ℕ → ℝ} (hc : c j ≠ 0) (β : ℝ) (z : ℕ → ℝ) :
    dotN (D + 1) c (emb D j c β z) = β := by
  rw [dotN_emb hj]; field_simp; ring

theorem gval_rrow {D j : ℕ} (hj : j ≤ D) {c : ℕ → ℝ} (hc : c j ≠ 0) (β : ℝ) (r : Row) (b0 : ℝ)
    (z : ℕ → ℝ) : gval D (rrow D j c β r b0) z = b0 - dotN (D + 1) r (emb D j c β z) := by
  rw [dotN_emb hj]
  unfold gval dotN
  have h1 : ∑ l ∈ Finset.range D, rrow D j c β r b0 l * z l =
      ∑ l ∈ Finset.range D, r (idx j l) * z l -
        r j / c j * ∑ i ∈ Finset.range D, c (idx j i) * z i := by
    rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun l hl => by
      simp only [rrow, Finset.mem_range.1 hl, if_true]; ring
  rw [h1]
  simp only [rrow, lt_irrefl, if_false, if_true]
  field_simp
  ring

theorem emb_proj {D j : ℕ} (hj : j ≤ D) {c : ℕ → ℝ} (hc : c j ≠ 0) {β : ℝ} {y : ℕ → ℝ}
    (hy : dotN (D + 1) c y = β) : ∀ l < D + 1, emb D j c β (proj j y) l = y l := by
  intro l hl
  unfold emb proj
  by_cases h1 : l < j
  · simp [h1, idx]
  by_cases h2 : l = j
  · subst h2
    simp only [h1, if_false, if_true]
    unfold dotN at hy
    rw [sum_split D l hj] at hy
    rw [← hy]; field_simp; ring
  · simp only [h1, h2, if_false]
    unfold idx; rw [if_neg (by omega)]; congr 1; omega

theorem dotN_emb_proj {D j : ℕ} (hj : j ≤ D) {c : ℕ → ℝ} (hc : c j ≠ 0) {β : ℝ} {y : ℕ → ℝ}
    (hy : dotN (D + 1) c y = β) (r : ℕ → ℝ) :
    dotN (D + 1) r (emb D j c β (proj j y)) = dotN (D + 1) r y :=
  dotN_congr r (emb_proj hj hc hy)

theorem restrict_spec {D j : ℕ} (hj : j ≤ D) {c : ℕ → ℝ} (hc : c j ≠ 0) {β : ℝ}
    (G : List Row) (b0 : Row → ℝ) {fin val : ℝ} {x : ℕ → ℝ}
    (h : MMSpec D (G.map fun r => rrow D j c β r (b0 r)) fin val x) :
    (fin ≤ 0 ∧ ∀ M : ℝ, ∃ y : ℕ → ℝ, dotN (D + 1) c y = β ∧
        ∀ r ∈ G, b0 r - dotN (D + 1) r y < M) ∨
    (0 < fin ∧ dotN (D + 1) c (emb D j c β x) = β ∧
      (∀ r ∈ G, b0 r - dotN (D + 1) r (emb D j c β x) ≤ val) ∧
      ∀ y : ℕ → ℝ, dotN (D + 1) c y = β → ∃ r ∈ G, val ≤ b0 r - dotN (D + 1) r y) := by
  rcases h with ⟨hf, hu⟩ | ⟨hf, hx, hv⟩
  · refine Or.inl ⟨hf, fun M => ?_⟩
    obtain ⟨z, hz⟩ := hu M
    refine ⟨emb D j c β z, dotN_c_emb hj hc β z, fun r hr => ?_⟩
    have := hz _ (List.mem_map_of_mem (f := fun r => rrow D j c β r (b0 r)) hr)
    rwa [gval_rrow hj hc] at this
  · refine Or.inr ⟨hf, dotN_c_emb hj hc β x, fun r hr => ?_, fun y hy => ?_⟩
    · have := hx _ (List.mem_map_of_mem (f := fun r => rrow D j c β r (b0 r)) hr)
      rwa [gval_rrow hj hc] at this
    · obtain ⟨r', hr', hle⟩ := hv (proj j y)
      obtain ⟨r, hr, rfl⟩ := List.mem_map.1 hr'
      refine ⟨r, hr, ?_⟩
      rwa [gval_rrow hj hc, dotN_emb_proj hj hc hy] at hle

def Plus (N : ℕ) (G : List Row) (c xh : ℕ → ℝ) (v s : ℝ) : Prop :=
  ∃ w : ℕ → ℝ, dotN N c w = s ∧ ∀ r ∈ G, gval N r xh = v → 0 < dotN N r w

section oracle
variable {N : ℕ} {G : List Row} {c xh : ℕ → ℝ} {β v : ℝ}

theorem same_side (hmin : ∀ y, dotN N c y = β → ∃ r ∈ G, v ≤ gval N r y)
    {y1 y2 : ℕ → ℝ} (h1 : ∀ r ∈ G, gval N r y1 < v) (h2 : ∀ r ∈ G, gval N r y2 < v) :
    0 < (dotN N c y1 - β) * (dotN N c y2 - β) := by
  have hne : ∀ y, (∀ r ∈ G, gval N r y < v) → dotN N c y - β ≠ 0 := by
    intro y hy h0
    obtain ⟨r, hr, hle⟩ := hmin y (by linarith)
    exact absurd (hy r hr) (not_lt.2 hle)
  have ha1 := hne y1 h1
  have ha2 := hne y2 h2
  set a1 := dotN N c y1 - β
  set a2 := dotN N c y2 - β
  by_contra hneg
  push Not at hneg
  have hlt : a1 * a2 < 0 := lt_of_le_of_ne hneg (mul_ne_zero ha1 ha2)
  have hd : a1 - a2 ≠ 0 := by
    intro h; have : a1 = a2 := by linarith
    rw [this] at hlt; nlinarith [mul_self_nonneg a2]
  set t := a1 / (a1 - a2)
  have ht0 : 0 < t ∧ t < 1 := by
    rcases lt_or_gt_of_ne ha1 with h | h
    · have : 0 < a2 := by nlinarith
      have hd' : a1 - a2 < 0 := by linarith
      constructor
      · exact div_pos_of_neg_of_neg h hd'
      · rw [div_lt_one_of_neg hd']; linarith
    · have : a2 < 0 := by nlinarith
      have hd' : 0 < a1 - a2 := by linarith
      constructor
      · exact div_pos h hd'
      · rw [div_lt_one hd']; linarith
  set z : ℕ → ℝ := fun l => (1 - t) * y1 l + t * y2 l
  have hz : dotN N c z = β := by
    simp only [z]; rw [dotN_comb]
    have : t * (a1 - a2) = a1 := div_mul_cancel₀ a1 hd
    have e1 : dotN N c y1 = a1 + β := by simp [a1]
    have e2 : dotN N c y2 = a2 + β := by simp [a2]
    rw [e1, e2]; nlinarith
  obtain ⟨r, hr, hle⟩ := hmin z hz
  have := gval_comb N r y1 y2 t
  have h1r := h1 r hr
  have h2r := h2 r hr
  have : gval N r z < v := by
    simp only [z]; rw [gval_comb]; nlinarith
  linarith

theorem exists_small {α : Type*} (l : List α) (P : α → ℝ → Prop)
    (h : ∀ a ∈ l, ∃ t0 > 0, ∀ t, 0 < t → t ≤ t0 → P a t) : ∃ t > 0, ∀ a ∈ l, P a t := by
  have : ∃ t0 > 0, ∀ a ∈ l, ∀ t, 0 < t → t ≤ t0 → P a t := by
    induction l with
    | nil => exact ⟨1, one_pos, by simp⟩
    | cons a l ih =>
      obtain ⟨t1, ht1, h1⟩ := ih (fun b hb => h b (List.mem_cons_of_mem a hb))
      obtain ⟨t2, ht2, h2⟩ := h a (by simp)
      refine ⟨min t1 t2, lt_min ht1 ht2, fun b hb t ht htle => ?_⟩
      rcases List.mem_cons.1 hb with rfl | hb
      · exact h2 t ht (htle.trans (min_le_right _ _))
      · exact h1 b hb t ht (htle.trans (min_le_left _ _))
  obtain ⟨t0, ht0, h0⟩ := this
  exact ⟨t0, ht0, fun a ha => h0 a ha t0 ht0 le_rfl⟩

theorem plus_descent (hx : ∀ r ∈ G, gval N r xh ≤ v) (hxh : dotN N c xh = β) {s : ℝ}
    (hs : s = 1 ∨ s = -1) (hp : Plus N G c xh v s) :
    ∃ y, (∀ r ∈ G, gval N r y < v) ∧ 0 < s * (dotN N c y - β) := by
  obtain ⟨w, hcw, hw⟩ := hp
  have key : ∀ t : ℝ, ∀ r : Row, gval N r (fun l => 1 * xh l + t * w l) =
      gval N r xh - t * dotN N r w := by
    intro t r; unfold gval; rw [dotN_comb]; ring
  obtain ⟨t, ht, hall⟩ := exists_small G (fun r t => gval N r (fun l => 1 * xh l + t * w l) < v)
    (by
      intro r hr
      by_cases ha : gval N r xh = v
      · refine ⟨1, one_pos, fun t ht _ => ?_⟩
        rw [key]; have := hw r hr ha; nlinarith
      · have hlt : gval N r xh < v := lt_of_le_of_ne (hx r hr) ha
        set d := dotN N r w
        refine ⟨(v - gval N r xh) / (|d| + 1), div_pos (by linarith) (by positivity),
          fun t ht htle => ?_⟩
        rw [key]
        have hpos : 0 < |d| + 1 := by positivity
        have h1 : t * (|d| + 1) ≤ v - gval N r xh := by
          rwa [le_div_iff₀ hpos] at htle
        have h2 : -(t * d) ≤ t * |d| := by
          have := neg_abs_le d; nlinarith
        nlinarith)
  refine ⟨fun l => 1 * xh l + t * w l, hall, ?_⟩
  rw [dotN_comb, hxh, hcw]
  rcases hs with rfl | rfl <;> nlinarith

theorem plus_truthful (hx : ∀ r ∈ G, gval N r xh ≤ v) (hxh : dotN N c xh = β)
    (hmin : ∀ y, dotN N c y = β → ∃ r ∈ G, v ≤ gval N r y) {s : ℝ}
    (hs : s = 1 ∨ s = -1) (hp : Plus N G c xh v s) :
    (∃ y, ∀ r ∈ G, gval N r y < v) ∧
      ∀ y, (∀ r ∈ G, gval N r y < v) → SignIs (dotN N c y - β) s := by
  obtain ⟨y0, hy0, hs0⟩ := plus_descent hx hxh hs hp
  refine ⟨⟨y0, hy0⟩, fun y hy => ?_⟩
  have := same_side hmin hy hy0
  unfold SignIs
  rcases hs with rfl | rfl
  · left; refine ⟨rfl, ?_⟩
    by_contra h; push Not at h; nlinarith
  · right; refine ⟨rfl, ?_⟩
    by_contra h; push Not at h; nlinarith

theorem no_plus_min (hxh : dotN N c xh = β)
    (hmin : ∀ y, dotN N c y = β → ∃ r ∈ G, v ≤ gval N r y)
    (hx : ∀ r ∈ G, gval N r xh ≤ v)
    (hp : ¬ Plus N G c xh v 1) (hm : ¬ Plus N G c xh v (-1)) :
    ∀ y, ∃ r ∈ G, v ≤ gval N r y := by
  intro y
  by_contra hcon
  push Not at hcon
  set a := dotN N c y - β
  have ha : a ≠ 0 := by
    intro h0
    obtain ⟨r, hr, hle⟩ := hmin y (by simp [a] at h0; linarith)
    exact absurd (hcon r hr) (not_lt.2 hle)
  have hact : ∀ r ∈ G, gval N r xh = v → dotN N r xh < dotN N r y := by
    intro r hr he
    have := hcon r hr
    unfold gval at this he; linarith
  rcases lt_or_gt_of_ne ha with h | h
  · apply hm
    refine ⟨fun l => (y l - xh l) / (-a), ?_, fun r hr he => ?_⟩
    · rw [dotN_sub_div, hxh]; field_simp; simp [a]
    · rw [dotN_sub_div]; exact div_pos (by linarith [hact r hr he]) (by linarith)
  · apply hp
    refine ⟨fun l => (y l - xh l) / a, ?_, fun r hr he => ?_⟩
    · rw [dotN_sub_div, hxh]; field_simp; rfl
    · rw [dotN_sub_div]; exact div_pos (by linarith [hact r hr he]) h

end oracle

theorem dir_decide {D j : ℕ} (hj : j ≤ D) {c : ℕ → ℝ} (hc : c j ≠ 0) (G : List Row)
    (xh : ℕ → ℝ) (v s : ℝ) {fin val : ℝ} {x : ℕ → ℝ}
    (h : MMSpec D ((G.filter fun r => decide (gval (D + 1) r xh = v)).map
      fun r => rrow D j c s r 0) fin val x) :
    (fin ≤ 0 ∨ val < 0) ↔ Plus (D + 1) G c xh v s := by
  have h' := restrict_spec hj hc (G.filter fun r => decide (gval (D + 1) r xh = v))
    (fun _ => 0) h
  simp only [List.mem_filter, decide_eq_true_eq, and_imp] at h'
  rcases h' with ⟨hf, hu⟩ | ⟨hf, hx, hv, hmin⟩
  · refine ⟨fun _ => ?_, fun _ => Or.inl hf⟩
    obtain ⟨y, hy, hlt⟩ := hu 0
    exact ⟨y, hy, fun r hr he => by have := hlt r hr he; linarith⟩
  · constructor
    · rintro (h1 | h1)
      · exact absurd h1 (not_le.2 hf)
      · exact ⟨emb D j c s x, hx, fun r hr he => by have := hv r hr he; linarith⟩
    · rintro ⟨w, hw, hpos⟩
      right
      obtain ⟨r, ⟨hr, he⟩, hle⟩ := hmin w hw
      have := hpos r hr he
      linarith

theorem Bc_bounds (d : ℕ) : 0 < Bc d ∧ Bc d ≤ 1 / 2 := by
  have : ∀ d, (0 < Bc d ∧ Bc d ≤ 1 / 2) ∧ (0 < Bc (d + 1) ∧ Bc (d + 1) ≤ 1 / 2) := by
    intro d
    induction d with
    | zero => simp only [Bc]; norm_num
    | succ d ih =>
      refine ⟨ih.2, ?_⟩
      obtain ⟨h1, h2⟩ := ih.2
      show 0 < Bc (d + 1) ^ 2 / 6 ∧ Bc (d + 1) ^ 2 / 6 ≤ 1 / 2
      constructor
      · positivity
      · nlinarith
  exact (this d).1

end MegiddoLP.LL.MM


namespace MegiddoLP.LL.MM
open MegiddoLP.LL

def sq : List OS → OS
  | [] => .skip
  | a :: l => .seq a (sq l)

def rsq : List RS → RS
  | [] => .skip
  | a :: l => .seq a (rsq l)

def exSum (f : ℕ → Ex) : ℕ → Ex
  | 0 => .c 0
  | n + 1 => .add (exSum f n) (f n)

def setMany (base : ℕ) (e : ℕ → Ex) : ℕ → OS
  | 0 => .skip
  | n + 1 => .seq (setMany base e n) (.set (base + n) (e n))

def rsetMany (base : ℕ) (e : ℕ → Ex) : ℕ → RS
  | 0 => .skip
  | n + 1 => .seq (rsetMany base e n) (.set (base + n) (e n))

def colsEs (n : ℕ) : List Ex := (List.range n).map Ex.col

def exRd (P : ℕ → Prop) : Ex → Prop
  | .c _ => True
  | .v s => P s
  | .col _ => True
  | .col2 _ => True
  | .add a b => exRd P a ∧ exRd P b
  | .sub a b => exRd P a ∧ exRd P b
  | .mul a b => exRd P a ∧ exRd P b
  | .div a b => exRd P a ∧ exRd P b

theorem exRd_mono {P Q : ℕ → Prop} (hPQ : ∀ s, P s → Q s) : ∀ e : Ex, exRd P e → exRd Q e
  | .c _, _ => trivial
  | .v s, h => hPQ s h
  | .col _, _ => trivial
  | .col2 _, _ => trivial
  | .add a b, h => ⟨exRd_mono hPQ a h.1, exRd_mono hPQ b h.2⟩
  | .sub a b, h => ⟨exRd_mono hPQ a h.1, exRd_mono hPQ b h.2⟩
  | .mul a b, h => ⟨exRd_mono hPQ a h.1, exRd_mono hPQ b h.2⟩
  | .div a b, h => ⟨exRd_mono hPQ a h.1, exRd_mono hPQ b h.2⟩

theorem eval_congr_rd {P : ℕ → Prop} {sc sc' : ℕ → ℝ} (hsc : ∀ s, P s → sc s = sc' s)
    (r r2 : Row) : ∀ e : Ex, exRd P e → e.eval sc r r2 = e.eval sc' r r2
  | .c _, _ => rfl
  | .v s, h => hsc s h
  | .col _, _ => rfl
  | .col2 _, _ => rfl
  | .add a b, h => by
    simp only [Ex.eval]; rw [eval_congr_rd hsc r r2 a h.1, eval_congr_rd hsc r r2 b h.2]
  | .sub a b, h => by
    simp only [Ex.eval]; rw [eval_congr_rd hsc r r2 a h.1, eval_congr_rd hsc r r2 b h.2]
  | .mul a b, h => by
    simp only [Ex.eval]; rw [eval_congr_rd hsc r r2 a h.1, eval_congr_rd hsc r r2 b h.2]
  | .div a b, h => by
    simp only [Ex.eval]; rw [eval_congr_rd hsc r r2 a h.1, eval_congr_rd hsc r r2 b h.2]

theorem eval_exSum (f : ℕ → Ex) (sc : ℕ → ℝ) (r r2 : Row) (n : ℕ) :
    (exSum f n).eval sc r r2 = ∑ l ∈ Finset.range n, (f l).eval sc r r2 := by
  induction n with
  | zero => simp [exSum, Ex.eval]
  | succ n ih => simp [exSum, Ex.eval, ih, Finset.sum_range_succ]

theorem rd_exSum {P : ℕ → Prop} (f : ℕ → Ex) (n : ℕ) (h : ∀ l < n, exRd P (f l)) :
    exRd P (exSum f n) := by
  induction n with
  | zero => trivial
  | succ n ih => exact ⟨ih fun l hl => h l (by omega), h n (by omega)⟩

theorem noCol_exSum (f : ℕ → Ex) (n : ℕ) (h : ∀ l < n, (f l).noCol) : (exSum f n).noCol := by
  induction n with
  | zero => trivial
  | succ n ih => exact ⟨ih fun l hl => h l (by omega), h n (by omega)⟩

theorem colLt_exSum {W : ℕ} (f : ℕ → Ex) (n : ℕ) (h : ∀ l < n, (f l).colLt W) :
    (exSum f n).colLt W := by
  induction n with
  | zero => trivial
  | succ n ih => exact ⟨ih fun l hl => h l (by omega), h n (by omega)⟩

theorem colLt_of_noCol (W : ℕ) : ∀ e : Ex, e.noCol → e.colLt W
  | .c _, _ => trivial
  | .v _, _ => trivial
  | .add a b, h => ⟨colLt_of_noCol W a h.1, colLt_of_noCol W b h.2⟩
  | .sub a b, h => ⟨colLt_of_noCol W a h.1, colLt_of_noCol W b h.2⟩
  | .mul a b, h => ⟨colLt_of_noCol W a h.1, colLt_of_noCol W b h.2⟩
  | .div a b, h => ⟨colLt_of_noCol W a h.1, colLt_of_noCol W b h.2⟩

theorem evalO_v (sc : ℕ → ℝ) (s : ℕ) : (Ex.v s).evalO sc = sc s := rfl

theorem mkRow_range (n : ℕ) (f : ℕ → ℝ) :
    mkRow ((List.range n).map f) = fun j => if j < n then f j else 0 := by
  funext j
  unfold mkRow
  by_cases h : j < n
  · simp [h, List.getD_eq_getElem?_getD]
  · simp [h, List.getD_eq_getElem?_getD]

theorem map_eval_range (n : ℕ) (f : ℕ → Ex) (g : Ex → ℝ) :
    ((List.range n).map f).map g = (List.range n).map (fun l => g (f l)) := by
  simp [List.map_map, Function.comp_def]

theorem mkRow_colsEs (n : ℕ) (sc : ℕ → ℝ) (r r2 : Row) :
    mkRow ((colsEs n).map (Ex.eval sc r r2)) = trunc n r := by
  unfold colsEs; rw [map_eval_range, mkRow_range]; rfl

theorem colsEs_length (n : ℕ) : (colsEs n).length = n := by simp [colsEs]

theorem colsEs_colLt {W n : ℕ} (h : n ≤ W) : ∀ e ∈ colsEs n, e.colLt W := by
  intro e he
  simp only [colsEs, List.mem_map, List.mem_range] at he
  obtain ⟨l, hl, rfl⟩ := he
  show l < W; omega

theorem writes_sq (l : List OS) (s : ℕ) : (sq l).writes s ↔ ∃ a ∈ l, a.writes s := by
  induction l with
  | nil => simp [sq, OS.writes]
  | cons a l ih => simp [sq, OS.writes, ih]

theorem wf_sq {W V : ℕ} (l : List OS) : (sq l).wf W V ↔ ∀ a ∈ l, a.wf W V := by
  induction l with
  | nil => simp [sq, OS.wf]
  | cons a l ih => simp [sq, OS.wf, ih]

theorem writes_rsq (l : List RS) (s : ℕ) : (rsq l).writes s ↔ ∃ a ∈ l, a.writes s := by
  induction l with
  | nil => simp [rsq, RS.writes]
  | cons a l ih => simp [rsq, RS.writes, ih]

theorem wf_rsq {W V Y : ℕ} {Z : Option ℕ} (l : List RS) :
    (rsq l).wf W V Y Z ↔ ∀ a ∈ l, a.wf W V Y Z := by
  induction l with
  | nil => simp [rsq, RS.wf]
  | cons a l ih => simp [rsq, RS.wf, ih]

theorem writes_setMany (base : ℕ) (e : ℕ → Ex) (n s : ℕ) :
    (setMany base e n).writes s → base ≤ s ∧ s < base + n := by
  induction n with
  | zero => simp [setMany, OS.writes]
  | succ n ih =>
    simp only [setMany, OS.writes]
    rintro (h | h)
    · have := ih h; omega
    · omega

theorem wf_setMany {W V : ℕ} (base : ℕ) (e : ℕ → Ex) (n : ℕ) (h : ∀ l < n, (e l).noCol) :
    (setMany base e n).wf W V := by
  induction n with
  | zero => trivial
  | succ n ih => exact ⟨ih fun l hl => h l (by omega), h n (by omega)⟩

theorem writes_rsetMany (base : ℕ) (e : ℕ → Ex) (n s : ℕ) :
    (rsetMany base e n).writes s → base ≤ s ∧ s < base + n := by
  induction n with
  | zero => simp [rsetMany, RS.writes]
  | succ n ih =>
    simp only [rsetMany, RS.writes]
    rintro (h | h)
    · have := ih h; omega
    · omega

theorem wf_rsetMany {W V Y : ℕ} {Z : Option ℕ} (base : ℕ) (e : ℕ → Ex) (n : ℕ)
    (h : ∀ l < n, (e l).colLt W) : (rsetMany base e n).wf W V Y Z := by
  induction n with
  | zero => trivial
  | succ n ih => exact ⟨ih fun l hl => h l (by omega), h n (by omega)⟩

section exec
variable {inp : ℤ → ℝ}

theorem exec_sq_nil (E : Env) : LExec inp (sq []) E E 1 := LExec.skip

theorem exec_sq_cons {a : OS} {l : List OS} {E E₁ E₂ : Env} {c₁ c₂ : ℕ}
    (ha : LExec inp a E E₁ c₁) (hl : LExec inp (sq l) E₁ E₂ c₂) :
    LExec inp (sq (a :: l)) E E₂ (c₁ + c₂) := LExec.seq ha hl

theorem exec_setMany (base : ℕ) (e : ℕ → Ex) (n : ℕ)
    (hrd : ∀ l < n, exRd (fun s => s < base ∨ base + n ≤ s) (e l)) (E : Env) :
    LExec inp (setMany base e n) E
      ⟨fun s => if base ≤ s ∧ s < base + n then (e (s - base)).evalO E.sc else E.sc s, E.ls⟩
      (n + 1) := by
  induction n with
  | zero =>
    have : (⟨fun s => if base ≤ s ∧ s < base + 0 then (e (s - base)).evalO E.sc else E.sc s,
        E.ls⟩ : Env) = E := by
      cases E; simp only [Env.mk.injEq, and_true]; funext s; simp <;> omega
    rw [this]; exact LExec.skip
  | succ n ih =>
    have ih' := ih (fun l hl => exRd_mono (fun s hs => by omega) (e l) (hrd l (by omega)))
    have h2 := LExec.set (inp := inp) (s := base + n) (e := e n)
      (E := ⟨fun s => if base ≤ s ∧ s < base + n then (e (s - base)).evalO E.sc else E.sc s, E.ls⟩)
    have h3 := LExec.seq ih' h2
    show LExec inp (.seq (setMany base e n) (.set (base + n) (e n))) E _ (n + 1 + 1)
    convert h3 using 2
    simp only [Env.mk.injEq, and_true]
    funext s
    have hev : (e n).evalO (fun s => if base ≤ s ∧ s < base + n then
        (e (s - base)).evalO E.sc else E.sc s) = (e n).evalO E.sc := by
      unfold Ex.evalO
      refine eval_congr_rd (P := fun s => s < base ∨ base + (n + 1) ≤ s) ?_ _ _ _ (hrd n (by omega))
      intro s hs
      have : ¬ (base ≤ s ∧ s < base + n) := by omega
      simp [this]
    by_cases hs : s = base + n
    · subst hs; simp [hev]
    · rw [Function.update_of_ne hs]
      by_cases h1 : base ≤ s ∧ s < base + n
      · have h1' : base ≤ s ∧ s < base + (n + 1) := by omega
        simp [h1, h1']
      · have h1' : ¬ (base ≤ s ∧ s < base + (n + 1)) := by omega
        simp [h1, h1']

theorem foldl_induct {α β : Type*} (f : β → α → β) (P : List α → β → Prop) (l : List α) (b : β)
    (h0 : P [] b) (hs : ∀ pre a b, P pre b → P (pre ++ [a]) (f b a)) : P l (l.foldl f b) := by
  induction l using List.reverseRecOn with
  | nil => exact h0
  | append_singleton l a ih => rw [List.foldl_append]; exact hs l a _ ih

theorem scan_emit (E : Env) (body : RS) (L : ℕ) (g : Row → List Row)
    (h : ∀ r (st : RSt), st.sc = E.sc →
      body.run r st = ⟨st.sc, Function.update st.out L (st.out L ++ g r), st.cur, st.r2⟩)
    (rows : List Row) :
    scanEnv E none body rows = ⟨E.sc, Function.update E.ls L (E.ls L ++ rows.flatMap g)⟩ := by
  unfold scanEnv
  simp only
  have := foldl_induct (fun st r => body.run r st)
    (fun pre st => st.sc = E.sc ∧ st.out = Function.update E.ls L (E.ls L ++ pre.flatMap g))
    rows ⟨E.sc, E.ls, [], fun _ => 0⟩ ⟨rfl, by simp⟩
    (by
      rintro pre a st ⟨h1, h2⟩
      rw [h a st h1]
      refine ⟨h1, ?_⟩
      simp only [h2, Function.update_self, Function.update_idem, List.flatMap_append,
        List.append_assoc, List.flatMap_cons, List.flatMap_nil, List.append_nil])
  rw [this.1, this.2]

theorem scan_sc (E : Env) (body : RS) (F : Row → (ℕ → ℝ) → (ℕ → ℝ))
    (h : ∀ r (st : RSt), body.run r st = ⟨F r st.sc, st.out, st.cur, st.r2⟩) (rows : List Row) :
    scanEnv E none body rows = ⟨rows.foldl (fun sc r => F r sc) E.sc, E.ls⟩ := by
  unfold scanEnv
  simp only
  have := foldl_induct (fun st r => body.run r st)
    (fun pre st => st.sc = pre.foldl (fun sc r => F r sc) E.sc ∧ st.out = E.ls)
    rows ⟨E.sc, E.ls, [], fun _ => 0⟩ ⟨rfl, rfl⟩
    (by
      rintro pre a st ⟨h1, h2⟩
      rw [h a st]
      exact ⟨by rw [List.foldl_append, h1]; rfl, h2⟩)
  rw [this.1, this.2]

end exec

theorem le_mul_succ {c A n : ℕ} (h : c ≤ A) : c ≤ A * (n + 1) :=
  h.trans (Nat.le_mul_of_pos_right A (Nat.succ_pos n))

end MegiddoLP.LL.MM


namespace MegiddoLP.LL.MM
open MegiddoLP.LL

structure MMOKD (D : ℕ) (m : ℕ → OS) (sz w C : ℕ) : Prop where
  szge : D + 2 ≤ sz
  wf : ∀ b W V, w ≤ W → b + sz ≤ V → (m b).wf W V
  writes : ∀ b s, (m b).writes s → b ≤ s ∧ s < b + sz
  spec : ∀ (b : ℕ) (inp : ℤ → ℝ) (E : Env), ∃ E' c, LExec inp (m b) E E' c ∧
    c ≤ C * ((E.ls b).length + 1) ∧
    MMSpec D (E.ls b) (E'.sc b) (E'.sc (b + 1)) (fun j => E'.sc (b + 2 + j))

def XS (N : ℕ) (G : List Row) (θ : ℝ) : Set (ℕ → ℝ) := {y | ∀ r ∈ G, gval N r y < θ}

section layout
variable (D b : ℕ)
 def iDone : ℕ := b + D + 3
 def iTh : ℕ := b + D + 4
 def iSg : ℕ := b + D + 5
 def iQ : ℕ := b + D + 6
 def iGo : ℕ := b + 2 * D + 8
 def iCnt : ℕ := b + 2 * D + 9
 def iFlag : ℕ := b + 2 * D + 10
 def iS : ℕ := b + 2 * D + 11
 def iH : ℕ := b + 3 * D + 13
 def iHo : ℕ := b + 3 * D + 14
 def iK : ℕ := b + 3 * D + 15
 def iXh : ℕ := b + 3 * D + 16
 def iVv : ℕ := b + 4 * D + 17
 def iPf : ℕ := b + 4 * D + 18
 def iSub : ℕ := b + 4 * D + 19
end layout

def iMds (D szD b : ℕ) : ℕ := b + 4 * D + 19 + szD

def szStep (D szD : ℕ) (szM : ℕ → ℕ → ℕ) : ℕ := 4 * D + 19 + szD + szM (D + 1) (2 * D + 4)

def wStep (D wD : ℕ) (wM : ℕ → ℕ → ℕ) : ℕ := max (3 * D + 7) (max wD (wM (D + 1) (2 * D + 4)))

section exprs
variable (D b : ℕ)

def eDotXh : Ex := exSum (fun l => .mul (.col l) (.v (iXh D b + l))) (D + 1)

def eAct : Ex := .sub (.sub (.col (D + 1)) (eDotXh D b)) (.v (iVv D b))

def rEs (j : ℕ) (bconst βe : Ex) : List Ex :=
  (List.range (D + 1)).map fun l =>
    if l < D then .sub (.col (idx j l)) (.div (.mul (.col j) (.v (iQ D b + idx j l))) (.v (iQ D b + j)))
    else .sub bconst (.div (.mul (.col j) βe) (.v (iQ D b + j)))

def xhE (j l : ℕ) : Ex :=
  if l < j then .v (iSub D b + 2 + l)
  else if l = j then
    .div (.sub (.v (iQ D b + (D + 1)))
      (exSum (fun i => .mul (.v (iQ D b + idx j i)) (.v (iSub D b + 2 + i))) D)) (.v (iQ D b + j))
  else .v (iSub D b + 2 + (l - 1))

def hEs : List Ex :=
  (List.range (3 * D + 6)).map fun l =>
    if l ≤ D + 1 then .sub (.v (iS D b + l)) (.col l)
    else if l ≤ 2 * D + 3 then .v (iS D b + (l - (D + 2)))
    else .col (l - (2 * D + 4))

def eDeg : Ex :=
  exSum (fun l => .mul (.sub (.col l) (.v (iS D b + l))) (.sub (.col l) (.v (iS D b + l)))) (D + 1)

def prevEs : List Ex := (List.range (D + 2)).map fun l => .v (iS D b + l)

def pEs : List Ex := (List.range (D + 2)).map fun l => .col (D + 2 + l)

def qEs : List Ex := (List.range (D + 2)).map fun l => .col (2 * D + 4 + l)

end exprs

section oracle
variable (D : ℕ) (mmD : ℕ → OS) (b : ℕ)

def restrictP (j : ℕ) : OS :=
  sq [.clear (iSub D b), .scan b none (.emit (iSub D b) (rEs D b j (.col (D + 1)) (.v (iQ D b + (D + 1)))))]

def dirP (j : ℕ) (s : ℝ) : OS :=
  sq [.clear (iSub D b),
    .scan b none (.ite (.mul (eAct D b) (eAct D b)) (.emit (iSub D b) (rEs D b j (.c 0) (.c s))) .skip),
    mmD (iSub D b),
    .ite (.v (iSub D b)) (.set (iPf D b) (.c 1))
      (.ite (.sub (.c 0) (.v (iSub D b + 1))) (.set (iPf D b) (.c 0)) (.set (iPf D b) (.c 1)))]

def sideP (s : ℝ) : OS :=
  sq [.set (iSg D b) (.c s), .ite (.sub (.v (iTh D b)) (.v (iVv D b))) .skip (.set (iTh D b) (.v (iVv D b)))]

def globP : OS :=
  sq [.set (iDone D b) (.c 1), .set b (.c 1), .set (b + 1) (.v (iVv D b)),
    setMany (b + 2) (fun l => .v (iXh D b + l)) (D + 1)]

def unbP : OS := sq [.set (iDone D b) (.c 1), .set b (.c 0)]

def liftP (j : ℕ) : OS :=
  sq [setMany (iXh D b) (xhE D b j) (D + 1), .set (iVv D b) (.v (iSub D b + 1)),
    dirP D mmD b j 1,
    .ite (.v (iPf D b))
      (sq [dirP D mmD b j (-1), .ite (.v (iPf D b)) (globP D b) (sideP D b (-1))])
      (sideP D b 1)]

def obody (j : ℕ) : OS :=
  sq [restrictP D b j, mmD (iSub D b), .ite (.v (iSub D b)) (unbP D b) (liftP D mmD b j)]

def casc : List ℕ → OS
  | [] => .set (iSg D b) (.c 1)
  | j :: t => .ite (.mul (.v (iQ D b + j)) (.v (iQ D b + j))) (casc t) (obody D mmD b j)

def orc : OS :=
  .ite (.mul (.v (iDone D b)) (.v (iDone D b))) (casc D mmD b (List.range (D + 1))) .skip

end oracle

section main
variable (D : ℕ) (mmD : ℕ → OS) (szD b : ℕ)
  (mds : ℕ → ℕ → ℕ → ℕ → ℕ → List (ℕ × ℕ) → OS → ℕ → ℕ → ℕ → ℕ → ℕ → OS)

def cntP (Y cnt : ℕ) : OS := sq [.set cnt (.c 0), .scan Y none (.set cnt (.add (.v cnt) (.c 1)))]

def goP : OS :=
  sq [.set (iGo D b) (.sub (.v (iCnt D b)) (.c 1)),
    .ite (.mul (.v (iDone D b)) (.v (iDone D b))) .skip (.set (iGo D b) (.c 0))]

def thP : OS :=
  sq [.set (iTh D b) (.c 0),
    .scan b none (.ite (.sub (.col (D + 1)) (.v (iTh D b))) .skip (.set (iTh D b) (.col (D + 1)))),
    .set (iTh D b) (.add (.v (iTh D b)) (.c 1))]

def pairBody : RS :=
  .ite (.v (iFlag D b))
    (.seq (rsetMany (iS D b) (fun l => .col l) (D + 2)) (.set (iFlag D b) (.c 1)))
    (.seq (.set (iFlag D b) (.c 0))
      (.ite (eDeg D b)
        (.ite (.sub (.col (D + 1)) (.v (iS D b + (D + 1))))
          (.emit (iK D b) (prevEs D b)) (.emit (iK D b) (colsEs (D + 2))))
        (.emit (iH D b) (hEs D b))))

def pairP : OS :=
  sq [.clear (iH D b), .clear (iK D b), .set (iFlag D b) (.c 0), .scan b none (pairBody D b),
    .scanLast b (iFlag D b) none (.emit (iK D b) (colsEs (D + 2)))]

def keepBody : RS :=
  .ite (.col (3 * D + 6))
    (.ite (.sub (.c 0) (.col (3 * D + 6)))
      (.seq (.emit (iK D b) (pEs D)) (.emit (iK D b) (qEs D)))
      (.emit (iK D b) (pEs D)))
    (.emit (iK D b) (qEs D))

def copyP : OS := sq [.clear b, .scan (iK D b) none (.emit b (colsEs (D + 2)))]

def mdsP : OS :=
  mds (D + 1) (2 * D + 4) (iMds D szD b) (iH D b) (iHo D b) [] (orc D mmD b)
    (iQ D b) (iSg D b) (iDone D b) (iTh D b) (D + 1)

def roundP : OS :=
  sq [thP D b, pairP D b, mdsP D mmD szD b mds,
    .ite (.mul (.v (iDone D b)) (.v (iDone D b)))
      (sq [.scan (iHo D b) none (keepBody D b), copyP D b]) .skip,
    cntP b (iCnt D b), goP D b]

def finalP : OS :=
  .ite (.mul (.v (iDone D b)) (.v (iDone D b)))
    (sq [.set b (.c 0), setMany (b + 2) (fun _ => .c 0) (D + 1),
      .scan b none (.ite (exSum (fun l => .mul (.col l) (.col l)) (D + 1))
        (.seq (.set b (.c 1)) (.set (b + 1) (.col (D + 1)))) .skip)])
    .skip

def mainP : OS :=
  sq [.set (iDone D b) (.c 0), cntP b (iCnt D b), goP D b, .loop (.v (iGo D b)) (roundP D mmD szD b mds),
    finalP D b]

end main

def Ko (D CD n : ℕ) : ℕ := (3 * CD + 4 * D + 100) * (n + 1)

def OInv (D b : ℕ) (G : List Row) (E : Env) : Prop :=
  E.ls b = G ∧
    (E.sc (iDone D b) ≠ 0 → MMSpec (D + 1) G (E.sc b) (E.sc (b + 1)) (fun l => E.sc (b + 2 + l)))

end MegiddoLP.LL.MM


namespace MegiddoLP.LL.MM
open MegiddoLP.LL

attribute [local instance] Classical.propDecidable

def degP (D : ℕ) (p q : Row) : Prop :=
  ∑ l ∈ Finset.range (D + 1), (q l - p l) * (q l - p l) ≤ 0

noncomputable def keepD (D : ℕ) (p q : Row) : Row :=
  if q (D + 1) - p (D + 1) ≤ 0 then trunc (D + 2) p else trunc (D + 2) q

noncomputable def hrow (D : ℕ) (p q : Row) : Row := fun j =>
  if j < 3 * D + 6 then
    (if j ≤ D + 1 then p j - q j else if j ≤ 2 * D + 3 then p (j - (D + 2)) else q (j - (2 * D + 4)))
  else 0

noncomputable def pairF (D : ℕ) : List Row → List Row × List Row
  | [] => ([], [])
  | [_] => ([], [])
  | p :: q :: l =>
    if degP D p q then (keepD D p q :: (pairF D l).1, (pairF D l).2)
    else ((pairF D l).1, hrow D p q :: (pairF D l).2)

def Pr (D : ℕ) (o : Row) : Row := fun j => if j < D + 2 then o (D + 2 + j) else 0

def Qr (D : ℕ) (o : Row) : Row := fun j => if j < D + 2 then o (2 * D + 4 + j) else 0

noncomputable def keepOut (D : ℕ) (o : Row) : List Row :=
  if o (3 * D + 6) ≤ 0 then (if 0 - o (3 * D + 6) ≤ 0 then [Pr D o, Qr D o] else [Pr D o])
  else [Qr D o]

theorem pairF_len (D : ℕ) : ∀ G : List Row,
    (pairF D G).1.length * 2 + (pairF D G).2.length * 2 + G.length % 2 = G.length
  | [] => by simp [pairF]
  | [_] => by simp [pairF]
  | p :: q :: l => by
    have ih := pairF_len D l
    by_cases h : degP D p q
    · simp only [pairF, if_pos h, List.length_cons]; omega
    · simp only [pairF, if_neg h, List.length_cons]; omega

theorem gval_keepD_le (D : ℕ) {p q : Row} (h : degP D p q) (y : ℕ → ℝ) :
    gval (D + 1) p y ≤ gval (D + 1) (keepD D p q) y ∧ gval (D + 1) q y ≤ gval (D + 1) (keepD D p q) y := by
  have hz : ∀ l ∈ Finset.range (D + 1), q l = p l := by
    have h0 : ∑ l ∈ Finset.range (D + 1), (q l - p l) * (q l - p l) = 0 :=
      le_antisymm h (Finset.sum_nonneg fun l _ => mul_self_nonneg _)
    intro l hl
    have := (Finset.sum_eq_zero_iff_of_nonneg (fun l _ => mul_self_nonneg (q l - p l))).1 h0 l hl
    have := mul_self_eq_zero.1 this; linarith
  have hd : dotN (D + 1) q y = dotN (D + 1) p y :=
    Finset.sum_congr rfl fun l hl => by rw [hz l hl]
  unfold keepD
  split_ifs with hk
  · rw [gval_trunc]; unfold gval; rw [hd]; constructor <;> linarith
  · rw [gval_trunc]; unfold gval; rw [hd]; constructor <;> linarith

theorem gval_keepD_eq (D : ℕ) (p q : Row) :
    (∀ y, gval (D + 1) (keepD D p q) y = gval (D + 1) p y) ∨
      (∀ y, gval (D + 1) (keepD D p q) y = gval (D + 1) q y) := by
  unfold keepD
  split_ifs
  · exact Or.inl fun y => gval_trunc _ _ _
  · exact Or.inr fun y => gval_trunc _ _ _

theorem pairF_K (D : ℕ) : ∀ G : List Row, ∀ k ∈ (pairF D G).1,
    ∃ r ∈ G, ∀ y, gval (D + 1) k y = gval (D + 1) r y
  | [] => by simp [pairF]
  | [_] => by simp [pairF]
  | p :: q :: l => by
    intro k hk
    have ih := pairF_K D l
    by_cases h : degP D p q
    · simp only [pairF, if_pos h, List.mem_cons] at hk
      rcases hk with rfl | hk
      · rcases gval_keepD_eq D p q with h1 | h1
        · exact ⟨p, by simp, h1⟩
        · exact ⟨q, by simp, h1⟩
      · obtain ⟨r, hr, he⟩ := ih k hk; exact ⟨r, by simp [hr], he⟩
    · simp only [pairF, if_neg h] at hk
      obtain ⟨r, hr, he⟩ := ih k hk; exact ⟨r, by simp [hr], he⟩

theorem pairF_H (D : ℕ) : ∀ G : List Row, ∀ h ∈ (pairF D G).2,
    ∃ p ∈ G, ∃ q ∈ G, h = hrow D p q ∧ ¬ degP D p q
  | [] => by simp [pairF]
  | [_] => by simp [pairF]
  | p :: q :: l => by
    intro k hk
    have ih := pairF_H D l
    by_cases h : degP D p q
    · simp only [pairF, if_pos h] at hk
      obtain ⟨p', hp, q', hq, he⟩ := ih k hk
      exact ⟨p', by simp [hp], q', by simp [hq], he⟩
    · simp only [pairF, if_neg h, List.mem_cons] at hk
      rcases hk with rfl | hk
      · exact ⟨p, by simp, q, by simp, rfl, h⟩
      · obtain ⟨p', hp, q', hq, he⟩ := ih k hk
        exact ⟨p', by simp [hp], q', by simp [hq], he⟩

theorem pairF_cover (D : ℕ) : ∀ G : List Row, ∀ r ∈ G,
    (∃ k ∈ (pairF D G).1, ∀ y, gval (D + 1) r y ≤ gval (D + 1) k y) ∨
    (∃ p q, hrow D p q ∈ (pairF D G).2 ∧ (r = p ∨ r = q)) ∨
    r ∈ G.drop (G.length - G.length % 2)
  | [] => by simp
  | [_] => by intro r hr; right; right; simpa using hr
  | p :: q :: l => by
    intro r hr
    have ih := pairF_cover D l
    have hdrop : (p :: q :: l).drop ((p :: q :: l).length - (p :: q :: l).length % 2) =
        l.drop (l.length - l.length % 2) := by
      have h1 : (p :: q :: l).length - (p :: q :: l).length % 2 =
          (l.length - l.length % 2) + 2 := by
        simp only [List.length_cons]
        have : (l.length + 1 + 1) % 2 = l.length % 2 := by omega
        rw [this]; have := Nat.mod_le l.length 2; omega
      rw [h1]; rfl
    rw [hdrop]
    rcases List.mem_cons.1 hr with rfl | hr'
    · by_cases h : degP D r q
      · left; exact ⟨keepD D r q, by simp [pairF, if_pos h], fun y => (gval_keepD_le D h y).1⟩
      · right; left; exact ⟨r, q, by simp [pairF, if_neg h], Or.inl rfl⟩
    rcases List.mem_cons.1 hr' with rfl | hl
    · by_cases h : degP D p r
      · left; exact ⟨keepD D p r, by simp [pairF, if_pos h], fun y => (gval_keepD_le D h y).2⟩
      · right; left; exact ⟨p, r, by simp [pairF, if_neg h], Or.inr rfl⟩
    rcases ih r hl with ⟨k, hk, hle⟩ | ⟨p', q', hm, he⟩ | hd
    · left; refine ⟨k, ?_, hle⟩
      by_cases h : degP D p q <;> simp [pairF, h, hk]
    · right; left; refine ⟨p', q', ?_, he⟩
      by_cases h : degP D p q <;> simp [pairF, h, hm]
    · right; right; exact hd

theorem keepOut_len1 (D : ℕ) (o : Row) :
    (keepOut D o).length + (if o (3 * D + 6) = 0 then 0 else 1) = 2 := by
  unfold keepOut
  by_cases h0 : o (3 * D + 6) = 0
  · simp [h0]
  · by_cases h1 : o (3 * D + 6) ≤ 0
    · have h2 : ¬ (0 - o (3 * D + 6) ≤ 0) := by
        intro h; exact h0 (le_antisymm h1 (by linarith))
      rw [if_pos h1, if_neg h2, if_neg h0]; rfl
    · rw [if_neg h1, if_neg h0]; rfl

theorem keepOut_len (D : ℕ) (Ho : List Row) :
    (Ho.flatMap (keepOut D)).length + (Ho.filter fun o => decide (o (3 * D + 6) ≠ 0)).length =
      2 * Ho.length := by
  induction Ho with
  | nil => simp
  | cons o Ho ih =>
    have h1 := keepOut_len1 D o
    rw [List.flatMap_cons, List.length_append, List.filter_cons, List.length_cons]
    by_cases h0 : o (3 * D + 6) = 0
    · rw [if_neg (by simp [h0])]; rw [if_pos h0] at h1; omega
    · rw [if_pos (by simp [h0]), List.length_cons]; rw [if_neg h0] at h1; omega

theorem match_rows {D : ℕ} {o p q : Row}
    (he : trunc (3 * D + 6) o = trunc (3 * D + 6) (hrow D p q)) :
    (∀ j ≤ D + 1, Pr D o j = p j) ∧ (∀ j ≤ D + 1, Qr D o j = q j) ∧
      (∀ j ≤ D + 1, o j = p j - q j) := by
  have hv : ∀ j < 3 * D + 6, o j = hrow D p q j := by
    intro j hj
    have := congrFun he j
    simp only [trunc, hj, if_true] at this
    exact this
  refine ⟨fun j hj => ?_, fun j hj => ?_, fun j hj => ?_⟩
  · simp only [Pr, show j < D + 2 by omega, if_true]
    rw [hv _ (by omega)]
    simp only [hrow, show D + 2 + j < 3 * D + 6 by omega, if_true,
      show ¬ (D + 2 + j ≤ D + 1) by omega, if_false, show D + 2 + j ≤ 2 * D + 3 by omega]
    congr 1; omega
  · simp only [Qr, show j < D + 2 by omega, if_true]
    rw [hv _ (by omega)]
    simp only [hrow, show 2 * D + 4 + j < 3 * D + 6 by omega, if_true,
      show ¬ (2 * D + 4 + j ≤ D + 1) by omega, if_false, show ¬ (2 * D + 4 + j ≤ 2 * D + 3) by omega]
    congr 1; omega
  · rw [hv _ (by omega)]
    simp only [hrow, show j < 3 * D + 6 by omega, if_true, hj]

theorem gval_Pr {D : ℕ} {o p : Row} (h : ∀ j ≤ D + 1, Pr D o j = p j) (y : ℕ → ℝ) :
    gval (D + 1) (Pr D o) y = gval (D + 1) p y := gval_row_congr h y

theorem exists_match {D : ℕ} {H Ho : List Row}
    (hperm : (Ho.map (trunc (3 * D + 6))).Perm (H.map (trunc (3 * D + 6)))) {h : Row}
    (hh : h ∈ H) : ∃ o ∈ Ho, trunc (3 * D + 6) o = trunc (3 * D + 6) h := by
  have : trunc (3 * D + 6) h ∈ Ho.map (trunc (3 * D + 6)) :=
    hperm.mem_iff.2 (List.mem_map_of_mem hh)
  obtain ⟨o, ho, he⟩ := List.mem_map.1 this
  exact ⟨o, ho, he⟩

theorem keep_rows {D : ℕ} {G H Ho : List Row}
    (hperm : (Ho.map (trunc (3 * D + 6))).Perm (H.map (trunc (3 * D + 6))))
    (hH : ∀ h ∈ H, ∃ p ∈ G, ∃ q ∈ G, h = hrow D p q ∧ ¬ degP D p q) :
    ∀ k ∈ Ho.flatMap (keepOut D), ∃ r ∈ G, ∀ y, gval (D + 1) k y = gval (D + 1) r y := by
  intro k hk
  obtain ⟨o, ho, hko⟩ := List.mem_flatMap.1 hk
  have : trunc (3 * D + 6) o ∈ H.map (trunc (3 * D + 6)) :=
    hperm.mem_iff.1 (List.mem_map_of_mem ho)
  obtain ⟨h, hh, he⟩ := List.mem_map.1 this
  obtain ⟨p, hp, q, hq, rfl, _⟩ := hH h hh
  obtain ⟨h1, h2, _⟩ := match_rows he.symm
  have hk' : k = Pr D o ∨ k = Qr D o := by
    unfold keepOut at hko
    split_ifs at hko <;> simp at hko <;> tauto
  rcases hk' with rfl | rfl
  · exact ⟨p, hp, gval_Pr h1⟩
  · exact ⟨q, hq, fun y => gval_row_congr h2 y⟩

theorem keep_dom {D : ℕ} {H Ho : List Row} {Xs : Set (ℕ → ℝ)}
    (hperm : (Ho.map (trunc (3 * D + 6))).Perm (H.map (trunc (3 * D + 6))))
    (hsig : ∀ o ∈ Ho, o (3 * D + 6) ≠ 0 → (o (3 * D + 6) = 1 ∨ o (3 * D + 6) = -1) ∧
      ∀ x ∈ Xs, SignIs (dotN (D + 1) (trunc (D + 1) o) x - o (D + 1)) (o (3 * D + 6)))
    {p q : Row} (hm : hrow D p q ∈ H) {y : ℕ → ℝ} (hy : y ∈ Xs) :
    ∀ r, (r = p ∨ r = q) → ∃ k ∈ Ho.flatMap (keepOut D), gval (D + 1) r y ≤ gval (D + 1) k y := by
  obtain ⟨o, ho, he⟩ := exists_match hperm hm
  obtain ⟨h1, h2, h3⟩ := match_rows he
  have gP : gval (D + 1) (Pr D o) y = gval (D + 1) p y := gval_Pr h1 y
  have gQ : gval (D + 1) (Qr D o) y = gval (D + 1) q y := gval_row_congr h2 y
  have hdot : dotN (D + 1) (trunc (D + 1) o) y - o (D + 1) = gval (D + 1) q y - gval (D + 1) p y := by
    have e1 : dotN (D + 1) (trunc (D + 1) o) y = dotN (D + 1) p y - dotN (D + 1) q y := by
      unfold dotN
      rw [← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun j hj => ?_
      have hj' := Finset.mem_range.1 hj
      simp only [trunc, hj', if_true]
      rw [h3 j (by omega)]; ring
    rw [e1, h3 (D + 1) le_rfl]; unfold gval; ring
  have memK : ∀ k ∈ keepOut D o, k ∈ Ho.flatMap (keepOut D) := fun k hk =>
    List.mem_flatMap.2 ⟨o, ho, hk⟩
  intro r hr
  by_cases h0 : o (3 * D + 6) = 0
  · have hkeep : keepOut D o = [Pr D o, Qr D o] := by simp [keepOut, h0]
    rcases hr with rfl | rfl
    · exact ⟨Pr D o, memK _ (by simp [hkeep]), by rw [gP]⟩
    · exact ⟨Qr D o, memK _ (by simp [hkeep]), by rw [gQ]⟩
  obtain ⟨hpm, hs⟩ := hsig o ho h0
  have hsy := hs y hy
  rw [hdot] at hsy
  rcases hpm with h1' | h1'
  · have hkeep : keepOut D o = [Qr D o] := by
      have : ¬ o (3 * D + 6) ≤ 0 := by rw [h1']; norm_num
      simp [keepOut, this]
    have hlt : gval (D + 1) p y < gval (D + 1) q y := by
      rw [h1'] at hsy; unfold SignIs at hsy
      rcases hsy with ⟨_, h⟩ | ⟨h, _⟩
      · linarith
      · norm_num at h
    refine ⟨Qr D o, memK _ (by simp [hkeep]), ?_⟩
    rw [gQ]; rcases hr with rfl | rfl
    · exact hlt.le
    · exact le_rfl
  · have hkeep : keepOut D o = [Pr D o] := by
      have h2' : o (3 * D + 6) ≤ 0 := by rw [h1']; norm_num
      have h3' : ¬ (0 - o (3 * D + 6) ≤ 0) := by rw [h1']; norm_num
      simp only [keepOut, if_pos h2', if_neg h3']
    have hlt : gval (D + 1) q y < gval (D + 1) p y := by
      rw [h1'] at hsy; unfold SignIs at hsy
      rcases hsy with ⟨h, _⟩ | ⟨_, h⟩
      · norm_num at h
      · linarith
    refine ⟨Pr D o, memK _ (by simp [hkeep]), ?_⟩
    rw [gP]; rcases hr with rfl | rfl
    · exact le_rfl
    · exact hlt.le

end MegiddoLP.LL.MM


namespace MegiddoLP.LL.MM
open MegiddoLP.LL

attribute [local instance] Classical.propDecidable

theorem exec_eq {inp : ℤ → ℝ} {P : OS} {E E1 E2 : Env} {c c' : ℕ} (h : LExec inp P E E1 c)
    (he : E1 = E2) (hc : c = c') : LExec inp P E E2 c' := he ▸ hc ▸ h

theorem rd_flatMap_single (f : Row → Row) (l : List Row) : l.flatMap (fun r => [f r]) = l.map f := by
  induction l with
  | nil => rfl
  | cons a l ih => simp [List.flatMap_cons, ih]

theorem emit_run (L : ℕ) (es : List Ex) (r : Row) (st : RSt) :
    (RS.emit L es).run r st =
      ⟨st.sc, Function.update st.out L (st.out L ++ [mkRow (es.map (Ex.eval st.sc r st.r2))]),
        st.cur, st.r2⟩ := rfl

theorem scan_copy (E : Env) (L n : ℕ) (rows : List Row) :
    scanEnv E none (.emit L (colsEs n)) rows =
      ⟨E.sc, Function.update E.ls L (E.ls L ++ rows.map (trunc n))⟩ := by
  rw [scan_emit E _ L (fun r => [trunc n r]) (fun r st _ => by rw [emit_run, mkRow_colsEs]),
    rd_flatMap_single]

theorem th_fold (D θ : ℕ) : ∀ (l : List Row) (sc : ℕ → ℝ), ∃ t,
    l.foldl (fun sc r => if r (D + 1) - sc θ ≤ 0 then sc else Function.update sc θ (r (D + 1))) sc =
      Function.update sc θ t ∧ sc θ ≤ t ∧ ∀ r ∈ l, r (D + 1) ≤ t
  | [], sc => ⟨sc θ, by simp, le_rfl, by simp⟩
  | r :: l, sc => by
    obtain ⟨t, h1, h2, h3⟩ := th_fold D θ l
      (if r (D + 1) - sc θ ≤ 0 then sc else Function.update sc θ (r (D + 1)))
    refine ⟨t, ?_, ?_, ?_⟩
    · rw [List.foldl_cons, h1]
      split_ifs <;> simp
    · split_ifs at h2 with h
      · exact h2
      · simp at h2; linarith
    · intro r' hr'
      rcases List.mem_cons.1 hr' with rfl | hr'
      · split_ifs at h2 with h
        · linarith
        · simpa using h2
      · exact h3 r' hr'

theorem thP_run {inp : ℤ → ℝ} (D b : ℕ) (E : Env) : ∃ θ0 : ℝ,
    LExec inp (thP D b) E ⟨Function.update E.sc (iTh D b) θ0, E.ls⟩ ((E.ls b).length + 4) ∧
    ∀ r ∈ E.ls b, r (D + 1) < θ0 := by
  set θ := iTh D b
  have h1 := LExec.set (inp := inp) (s := θ) (e := .c 0) (E := E)
  set E1 : Env := ⟨Function.update E.sc θ ((Ex.c 0).evalO E.sc), E.ls⟩
  have h2 := LExec.scan (inp := inp) (Y := b) (Z := none)
    (body := .ite (.sub (.col (D + 1)) (.v θ)) .skip (.set θ (.col (D + 1)))) (E := E1)
  rw [scan_sc E1 _ (fun r sc => if r (D + 1) - sc θ ≤ 0 then sc else Function.update sc θ (r (D + 1)))
    (fun r st => by
      rcases st with ⟨sc, out, cur, r2⟩
      simp only [RS.run, Ex.eval]
      by_cases h : r (D + 1) - sc θ ≤ 0 <;> simp [h])] at h2
  obtain ⟨t, ht1, -, ht3⟩ := th_fold D θ (E1.ls b) E1.sc
  rw [ht1] at h2
  set E2 : Env := ⟨Function.update E1.sc θ t, E1.ls⟩
  have h3 := LExec.set (inp := inp) (s := θ) (e := .add (.v θ) (.c 1)) (E := E2)
  have h4 := LExec.skip (inp := inp) (E := ⟨Function.update E2.sc θ ((Ex.add (.v θ) (.c 1)).evalO E2.sc),
    E2.ls⟩)
  refine ⟨t + 1, ?_, fun r hr => by have := ht3 r hr; linarith⟩
  refine exec_eq (LExec.seq h1 (LExec.seq h2 (LExec.seq h3 h4))) ?_ (by simp [E1]; ring)
  simp [E1, E2, Ex.evalO, Ex.eval]

theorem cnt_fold (cnt : ℕ) : ∀ (l : List Row) (sc : ℕ → ℝ),
    l.foldl (fun sc _ => Function.update sc cnt (sc cnt + 1)) sc =
      Function.update sc cnt (sc cnt + l.length)
  | [], sc => by simp
  | r :: l, sc => by
    rw [List.foldl_cons, cnt_fold cnt l]
    simp only [Function.update_self, Function.update_idem, List.length_cons]
    congr 1; push_cast; ring

theorem cntP_run {inp : ℤ → ℝ} (Y cnt : ℕ) (E : Env) :
    LExec inp (cntP Y cnt) E ⟨Function.update E.sc cnt ((E.ls Y).length : ℝ), E.ls⟩
      ((E.ls Y).length + 3) := by
  have h1 := LExec.set (inp := inp) (s := cnt) (e := .c 0) (E := E)
  set E1 : Env := ⟨Function.update E.sc cnt ((Ex.c 0).evalO E.sc), E.ls⟩
  have h2 := LExec.scan (inp := inp) (Y := Y) (Z := none)
    (body := .set cnt (.add (.v cnt) (.c 1))) (E := E1)
  rw [scan_sc E1 _ (fun _ sc => Function.update sc cnt (sc cnt + 1))
    (fun r st => by cases st; rfl), cnt_fold] at h2
  have h4 := LExec.skip (inp := inp)
    (E := (⟨Function.update E1.sc cnt (E1.sc cnt + ((E1.ls Y).length : ℝ)), E1.ls⟩ : Env))
  refine exec_eq (LExec.seq h1 (LExec.seq h2 h4)) ?_ (by simp [E1]; ring)
  simp [E1, Ex.evalO, Ex.eval]

theorem goP_run {inp : ℤ → ℝ} (D b : ℕ) (E : Env) : ∃ c ≤ 4,
    LExec inp (goP D b) E ⟨Function.update E.sc (iGo D b)
      (if E.sc (iDone D b) = 0 then E.sc (iCnt D b) - 1 else 0), E.ls⟩ c := by
  have hne1 : iDone D b ≠ iGo D b := by unfold iDone iGo; omega
  have h1 := LExec.set (inp := inp) (s := iGo D b) (e := .sub (.v (iCnt D b)) (.c 1)) (E := E)
  set E1 : Env := ⟨Function.update E.sc (iGo D b) ((Ex.sub (.v (iCnt D b)) (.c 1)).evalO E.sc), E.ls⟩
  have hd : (Ex.mul (.v (iDone D b)) (.v (iDone D b))).evalO E1.sc =
      E.sc (iDone D b) * E.sc (iDone D b) := by
    simp [E1, Ex.evalO, Ex.eval, Function.update_of_ne hne1]
  by_cases h0 : E.sc (iDone D b) = 0
  · have h2 := LExec.iteT (inp := inp) (a := .skip) (b := .set (iGo D b) (.c 0))
      (show (Ex.mul (.v (iDone D b)) (.v (iDone D b))).evalO E1.sc ≤ 0 by rw [hd, h0]; simp)
      (LExec.skip (E := E1))
    refine ⟨1 + (1 + 1 + 1), by norm_num, exec_eq (LExec.seq h1 (LExec.seq h2 LExec.skip)) ?_ rfl⟩
    simp [E1, h0, Ex.evalO, Ex.eval]
  · have h2 := LExec.iteF (inp := inp) (a := .skip) (b := .set (iGo D b) (.c 0))
      (show ¬ (Ex.mul (.v (iDone D b)) (.v (iDone D b))).evalO E1.sc ≤ 0 by
        rw [hd]; exact not_le.2 (mul_self_pos.2 h0))
      (LExec.set (E := E1))
    refine ⟨1 + (1 + 1 + 1), by norm_num, exec_eq (LExec.seq h1 (LExec.seq h2 LExec.skip)) ?_ rfl⟩
    simp [E1, h0, Ex.evalO, Ex.eval]

theorem copyP_run {inp : ℤ → ℝ} (D b : ℕ) (E : Env) (hbK : b ≠ iK D b) :
    LExec inp (copyP D b) E ⟨E.sc, Function.update E.ls b ((E.ls (iK D b)).map (trunc (D + 2)))⟩
      ((E.ls (iK D b)).length + 3) := by
  have h1 := LExec.clear (inp := inp) (L := b) (E := E)
  set E1 : Env := ⟨E.sc, Function.update E.ls b []⟩
  have h2 := LExec.scan (inp := inp) (Y := iK D b) (Z := none) (body := .emit b (colsEs (D + 2)))
    (E := E1)
  rw [scan_copy] at h2
  have hK : E1.ls (iK D b) = E.ls (iK D b) := by simp [E1, Function.update_of_ne hbK.symm]
  refine exec_eq (LExec.seq h1 (LExec.seq h2 LExec.skip)) ?_ (by rw [hK]; ring)
  simp [E1, Function.update_of_ne hbK.symm]

theorem mkRow_pEs (D : ℕ) (sc : ℕ → ℝ) (o r2 : Row) :
    mkRow ((pEs D).map (Ex.eval sc o r2)) = Pr D o := by
  unfold pEs; rw [map_eval_range, mkRow_range]; rfl

theorem mkRow_qEs (D : ℕ) (sc : ℕ → ℝ) (o r2 : Row) :
    mkRow ((qEs D).map (Ex.eval sc o r2)) = Qr D o := by
  unfold qEs; rw [map_eval_range, mkRow_range]; rfl

theorem keep_run {inp : ℤ → ℝ} (D b : ℕ) (E : Env) :
    LExec inp (.scan (iHo D b) none (keepBody D b)) E
      ⟨E.sc, Function.update E.ls (iK D b) (E.ls (iK D b) ++ (E.ls (iHo D b)).flatMap (keepOut D))⟩
      ((E.ls (iHo D b)).length + 1) := by
  have h := LExec.scan (inp := inp) (Y := iHo D b) (Z := none) (body := keepBody D b) (E := E)
  rw [scan_emit E _ (iK D b) (keepOut D) (fun o st _ => by
    rcases st with ⟨sc, out, cur, r2⟩
    simp only [keepBody, RS.run, Ex.eval, keepOut, emit_run, mkRow_pEs, mkRow_qEs]
    by_cases h1 : o (3 * D + 6) ≤ 0 <;> by_cases h2 : 0 ≤ o (3 * D + 6) <;>
      simp [h1, h2])] at h
  exact h

theorem rsetMany_col_run (base n : ℕ) (r : Row) (st : RSt) :
    (rsetMany base (fun l => .col l) n).run r st =
      ⟨fun s => if base ≤ s ∧ s < base + n then r (s - base) else st.sc s, st.out, st.cur, st.r2⟩ := by
  induction n with
  | zero => cases st; simp only [rsetMany, RS.run]; congr; funext s; simp
  | succ n ih =>
    simp only [rsetMany, RS.run, ih, Ex.eval]
    congr 1
    funext s
    by_cases hs : s = base + n
    · subst hs; simp
    · rw [Function.update_of_ne hs]
      by_cases h1 : base ≤ s ∧ s < base + n
      · simp [h1, show base ≤ s ∧ s < base + (n + 1) by omega]
      · simp [h1, show ¬ (base ≤ s ∧ s < base + (n + 1)) by omega]

section pair
variable (D b : ℕ)

theorem run_store (r : Row) (st : RSt) (h : st.sc (iFlag D b) = 0) :
    (pairBody D b).run r st =
      ⟨fun s => if s = iFlag D b then 1 else
        if iS D b ≤ s ∧ s < iS D b + (D + 2) then r (s - iS D b) else st.sc s,
        st.out, st.cur, st.r2⟩ := by
  have hev : (Ex.v (iFlag D b)).eval st.sc r st.r2 ≤ 0 := by simp [Ex.eval, h]
  simp only [pairBody, RS.run, if_pos hev, rsetMany_col_run]
  congr 1
  funext s
  by_cases hs : s = iFlag D b
  · subst hs; simp [Ex.eval]
  · rw [Function.update_of_ne hs, if_neg hs]

theorem mkRow_prevEs (sc : ℕ → ℝ) (p q r2 : Row) (hs : ∀ l < D + 2, sc (iS D b + l) = p l) :
    mkRow ((prevEs D b).map (Ex.eval sc q r2)) = trunc (D + 2) p := by
  unfold prevEs; rw [map_eval_range, mkRow_range]
  funext j; unfold trunc
  split_ifs with hj
  · exact hs j hj
  · rfl

theorem mkRow_hEs (sc : ℕ → ℝ) (p q r2 : Row) (hs : ∀ l < D + 2, sc (iS D b + l) = p l) :
    mkRow ((hEs D b).map (Ex.eval sc q r2)) = hrow D p q := by
  unfold hEs; rw [map_eval_range, mkRow_range]
  funext j; unfold hrow
  by_cases hj : j < 3 * D + 6
  · rw [if_pos hj, if_pos hj]
    by_cases h1 : j ≤ D + 1
    · simp only [h1, if_true, Ex.eval]; rw [hs j (by omega)]
    · by_cases h2 : j ≤ 2 * D + 3
      · simp only [h1, h2, if_true, if_false, Ex.eval]; rw [hs _ (by omega)]
      · simp only [h1, h2, if_false, Ex.eval]
  · rw [if_neg hj, if_neg hj]

theorem eval_eDeg (sc : ℕ → ℝ) (p q r2 : Row) (hs : ∀ l < D + 2, sc (iS D b + l) = p l) :
    (eDeg D b).eval sc q r2 = ∑ l ∈ Finset.range (D + 1), (q l - p l) * (q l - p l) := by
  unfold eDeg; rw [eval_exSum]
  refine Finset.sum_congr rfl fun l hl => ?_
  have := Finset.mem_range.1 hl
  simp only [Ex.eval]; rw [hs l (by omega)]

theorem run_pair (p q : Row) (st : RSt) (h1 : st.sc (iFlag D b) = 1)
    (hs : ∀ l < D + 2, st.sc (iS D b + l) = p l) :
    (pairBody D b).run q st =
      ⟨Function.update st.sc (iFlag D b) 0,
        if degP D p q then Function.update st.out (iK D b) (st.out (iK D b) ++ [keepD D p q])
        else Function.update st.out (iH D b) (st.out (iH D b) ++ [hrow D p q]), st.cur, st.r2⟩ := by
  rcases st with ⟨sc, out, cur, r2⟩
  simp only at h1 hs ⊢
  have hne : ∀ l, iS D b + l ≠ iFlag D b := fun l => by unfold iS iFlag; omega
  have hs1 : ∀ l < D + 2, Function.update sc (iFlag D b) 0 (iS D b + l) = p l := fun l hl => by
    rw [Function.update_of_ne (hne l)]; exact hs l hl
  have hdeg := eval_eDeg D b (Function.update sc (iFlag D b) 0) p q r2 hs1
  have hN := hs1 (D + 1) (by omega)
  have hone : ¬ ((1 : ℝ) ≤ 0) := by norm_num
  simp only [pairBody, RS.run, Ex.eval, h1, hone, if_false, hdeg, hN, emit_run,
    mkRow_prevEs D b _ p q r2 hs1, mkRow_colsEs, mkRow_hEs D b _ p q r2 hs1]
  unfold degP keepD
  by_cases hd : ∑ l ∈ Finset.range (D + 1), (q l - p l) * (q l - p l) ≤ 0 <;>
    by_cases hk : q (D + 1) - p (D + 1) ≤ 0 <;> simp [hd, hk]

theorem pair_fold : ∀ (l : List Row) (st : RSt), st.sc (iFlag D b) = 0 →
    let st' := l.foldl (fun st r => (pairBody D b).run r st) st
    st'.out (iH D b) = st.out (iH D b) ++ (pairF D l).2 ∧
    st'.out (iK D b) = st.out (iK D b) ++ (pairF D l).1 ∧
    (∀ L, L ≠ iH D b → L ≠ iK D b → st'.out L = st.out L) ∧
    st'.sc (iFlag D b) = ((l.length % 2 : ℕ) : ℝ) ∧
    (∀ s, s ≠ iFlag D b → ¬ (iS D b ≤ s ∧ s < iS D b + (D + 2)) → st'.sc s = st.sc s)
  | [], st, h => by simp [pairF, h]
  | [r], st, h => by
    simp only [List.foldl_cons, List.foldl_nil, run_store D b r st h]
    refine ⟨by simp [pairF], by simp [pairF], fun L _ _ => by simp, by simp, fun s hs1 hs2 => ?_⟩
    simp [hs1, hs2]
  | p :: q :: l, st, h => by
    have hHK : iH D b ≠ iK D b := by unfold iH iK; omega
    set st1 := (pairBody D b).run p st with hst1
    have e1 := run_store D b p st h
    have hf1 : st1.sc (iFlag D b) = 1 := by rw [hst1, e1]; simp
    have hs1 : ∀ l < D + 2, st1.sc (iS D b + l) = p l := by
      intro l hl; rw [hst1, e1]; dsimp only
      have hne : iS D b + l ≠ iFlag D b := by unfold iS iFlag; omega
      rw [if_neg hne, if_pos (by omega), Nat.add_sub_cancel_left]
    set st2 := (pairBody D b).run q st1 with hst2
    have e2 := run_pair D b p q st1 hf1 hs1
    have hf2 : st2.sc (iFlag D b) = 0 := by rw [hst2, e2]; simp
    have ih := pair_fold l st2 hf2
    simp only [List.foldl_cons]
    rw [← hst1, ← hst2]
    obtain ⟨i1, i2, i3, i4, i5⟩ := ih
    have o1 : st1.out = st.out := by rw [hst1, e1]
    refine ⟨?_, ?_, fun L hL1 hL2 => ?_, ?_, fun s hs1' hs2' => ?_⟩
    · rw [i1, hst2, e2]
      by_cases hd : degP D p q
      · simp [hd, pairF, Function.update_of_ne hHK, o1]
      · simp [hd, pairF, o1]
    · rw [i2, hst2, e2]
      by_cases hd : degP D p q
      · simp [hd, pairF, o1]
      · simp [hd, pairF, Function.update_of_ne hHK.symm, o1]
    · rw [i3 L hL1 hL2, hst2, e2]
      by_cases hd : degP D p q
      · simp [hd, Function.update_of_ne hL2, o1]
      · simp [hd, Function.update_of_ne hL1, o1]
    · rw [i4]; simp only [List.length_cons]; norm_cast; omega
    · rw [i5 s hs1' hs2', hst2, e2]
      simp only
      rw [Function.update_of_ne hs1', hst1, e1]
      simp [hs1', hs2']

theorem pairP_run {inp : ℤ → ℝ} (E : Env) : ∃ E4 c,
    LExec inp (pairP D b) E E4 c ∧ c ≤ (E.ls b).length + 7 ∧
    E4.ls (iH D b) = (pairF D (E.ls b)).2 ∧
    E4.ls (iK D b) = (pairF D (E.ls b)).1 ++
      ((E.ls b).drop ((E.ls b).length - (E.ls b).length % 2)).map (trunc (D + 2)) ∧
    (∀ L, L ≠ iH D b → L ≠ iK D b → E4.ls L = E.ls L) ∧
    (∀ s, s ≠ iFlag D b → ¬ (iS D b ≤ s ∧ s < iS D b + (D + 2)) → E4.sc s = E.sc s) := by
  have hHK : iH D b ≠ iK D b := by unfold iH iK; omega
  have hbH : b ≠ iH D b := by unfold iH; omega
  have hbK : b ≠ iK D b := by unfold iK; omega
  have h1 := LExec.clear (inp := inp) (L := iH D b) (E := E)
  set E1 : Env := ⟨E.sc, Function.update E.ls (iH D b) []⟩
  have h2 := LExec.clear (inp := inp) (L := iK D b) (E := E1)
  set E2 : Env := ⟨E1.sc, Function.update E1.ls (iK D b) []⟩
  have h3 := LExec.set (inp := inp) (s := iFlag D b) (e := .c 0) (E := E2)
  set E3 : Env := ⟨Function.update E2.sc (iFlag D b) ((Ex.c 0).evalO E2.sc), E2.ls⟩
  have h4 := LExec.scan (inp := inp) (Y := b) (Z := none) (body := pairBody D b) (E := E3)
  have hE3b : E3.ls b = E.ls b := by
    simp [E3, E2, E1, Function.update_of_ne hbH, Function.update_of_ne hbK]
  have hf3 : E3.sc (iFlag D b) = 0 := by simp [E3, Ex.evalO, Ex.eval]
  have pf := pair_fold D b (E3.ls b) ⟨E3.sc, E3.ls, [], fun _ => 0⟩ hf3
  set E4 := scanEnv E3 none (pairBody D b) (E3.ls b) with hE4
  have hE4sc : E4.sc = ((E3.ls b).foldl (fun st r => (pairBody D b).run r st)
      ⟨E3.sc, E3.ls, [], fun _ => 0⟩).sc := rfl
  have hE4ls : E4.ls = ((E3.ls b).foldl (fun st r => (pairBody D b).run r st)
      ⟨E3.sc, E3.ls, [], fun _ => 0⟩).out := rfl
  obtain ⟨q1, q2, q3, q4, q5⟩ := pf
  rw [← hE4sc] at q4 q5; rw [← hE4ls] at q1 q2 q3
  rw [hE3b] at q1 q2 q4
  have hE4b : E4.ls b = E.ls b := by rw [q3 b hbH hbK]; exact hE3b
  set n := (E.ls b).length with hn
  have h5 := LExec.scanLast (inp := inp) (Y := b) (m := iFlag D b) (Z := none)
    (body := .emit (iK D b) (colsEs (D + 2))) (E := E4) (n % 2) q4
    (by rw [hE4b]; exact Nat.mod_le _ _)
  rw [scan_copy, hE4b] at h5
  refine ⟨_, _, LExec.seq h1 (LExec.seq h2 (LExec.seq h3 (LExec.seq h4 (LExec.seq h5 LExec.skip)))),
    ?_, ?_, ?_, ?_, ?_⟩
  · rw [hE3b]; have := Nat.mod_lt n (by norm_num : 2 > 0); omega
  · simp only; rw [Function.update_of_ne hHK, q1]; simp [E3, E2, E1, Function.update_of_ne hHK]
  · simp only; rw [Function.update_self, q2]; simp [E3, E2, E1]; omega
  · intro L hL1 hL2
    simp only; rw [Function.update_of_ne hL2, q3 L hL1 hL2]
    simp [E3, E2, E1, Function.update_of_ne hL1, Function.update_of_ne hL2]
  · intro s hs1 hs2
    simp only; rw [q5 s hs1 hs2]
    simp [E3, E2, E1, Function.update_of_ne hs1]

end pair

end MegiddoLP.LL.MM


namespace MegiddoLP.LL.MM
open MegiddoLP.LL

def OW (D szD b s : ℕ) : Prop :=
  s = b ∨ s = b + 1 ∨ (b + 2 ≤ s ∧ s < b + D + 3) ∨ s = iDone D b ∨ s = iTh D b ∨ s = iSg D b ∨
    (iXh D b ≤ s ∧ s < iXh D b + (D + 1)) ∨ s = iVv D b ∨ s = iPf D b ∨
    (iSub D b ≤ s ∧ s < iSub D b + szD)

section
variable {D : ℕ} {mmD : ℕ → OS} {szD : ℕ} (b : ℕ)
  (hw : ∀ b s, (mmD b).writes s → b ≤ s ∧ s < b + szD) (hsz : 0 < szD)
include hw hsz

theorem obody_writes (j s : ℕ) : (obody D mmD b j).writes s → OW D szD b s := by
  intro h
  by_cases h1 : (mmD (iSub D b)).writes s
  · have := hw _ _ h1; unfold OW; omega
  by_cases h2 : (setMany (iXh D b) (xhE D b j) (D + 1)).writes s
  · have := writes_setMany _ _ _ _ h2; unfold OW; omega
  by_cases h3 : (setMany (b + 2) (fun l => Ex.v (iXh D b + l)) (D + 1)).writes s
  · have := writes_setMany _ _ _ _ h3; unfold OW; omega
  simp only [obody, restrictP, liftP, dirP, sideP, globP, unbP, sq, OS.writes, RS.writes, h1, h2, h3,
    or_false, false_or] at h
  unfold OW iDone iTh iSg iXh iVv iPf iSub at *
  omega

theorem casc_writes (l : List ℕ) (s : ℕ) : (casc D mmD b l).writes s → OW D szD b s := by
  induction l with
  | nil => simp only [casc, OS.writes]; intro h; unfold OW; omega
  | cons j t ih =>
    simp only [casc, OS.writes]
    rintro (h | h)
    · exact ih h
    · exact obody_writes b hw hsz j s h

theorem orc_writes (s : ℕ) : (orc D mmD b).writes s → OW D szD b s := by
  simp only [orc, OS.writes, or_false]
  exact casc_writes b hw hsz _ s

end

end MegiddoLP.LL.MM


namespace MegiddoLP.LL.MM
open MegiddoLP.LL

noncomputable def cq (D b : ℕ) (sc : ℕ → ℝ) : ℕ → ℝ :=
  fun l => if l < D + 1 then sc (iQ D b + l) else 0

noncomputable def xhq (D b : ℕ) (sc : ℕ → ℝ) : ℕ → ℝ :=
  fun l => if l < D + 1 then sc (iXh D b + l) else 0

def subx (D b : ℕ) (sc : ℕ → ℝ) : ℕ → ℝ := fun i => sc (iSub D b + 2 + i)

def SFr (P : ℕ → Prop) (E E' : Env) : Prop := ∀ t, ¬ P t → E'.sc t = E.sc t

theorem SFr.trans {P Q : ℕ → Prop} {E E1 E2 : Env} (h1 : SFr P E E1) (h2 : SFr Q E1 E2) :
    SFr (fun t => P t ∨ Q t) E E2 := fun t ht => by
  rw [h2 t (fun h => ht (Or.inr h)), h1 t (fun h => ht (Or.inl h))]

theorem SFr.mono {P Q : ℕ → Prop} {E E' : Env} (h : SFr P E E') (hPQ : ∀ t, P t → Q t) :
    SFr Q E E' := fun t ht => h t (fun h' => ht (hPQ t h'))

theorem mul_self_nonpos_iff' (a : ℝ) : a * a ≤ 0 ↔ a = 0 :=
  ⟨fun h => mul_self_eq_zero.1 (le_antisymm h (mul_self_nonneg a)), fun h => by simp [h]⟩

theorem flatMap_single {α β : Type*} (l : List α) (f : α → β) :
    l.flatMap (fun a => [f a]) = l.map f := by
  induction l with
  | nil => rfl
  | cons a l ih => simp [ih]

theorem flatMap_filter_single {α β : Type*} (l : List α) (p : α → Prop) [DecidablePred p]
    (f : α → β) :
    l.flatMap (fun a => if p a then [f a] else []) = (l.filter fun a => decide (p a)).map f := by
  induction l with
  | nil => rfl
  | cons a l ih => by_cases h : p a <;> simp [h, ih]

theorem dotN_congr_left {D : ℕ} {r r' : ℕ → ℝ} (u : ℕ → ℝ) (h : ∀ l < D, r l = r' l) :
    dotN D r u = dotN D r' u := by
  unfold dotN
  exact Finset.sum_congr rfl fun l hl => by rw [h l (Finset.mem_range.1 hl)]

theorem mkRow_rEs {D b j : ℕ} (hj : j ≤ D) (bconst βe : Ex) (sc : ℕ → ℝ) (r r2 : Row) :
    mkRow ((rEs D b j bconst βe).map (Ex.eval sc r r2)) =
      rrow D j (cq D b sc) (βe.eval sc r r2) r (bconst.eval sc r r2) := by
  unfold rEs
  rw [map_eval_range, mkRow_range]
  funext l
  have hidx : ∀ l < D, idx j l < D + 1 := by intro l hl; unfold idx; split_ifs <;> omega
  have hj1 : j < D + 1 := by omega
  unfold rrow cq
  by_cases h1 : l < D
  · have h2 : l < D + 1 := by omega
    simp only [h1, h2, if_true, Ex.eval, hidx l h1, hj1]
  · by_cases h3 : l = D
    · subst h3
      simp only [lt_irrefl, if_false, lt_add_one, if_true, Ex.eval, hj1]
    · have h4 : ¬ l < D + 1 := by omega
      simp [h1, h3, h4]

theorem eval_eAct (D b : ℕ) (sc : ℕ → ℝ) (r r2 : Row) :
    (eAct D b).eval sc r r2 = gval (D + 1) r (xhq D b sc) - sc (iVv D b) := by
  simp only [eAct, eDotXh, Ex.eval, eval_exSum, gval, dotN, xhq]
  congr 2
  exact Finset.sum_congr rfl fun l hl => by simp [Finset.mem_range.1 hl]

section
variable {D : ℕ} {mmD : ℕ → OS} {szD wD CD : ℕ} (hmm : MMOKD D mmD szD wD CD) {inp : ℤ → ℝ}
include hmm

theorem mm_step (bb : ℕ) (E : Env) :
    ∃ E' c, LExec inp (mmD bb) E E' c ∧ c ≤ CD * ((E.ls bb).length + 1) ∧
      MMSpec D (E.ls bb) (E'.sc bb) (E'.sc (bb + 1)) (fun i => E'.sc (bb + 2 + i)) ∧
      ∀ t, (t < bb ∨ bb + szD ≤ t) → E'.sc t = E.sc t ∧ E'.ls t = E.ls t := by
  obtain ⟨E', c, h, hc, hs⟩ := hmm.spec bb inp E
  refine ⟨E', c, h, hc, hs, fun t ht => h.frame t fun hw => ?_⟩
  have := hmm.writes bb t hw; omega

end

theorem restrictP_run {inp : ℤ → ℝ} (D b j : ℕ) (hj : j ≤ D) (E : Env) :
    ∃ E' c, LExec inp (restrictP D b j) E E' c ∧ c = (E.ls b).length + 3 ∧ E'.sc = E.sc ∧
      E'.ls = Function.update E.ls (iSub D b)
        ((E.ls b).map fun r => rrow D j (cq D b E.sc) (E.sc (iQ D b + (D + 1))) r (r (D + 1))) := by
  have hb : b ≠ iSub D b := by unfold iSub; omega
  have h1 := LExec.clear (inp := inp) (L := iSub D b) (E := E)
  have h2 := LExec.scan (inp := inp) (Y := b) (Z := none)
    (body := .emit (iSub D b) (rEs D b j (.col (D + 1)) (.v (iQ D b + (D + 1)))))
    (E := ⟨E.sc, Function.update E.ls (iSub D b) []⟩)
  rw [scan_emit _ _ (iSub D b)
    (fun r => [rrow D j (cq D b E.sc) (E.sc (iQ D b + (D + 1))) r (r (D + 1))])
    (fun r st hst => by
      obtain ⟨sc, out, cur, r2⟩ := st
      simp only at hst; subst hst
      simp only [RS.run]
      rw [mkRow_rEs hj]; rfl)] at h2
  simp only [Function.update_of_ne hb, Function.update_self, Function.update_idem,
    List.nil_append, flatMap_single] at h2
  exact ⟨_, _, LExec.seq h1 (LExec.seq h2 LExec.skip), by omega, rfl, rfl⟩

theorem pfChain_run {inp : ℤ → ℝ} (D b : ℕ) (E : Env) :
    ∃ E' c, LExec inp (.ite (.v (iSub D b)) (.set (iPf D b) (.c 1))
      (.ite (.sub (.c 0) (.v (iSub D b + 1))) (.set (iPf D b) (.c 0)) (.set (iPf D b) (.c 1))))
      E E' c ∧ c ≤ 3 ∧ E'.ls = E.ls ∧ SFr (fun t => t = iPf D b) E E' ∧
      (E'.sc (iPf D b) ≤ 0 ↔ ¬ (E.sc (iSub D b) ≤ 0 ∨ E.sc (iSub D b + 1) < 0)) := by
  by_cases hf : E.sc (iSub D b) ≤ 0
  · refine ⟨_, _, LExec.iteT hf LExec.set, by norm_num, rfl, fun t ht => ?_, ?_⟩
    · simp [Function.update_of_ne ht]
    · simp [Ex.evalO, Ex.eval, hf]
  · by_cases hv : (Ex.sub (.c 0) (.v (iSub D b + 1))).evalO E.sc ≤ 0
    · refine ⟨_, _, LExec.iteF hf (LExec.iteT hv LExec.set), by norm_num, rfl, fun t ht => ?_, ?_⟩
      · simp [Function.update_of_ne ht]
      · simp only [Ex.evalO, Ex.eval] at hv
        simp [Ex.evalO, Ex.eval, hf]; linarith
    · refine ⟨_, _, LExec.iteF hf (LExec.iteF hv LExec.set), by norm_num, rfl, fun t ht => ?_, ?_⟩
      · simp [Function.update_of_ne ht]
      · simp only [Ex.evalO, Ex.eval] at hv
        have : E.sc (iSub D b + 1) < 0 := by linarith
        simp [Ex.evalO, Ex.eval, this]

end MegiddoLP.LL.MM


namespace MegiddoLP.LL.MM
open MegiddoLP.LL

section
variable {D : ℕ} {mmD : ℕ → OS} {szD wD CD : ℕ} (hmm : MMOKD D mmD szD wD CD) {inp : ℤ → ℝ}
include hmm

theorem dirP_run (b j : ℕ) (hj : j ≤ D) (s : ℝ) (E : Env) (hc : cq D b E.sc j ≠ 0) :
    ∃ E' c, LExec inp (dirP D mmD b j s) E E' c ∧
      c ≤ CD * ((E.ls b).length + 1) + (E.ls b).length + 8 ∧
      SFr (fun t => (iSub D b ≤ t ∧ t < iSub D b + szD) ∨ t = iPf D b) E E' ∧
      (∀ t, (t < iSub D b ∨ iSub D b + szD ≤ t) → E'.ls t = E.ls t) ∧
      (E'.sc (iPf D b) ≤ 0 ↔
        ¬ Plus (D + 1) (E.ls b) (cq D b E.sc) (xhq D b E.sc) (E.sc (iVv D b)) s) := by
  have hb : b ≠ iSub D b := by unfold iSub; omega
  have hsz : 0 < szD := by have := hmm.szge; omega
  have h1 := LExec.clear (inp := inp) (L := iSub D b) (E := E)
  have h2 := LExec.scan (inp := inp) (Y := b) (Z := none)
    (body := .ite (.mul (eAct D b) (eAct D b)) (.emit (iSub D b) (rEs D b j (.c 0) (.c s))) .skip)
    (E := ⟨E.sc, Function.update E.ls (iSub D b) []⟩)
  rw [scan_emit _ _ (iSub D b)
    (fun r => if gval (D + 1) r (xhq D b E.sc) = E.sc (iVv D b) then
      [rrow D j (cq D b E.sc) s r 0] else [])
    (fun r st hst => by
      obtain ⟨sc, out, cur, r2⟩ := st
      simp only at hst; subst hst
      show (if (eAct D b).eval E.sc r r2 * (eAct D b).eval E.sc r r2 ≤ 0 then _ else _) = _
      rw [eval_eAct]
      by_cases hp : gval (D + 1) r (xhq D b E.sc) = E.sc (iVv D b)
      · rw [if_pos (by rw [mul_self_nonpos_iff', sub_eq_zero]; exact hp), if_pos hp]
        simp only [RS.run]
        rw [mkRow_rEs hj]; rfl
      · rw [if_neg (by rw [mul_self_nonpos_iff', sub_eq_zero]; exact hp), if_neg hp]
        simp [RS.run])] at h2
  simp only [Function.update_of_ne hb, Function.update_self, Function.update_idem,
    List.nil_append, flatMap_filter_single] at h2
  set R := ((E.ls b).filter fun r => decide (gval (D + 1) r (xhq D b E.sc) = E.sc (iVv D b))).map
    fun r => rrow D j (cq D b E.sc) s r 0 with hR
  set E2 : Env := ⟨E.sc, Function.update E.ls (iSub D b) R⟩ with hE2
  have h2' : LExec inp _ _ E2 _ := h2
  obtain ⟨E3, c3, h3, hc3, hs3, hfr3⟩ := mm_step hmm (inp := inp) (iSub D b) E2
  have hE2s : E2.ls (iSub D b) = R := by simp [E2]
  rw [hE2s] at hc3 hs3
  have hdec := dir_decide hj hc (E.ls b) (xhq D b E.sc) (E.sc (iVv D b)) s hs3
  obtain ⟨E4, c4, h4, hc4, hls4, hfr4, hpf4⟩ := pfChain_run (inp := inp) D b E3
  have hRlen : R.length ≤ (E.ls b).length := by
    simp only [hR, List.length_map]; exact List.length_filter_le _ _
  have hc3' : c3 ≤ CD * ((E.ls b).length + 1) :=
    hc3.trans (Nat.mul_le_mul_left _ (by omega))
  refine ⟨E4, _, LExec.seq h1 (LExec.seq h2' (LExec.seq h3 (LExec.seq h4 LExec.skip))), ?_, ?_, ?_, ?_⟩
  · generalize CD * ((E.ls b).length + 1) = X at *
    omega
  · intro t ht
    have ht' : t < iSub D b ∨ iSub D b + szD ≤ t := by omega
    rw [hfr4 t (fun h => ht (Or.inr h)), (hfr3 t ht').1]
  · intro t ht
    rw [hls4, (hfr3 t ht).2]
    simp only [E2]
    rw [Function.update_of_ne (by omega)]
  · rw [hpf4, ← hdec]
end

end MegiddoLP.LL.MM


namespace MegiddoLP.LL.MM
open MegiddoLP.LL

section
variable {inp : ℤ → ℝ}

theorem sideP_run (D b : ℕ) (s : ℝ) (E : Env) :
    ∃ E' c, LExec inp (sideP D b s) E E' c ∧ c ≤ 4 ∧ E'.ls = E.ls ∧ E'.sc (iSg D b) = s ∧
      E'.sc (iTh D b) = min (E.sc (iTh D b)) (E.sc (iVv D b)) ∧
      SFr (fun t => t = iSg D b ∨ t = iTh D b) E E' := by
  have hne3 : iTh D b ≠ iSg D b := by unfold iSg iTh; omega
  have hne2 : iVv D b ≠ iSg D b := by unfold iVv iSg; omega
  set E1 : Env := ⟨Function.update E.sc (iSg D b) s, E.ls⟩ with hE1
  have h1 : LExec inp (.set (iSg D b) (.c s)) E E1 1 := LExec.set
  have hev : (Ex.sub (.v (iTh D b)) (.v (iVv D b))).evalO E1.sc = E.sc (iTh D b) - E.sc (iVv D b) := by
    simp only [Ex.evalO, Ex.eval, E1, Function.update_of_ne hne3, Function.update_of_ne hne2]
  by_cases hθ : (Ex.sub (.v (iTh D b)) (.v (iVv D b))).evalO E1.sc ≤ 0
  · have hθ' : E.sc (iTh D b) ≤ E.sc (iVv D b) := by rw [hev] at hθ; linarith
    refine ⟨E1, _, LExec.seq h1 (LExec.seq (LExec.iteT hθ LExec.skip) LExec.skip), by norm_num, rfl,
      by simp [E1], ?_, ?_⟩
    · simp [E1, Function.update_of_ne hne3, min_eq_left hθ']
    · intro t ht; simp [E1, Function.update_of_ne (fun h => ht (Or.inl h))]
  · have hθ' : E.sc (iVv D b) < E.sc (iTh D b) := by rw [hev] at hθ; linarith
    refine ⟨_, _, LExec.seq h1 (LExec.seq (LExec.iteF hθ LExec.set) LExec.skip), by norm_num, rfl,
      ?_, ?_, ?_⟩
    · simp [E1, Function.update_of_ne hne3.symm]
    · simp [Ex.evalO, Ex.eval, E1, Function.update_of_ne hne2, min_eq_right hθ'.le]
    · intro t ht
      simp [E1, Function.update_of_ne (fun h => ht (Or.inl h)),
        Function.update_of_ne (fun h => ht (Or.inr h))]

theorem unbP_run (D b : ℕ) (E : Env) :
    ∃ E' c, LExec inp (unbP D b) E E' c ∧ c ≤ 3 ∧ E'.ls = E.ls ∧ E'.sc (iDone D b) = 1 ∧
      E'.sc b = 0 := by
  have hne : iDone D b ≠ b := by unfold iDone; omega
  refine ⟨_, _, LExec.seq LExec.set (LExec.seq LExec.set LExec.skip), by norm_num, rfl, ?_, ?_⟩
  · simp [Function.update_of_ne hne, Ex.evalO, Ex.eval]
  · simp [Ex.evalO, Ex.eval]

theorem globP_run (D b : ℕ) (E : Env) :
    ∃ E' c, LExec inp (globP D b) E E' c ∧ c ≤ D + 6 ∧ E'.ls = E.ls ∧ E'.sc (iDone D b) = 1 ∧
      E'.sc b = 1 ∧ E'.sc (b + 1) = E.sc (iVv D b) ∧
      ∀ l < D + 1, E'.sc (b + 2 + l) = E.sc (iXh D b + l) := by
  set E1 : Env := ⟨Function.update E.sc (iDone D b) 1, E.ls⟩ with hE1
  set E2 : Env := ⟨Function.update E1.sc b 1, E1.ls⟩ with hE2
  set E3 : Env := ⟨Function.update E2.sc (b + 1) (E2.sc (iVv D b)), E2.ls⟩ with hE3
  have h1 : LExec inp (.set (iDone D b) (.c 1)) E E1 1 := LExec.set
  have h2 : LExec inp (.set b (.c 1)) E1 E2 1 := LExec.set
  have h3 : LExec inp (.set (b + 1) (.v (iVv D b))) E2 E3 1 := LExec.set
  have h4 := exec_setMany (inp := inp) (b + 2) (fun l => .v (iXh D b + l)) (D + 1)
    (fun l hl => by simp only [exRd]; unfold iXh; omega) E3
  refine ⟨_, _, LExec.seq h1 (LExec.seq h2 (LExec.seq h3 (LExec.seq h4 LExec.skip))),
    by omega, rfl, ?_, ?_, ?_, ?_⟩
  · have : ¬ (b + 2 ≤ iDone D b ∧ iDone D b < b + 2 + (D + 1)) := by unfold iDone; omega
    simp only [this, if_false, E3, E2, E1]
    rw [Function.update_of_ne (by unfold iDone; omega), Function.update_of_ne (by unfold iDone; omega)]
    simp
  · have : ¬ (b + 2 ≤ b ∧ b < b + 2 + (D + 1)) := by omega
    simp only [this, if_false, E3, E2, E1]
    rw [Function.update_of_ne (by omega)]
    simp
  · have : ¬ (b + 2 ≤ b + 1 ∧ b + 1 < b + 2 + (D + 1)) := by omega
    simp only [this, if_false, E3, E2, E1]
    simp only [Function.update_self]
    rw [Function.update_of_ne (by unfold iVv; omega), Function.update_of_ne (by unfold iVv iDone; omega)]
  · intro l hl
    have : b + 2 ≤ b + 2 + l ∧ b + 2 + l < b + 2 + (D + 1) := by omega
    simp only [this, and_self, if_true, Nat.add_sub_cancel_left, Ex.evalO, Ex.eval, E3, E2, E1]
    rw [Function.update_of_ne (by unfold iXh; omega), Function.update_of_ne (by unfold iXh; omega),
      Function.update_of_ne (by unfold iXh iDone; omega)]

theorem xh_run (D b j : ℕ) (hj : j ≤ D) (E : Env) :
    ∃ E' c, LExec inp (setMany (iXh D b) (xhE D b j) (D + 1)) E E' c ∧ c ≤ D + 2 ∧ E'.ls = E.ls ∧
      SFr (fun t => iXh D b ≤ t ∧ t < iXh D b + (D + 1)) E E' ∧
      ∀ l < D + 1, E'.sc (iXh D b + l) =
        emb D j (cq D b E.sc) (E.sc (iQ D b + (D + 1))) (subx D b E.sc) l := by
  have hidx : ∀ i < D, idx j i < D + 1 := by intro i hi; unfold idx; split_ifs <;> omega
  have h := exec_setMany (inp := inp) (iXh D b) (xhE D b j) (D + 1) (fun l hl => by
    unfold xhE
    split_ifs
    · simp only [exRd]; unfold iSub iXh; omega
    · refine ⟨⟨by simp only [exRd]; unfold iQ iXh; omega, rd_exSum _ _ fun i hi => ?_⟩,
        by simp only [exRd]; unfold iQ iXh; omega⟩
      have := hidx i hi
      exact ⟨by simp only [exRd]; unfold iQ iXh; omega, by simp only [exRd]; unfold iSub iXh; omega⟩
    · simp only [exRd]; unfold iSub iXh; omega) E
  refine ⟨_, _, h, le_refl _, rfl, fun t ht => by simp [ht], fun l hl => ?_⟩
  have hin : iXh D b ≤ iXh D b + l ∧ iXh D b + l < iXh D b + (D + 1) := by omega
  simp only [hin, and_self, if_true, Nat.add_sub_cancel_left]
  unfold xhE emb subx
  by_cases h1 : l < j
  · simp [h1, Ex.evalO, Ex.eval]
  by_cases h2 : l = j
  · subst h2
    simp only [h1, if_false, if_true, Ex.evalO, Ex.eval, eval_exSum]
    unfold cq
    simp only [show l < D + 1 by omega, if_true]
    congr 2
    exact Finset.sum_congr rfl fun i hi => by
      simp [hidx i (Finset.mem_range.1 hi)]
  · simp [h1, h2, Ex.evalO, Ex.eval]

end

def OPost (D b : ℕ) (G : List Row) (E E' : Env) : Prop :=
  OInv D b G E' ∧
  (E'.sc (iDone D b) = 0 → E'.sc (iTh D b) ≤ E.sc (iTh D b) ∧
    ((XS (D + 1) G (E.sc (iTh D b))).Nonempty → (XS (D + 1) G (E'.sc (iTh D b))).Nonempty) ∧
    (E'.sc (iSg D b) = 1 ∨ E'.sc (iSg D b) = -1) ∧
    ((∃ j < D + 1, E.sc (iQ D b + j) ≠ 0) → ∀ x ∈ XS (D + 1) G (E'.sc (iTh D b)),
      SignIs (dotN (D + 1) (fun j => E.sc (iQ D b + j)) x - E.sc (iQ D b + (D + 1)))
        (E'.sc (iSg D b))))

theorem OPost_congr {D b : ℕ} {G : List Row} {E E0 E' : Env} (hθ : E.sc (iTh D b) = E0.sc (iTh D b))
    (hq : ∀ l ≤ D + 1, E.sc (iQ D b + l) = E0.sc (iQ D b + l)) (h : OPost D b G E E') :
    OPost D b G E0 E' := by
  obtain ⟨h1, h2⟩ := h
  refine ⟨h1, fun hd => ?_⟩
  obtain ⟨a1, a2, a3, a4⟩ := h2 hd
  refine ⟨hθ ▸ a1, hθ ▸ a2, a3, fun ⟨j, hj, hqj⟩ x hx => ?_⟩
  have := a4 ⟨j, hj, by rw [hq j (by omega)]; exact hqj⟩ x hx
  rw [dotN_congr_left x (fun l hl => hq l (by omega)), hq (D + 1) le_rfl] at this
  exact this

theorem side_post {D b : ℕ} {G : List Row} {E E' : Env} {s v : ℝ} {xh : ℕ → ℝ}
    (hs : s = 1 ∨ s = -1) (hls : E'.ls b = G) (hd : E'.sc (iDone D b) = 0)
    (hσ : E'.sc (iSg D b) = s) (hθ : E'.sc (iTh D b) = min (E.sc (iTh D b)) v)
    (hxh : dotN (D + 1) (cq D b E.sc) xh = E.sc (iQ D b + (D + 1)))
    (hx : ∀ r ∈ G, gval (D + 1) r xh ≤ v)
    (hmin : ∀ y, dotN (D + 1) (cq D b E.sc) y = E.sc (iQ D b + (D + 1)) →
      ∃ r ∈ G, v ≤ gval (D + 1) r y)
    (hp : Plus (D + 1) G (cq D b E.sc) xh v s) : OPost D b G E E' := by
  obtain ⟨⟨y, hy⟩, htr⟩ := plus_truthful hx hxh hmin hs hp
  refine ⟨⟨hls, fun h => absurd hd h⟩, fun _ => ⟨by rw [hθ]; exact min_le_left _ _, ?_, by rw [hσ]; exact hs, ?_⟩⟩
  · rintro ⟨z, hz⟩
    rw [hθ]
    rcases le_total (E.sc (iTh D b)) v with h | h
    · rw [min_eq_left h]; exact ⟨z, hz⟩
    · rw [min_eq_right h]; exact ⟨y, hy⟩
  · intro _ x hx'
    have hlt : ∀ r ∈ G, gval (D + 1) r x < v := fun r hr =>
      lt_of_lt_of_le (hx' r hr) (by rw [hθ]; exact min_le_right _ _)
    have := htr x hlt
    rw [hσ, dotN_congr_left x (r' := cq D b E.sc) (fun l hl => by simp [cq, hl])]
    exact this

end MegiddoLP.LL.MM


namespace MegiddoLP.LL.MM
open MegiddoLP.LL

section
variable {D : ℕ} {mmD : ℕ → OS} {szD wD CD : ℕ} (hmm : MMOKD D mmD szD wD CD) {inp : ℤ → ℝ}
include hmm

theorem liftP_run (b j : ℕ) (hj : j ≤ D) (E : Env) (G : List Row) (hG : E.ls b = G)
    (hc : cq D b E.sc j ≠ 0) (hdone : E.sc (iDone D b) = 0)
    (hxH : dotN (D + 1) (cq D b E.sc)
      (emb D j (cq D b E.sc) (E.sc (iQ D b + (D + 1))) (subx D b E.sc)) = E.sc (iQ D b + (D + 1)))
    (hx : ∀ r ∈ G, gval (D + 1) r
      (emb D j (cq D b E.sc) (E.sc (iQ D b + (D + 1))) (subx D b E.sc)) ≤ E.sc (iSub D b + 1))
    (hmin : ∀ y, dotN (D + 1) (cq D b E.sc) y = E.sc (iQ D b + (D + 1)) →
      ∃ r ∈ G, E.sc (iSub D b + 1) ≤ gval (D + 1) r y) :
    ∃ E' c, LExec inp (liftP D mmD b j) E E' c ∧
      c ≤ 2 * (CD * (G.length + 1)) + 2 * G.length + 2 * D + 40 ∧ OPost D b G E E' := by
  set c := cq D b E.sc with hcdef
  set β := E.sc (iQ D b + (D + 1)) with hβ
  set v := E.sc (iSub D b + 1) with hv
  set e := emb D j c β (subx D b E.sc) with he
  have hsz : 0 < szD := by have := hmm.szge; omega
  obtain ⟨E1, c1, h1, hc1, hls1, hfr1, hval1⟩ := xh_run (inp := inp) D b j hj E
  set E2 : Env := ⟨Function.update E1.sc (iVv D b) (E1.sc (iSub D b + 1)), E1.ls⟩ with hE2
  have h2 : LExec inp (.set (iVv D b) (.v (iSub D b + 1))) E1 E2 1 := LExec.set
  have hfr2 : ∀ t, ¬ (iXh D b ≤ t ∧ t < iXh D b + (D + 1)) → t ≠ iVv D b → E2.sc t = E.sc t := by
    intro t h1 h2
    simp only [E2]; rw [Function.update_of_ne h2, hfr1 t h1]
  have hcq2 : cq D b E2.sc = c := by
    funext l; simp only [cq, hcdef]; split_ifs with hl
    · exact hfr2 _ (by unfold iXh iQ; omega) (by unfold iVv iQ; omega)
    · rfl
  have hβ2 : E2.sc (iQ D b + (D + 1)) = β := hfr2 _ (by unfold iXh iQ; omega) (by unfold iVv iQ; omega)
  have hv2 : E2.sc (iVv D b) = v := by
    simp only [E2, Function.update_self]
    exact hfr1 _ (by unfold iXh iSub; omega)
  have hxh2 : ∀ l < D + 1, xhq D b E2.sc l = e l := by
    intro l hl
    simp only [xhq, hl, if_true, E2]
    rw [Function.update_of_ne (by unfold iXh iVv; omega), hval1 l hl]
  have hls2 : E2.ls b = G := by simp [E2, hls1, hG]
  have hd2 : E2.sc (iDone D b) = 0 := by
    rw [hfr2 _ (by unfold iXh iDone; omega) (by unfold iVv iDone; omega)]; exact hdone
  have hθ2 : E2.sc (iTh D b) = E.sc (iTh D b) :=
    hfr2 _ (by unfold iXh iTh; omega) (by unfold iVv iTh; omega)
  set xh := xhq D b E2.sc with hxhdef
  have hxh : dotN (D + 1) c xh = β := by rw [dotN_congr c hxh2]; exact hxH
  have hx' : ∀ r ∈ G, gval (D + 1) r xh ≤ v := fun r hr => by rw [gval_congr r hxh2]; exact hx r hr

  obtain ⟨E3, c3, h3, hc3, hfr3, hls3, hpf3⟩ := dirP_run hmm (inp := inp) b j hj 1 E2 (by rw [hcq2]; exact hc)
  rw [hls2, hcq2, hv2] at hpf3
  rw [hls2] at hc3
  have hR : ∀ t, ¬ ((iSub D b ≤ t ∧ t < iSub D b + szD) ∨ t = iPf D b) → t < iSub D b → True :=
    fun _ _ _ => trivial
  have k3 : ∀ t, t < iSub D b → t ≠ iPf D b → E3.sc t = E2.sc t := fun t h1 h2 =>
    hfr3 t (by omega)
  have hls3b : E3.ls b = G := by rw [hls3 b (by unfold iSub; omega), hls2]
  have hcq3 : cq D b E3.sc = c := by
    rw [← hcq2]; funext l; simp only [cq]; split_ifs with hl
    · exact k3 _ (by unfold iQ iSub; omega) (by unfold iQ iPf; omega)
    · rfl
  have hxh3 : xhq D b E3.sc = xh := by
    funext l; simp only [xhq, hxhdef]; split_ifs with hl
    · exact k3 _ (by unfold iXh iSub; omega) (by unfold iXh iPf; omega)
    · rfl
  have hv3 : E3.sc (iVv D b) = v := by
    rw [k3 _ (by unfold iVv iSub; omega) (by unfold iVv iPf; omega), hv2]
  have hd3 : E3.sc (iDone D b) = 0 := by
    rw [k3 _ (by unfold iDone iSub; omega) (by unfold iDone iPf; omega), hd2]
  have hθ3 : E3.sc (iTh D b) = E.sc (iTh D b) := by
    rw [k3 _ (by unfold iTh iSub; omega) (by unfold iTh iPf; omega), hθ2]
  by_cases hpf : E3.sc (iPf D b) ≤ 0
  · have hnp : ¬ Plus (D + 1) G c xh v 1 := hpf3.1 hpf
    obtain ⟨E4, c4, h4, hc4, hfr4, hls4, hpf4⟩ :=
      dirP_run hmm (inp := inp) b j hj (-1) E3 (by rw [hcq3]; exact hc)
    rw [hls3b, hcq3, hv3, hxh3] at hpf4
    rw [hls3b] at hc4
    have k4 : ∀ t, t < iSub D b → t ≠ iPf D b → E4.sc t = E3.sc t := fun t h1 h2 =>
      hfr4 t (by omega)
    have hls4b : E4.ls b = G := by rw [hls4 b (by unfold iSub; omega), hls3b]
    have hv4 : E4.sc (iVv D b) = v := by
      rw [k4 _ (by unfold iVv iSub; omega) (by unfold iVv iPf; omega), hv3]
    have hd4 : E4.sc (iDone D b) = 0 := by
      rw [k4 _ (by unfold iDone iSub; omega) (by unfold iDone iPf; omega), hd3]
    have hθ4 : E4.sc (iTh D b) = E.sc (iTh D b) := by
      rw [k4 _ (by unfold iTh iSub; omega) (by unfold iTh iPf; omega), hθ3]
    by_cases hpf' : E4.sc (iPf D b) ≤ 0
    · have hnm : ¬ Plus (D + 1) G c xh v (-1) := hpf4.1 hpf'
      obtain ⟨E5, c5, h5, hc5, hls5, hd5, hb5, hb15, hx5⟩ := globP_run (inp := inp) D b E4
      refine ⟨E5, _, LExec.seq h1 (LExec.seq h2 (LExec.seq h3 (LExec.seq
        (LExec.iteT hpf (LExec.seq h4 (LExec.seq (LExec.iteT hpf' h5) LExec.skip))) LExec.skip))),
        ?_, ⟨by rw [hls5, hls4b], fun _ => ?_⟩, fun h => absurd h (by rw [hd5]; norm_num)⟩
      · omega
      · have hmm1 : MMSpec (D + 1) G 1 v xh :=
          Or.inr ⟨one_pos, hx', no_plus_min hxh hmin hx' hnp hnm⟩
        rw [hb5, hb15, hv4]
        refine mmspec_congr_x hmm1 fun l hl => ?_
        rw [hx5 l hl, k4 _ (by unfold iXh iSub; omega) (by unfold iXh iPf; omega), ← hxh3]
        simp [xhq, hl]
    · have hpm : Plus (D + 1) G c xh v (-1) := by
        by_contra hn; exact hpf' (hpf4.2 hn)
      obtain ⟨E5, c5, h5, hc5, hls5, hσ5, hθ5, hfr5⟩ := sideP_run (inp := inp) D b (-1) E4
      refine ⟨E5, _, LExec.seq h1 (LExec.seq h2 (LExec.seq h3 (LExec.seq
        (LExec.iteT hpf (LExec.seq h4 (LExec.seq (LExec.iteF hpf' h5) LExec.skip))) LExec.skip))),
        ?_, ?_⟩
      · omega
      · refine side_post (Or.inr rfl) (by rw [hls5, hls4b]) ?_ hσ5 (by rw [hθ5, hθ4, hv4]) hxh hx'
          hmin hpm
        rw [hfr5 _ (by unfold iDone iSg iTh; omega), hd4]
  · have hpp : Plus (D + 1) G c xh v 1 := by
      by_contra hn; exact hpf (hpf3.2 hn)
    obtain ⟨E5, c5, h5, hc5, hls5, hσ5, hθ5, hfr5⟩ := sideP_run (inp := inp) D b 1 E3
    refine ⟨E5, _, LExec.seq h1 (LExec.seq h2 (LExec.seq h3 (LExec.seq
      (LExec.iteF hpf h5) LExec.skip))), ?_, ?_⟩
    · omega
    · refine side_post (Or.inl rfl) (by rw [hls5, hls3b]) ?_ hσ5 (by rw [hθ5, hθ3, hv3]) hxh hx'
        hmin hpp
      rw [hfr5 _ (by unfold iDone iSg iTh; omega), hd3]

end

end MegiddoLP.LL.MM


namespace MegiddoLP.LL.MM
open MegiddoLP.LL

section
variable {D : ℕ} {mmD : ℕ → OS} {szD wD CD : ℕ} (hmm : MMOKD D mmD szD wD CD) {inp : ℤ → ℝ}
include hmm

theorem obody_run (b j : ℕ) (hj : j ≤ D) (E : Env) (G : List Row) (hG : E.ls b = G)
    (hc : cq D b E.sc j ≠ 0) (hdone : E.sc (iDone D b) = 0) :
    ∃ E' c, LExec inp (obody D mmD b j) E E' c ∧
      c ≤ 3 * (CD * (G.length + 1)) + 3 * G.length + 2 * D + 50 ∧ OPost D b G E E' := by
  have hsz : 0 < szD := by have := hmm.szge; omega
  obtain ⟨E1, c1, h1, hc1, hsc1, hls1⟩ := restrictP_run (inp := inp) D b j hj E
  rw [hG] at hc1
  obtain ⟨E2, c2, h2, hc2, hs2, hfr2⟩ := mm_step hmm (inp := inp) (iSub D b) E1
  have hl1 : E1.ls (iSub D b) = G.map fun r =>
      rrow D j (cq D b E.sc) (E.sc (iQ D b + (D + 1))) r (r (D + 1)) := by
    rw [hls1, Function.update_self, hG]
  rw [hl1, List.length_map] at hc2
  rw [hl1] at hs2
  have hrs := restrict_spec hj hc G (fun r => r (D + 1)) hs2
  have k2 : ∀ t, t < iSub D b → E2.sc t = E.sc t := fun t ht => by
    rw [(hfr2 t (Or.inl ht)).1, hsc1]
  have hls2b : E2.ls b = G := by
    rw [(hfr2 b (Or.inl (by unfold iSub; omega))).2, hls1, Function.update_of_ne (by unfold iSub; omega), hG]
  by_cases hf : E2.sc (iSub D b) ≤ 0
  · obtain ⟨E3, c3, h3, hc3, hls3, hd3, hb3⟩ := unbP_run (inp := inp) D b E2
    refine ⟨E3, _, LExec.seq h1 (LExec.seq h2 (LExec.seq (LExec.iteT hf h3) LExec.skip)), ?_,
      ⟨by rw [hls3, hls2b], fun _ => ?_⟩, fun h => absurd h (by rw [hd3]; norm_num)⟩
    · omega
    · rcases hrs with ⟨_, hu⟩ | ⟨hpos, _⟩
      · refine Or.inl ⟨by rw [hb3], fun M => ?_⟩
        obtain ⟨y, _, hy⟩ := hu M
        exact ⟨y, hy⟩
      · exact absurd hf (not_le.2 hpos)
  · rcases hrs with ⟨hf', _⟩ | ⟨_, hxH, hx, hmin⟩
    · exact absurd hf' hf
    have hcq2 : cq D b E2.sc = cq D b E.sc := by
      funext l; simp only [cq]; split_ifs with hl
      · exact k2 _ (by unfold iQ iSub; omega)
      · rfl
    have hβ2 : E2.sc (iQ D b + (D + 1)) = E.sc (iQ D b + (D + 1)) := k2 _ (by unfold iQ iSub; omega)
    have hd2 : E2.sc (iDone D b) = 0 := by rw [k2 _ (by unfold iDone iSub; omega), hdone]
    obtain ⟨E3, c3, h3, hc3, hpost⟩ := liftP_run hmm (inp := inp) b j hj E2 G hls2b
      (by rw [hcq2]; exact hc) hd2 (by rw [hcq2, hβ2]; exact hxH)
      (by rw [hcq2, hβ2]; exact hx) (by rw [hcq2, hβ2]; exact hmin)
    refine ⟨E3, _, LExec.seq h1 (LExec.seq h2 (LExec.seq (LExec.iteF hf h3) LExec.skip)), ?_,
      OPost_congr (k2 _ (by unfold iTh iSub; omega)) (fun l hl => k2 _ (by unfold iQ iSub; omega))
        hpost⟩
    omega

theorem casc_run (b : ℕ) (E : Env) (G : List Row) (hG : E.ls b = G)
    (hdone : E.sc (iDone D b) = 0) : ∀ m k, k + m = D + 1 → (∀ i < k, E.sc (iQ D b + i) = 0) →
    ∃ E' c, LExec inp (casc D mmD b (List.range' k m)) E E' c ∧
      c ≤ 3 * (CD * (G.length + 1)) + 3 * G.length + 2 * D + 50 + m + 1 ∧ OPost D b G E E' := by
  intro m
  induction m with
  | zero =>
    intro k hk hz
    have hne1 : iDone D b ≠ iSg D b := by unfold iDone iSg; omega
    have hne2 : iTh D b ≠ iSg D b := by unfold iTh iSg; omega
    refine ⟨_, _, LExec.set, by omega, ⟨hG, fun h => absurd ?_ h⟩, fun _ => ⟨?_, ?_, ?_, ?_⟩⟩
    · simp [Function.update_of_ne hne1, hdone]
    · simp [Function.update_of_ne hne2]
    · simp [Function.update_of_ne hne2]
    · simp [Ex.evalO, Ex.eval]
    · rintro ⟨j, hj, hq⟩; exact absurd (hz j (by omega)) hq
  | succ m ih =>
    intro k hk hz
    rw [List.range'_succ]
    by_cases hq : (Ex.mul (.v (iQ D b + k)) (.v (iQ D b + k))).evalO E.sc ≤ 0
    · have hq0 : E.sc (iQ D b + k) = 0 := (mul_self_nonpos_iff' _).1 hq
      obtain ⟨E', c, h, hc, hp⟩ := ih (k + 1) (by omega) (fun i hi => by
        rcases Nat.lt_succ_iff_lt_or_eq.1 hi with hi | rfl
        · exact hz i hi
        · exact hq0)
      exact ⟨E', _, LExec.iteT hq h, by omega, hp⟩
    · have hq0 : E.sc (iQ D b + k) ≠ 0 := fun h => hq ((mul_self_nonpos_iff' _).2 h)
      obtain ⟨E', c, h, hc, hp⟩ := obody_run hmm (inp := inp) b k (by omega) E G hG
        (by simp only [cq, show k < D + 1 by omega, if_true]; exact hq0) hdone
      exact ⟨E', _, LExec.iteF hq h, by omega, hp⟩

end

theorem orc_ok {D : ℕ} {mmD : ℕ → OS} {szD wD CD : ℕ} (hmm : MMOKD D mmD szD wD CD) (b : ℕ)
    (inp : ℤ → ℝ) (G : List Row) :
    OracleOK inp (orc D mmD b) (D + 1) (iQ D b) (iSg D b) (iDone D b) (iTh D b) (OInv D b G)
      (XS (D + 1) G) (Ko D CD G.length) := by
  refine ⟨fun θ θ' h x hx r hr => lt_of_lt_of_le (hx r hr) h, fun E hE => ?_⟩
  obtain ⟨hG, hdn⟩ := hE
  by_cases hd : (Ex.mul (.v (iDone D b)) (.v (iDone D b))).evalO E.sc ≤ 0
  · have hdone : E.sc (iDone D b) = 0 := (mul_self_nonpos_iff' _).1 hd
    obtain ⟨E', c, h, hc, hpost⟩ := casc_run hmm (inp := inp) b E G hG hdone (D + 1) 0 (by omega)
      (fun i hi => absurd hi (Nat.not_lt_zero _))
    rw [← List.range_eq_range'] at h
    refine ⟨E', c + 1, LExec.iteT hd h, ?_, hpost.1, fun h => absurd hdone h, hpost.2⟩
    have h1 : 3 * (CD * (G.length + 1)) + 3 * G.length + 2 * D + 50 + (D + 1) + 1 + 1 ≤
        Ko D CD G.length := by
      unfold Ko; nlinarith [Nat.zero_le (D * G.length)]
    omega
  · have hne : E.sc (iDone D b) ≠ 0 := fun h0 => hd ((mul_self_nonpos_iff' _).2 h0)
    refine ⟨E, _, LExec.iteF hd LExec.skip, ?_, ⟨hG, hdn⟩, id, fun h => absurd h hne⟩
    unfold Ko; nlinarith

end MegiddoLP.LL.MM


namespace MegiddoLP.LL.MM
open MegiddoLP.LL

def tailP (D b : ℕ) : OS :=
  sq [.ite (.mul (.v (iDone D b)) (.v (iDone D b)))
      (sq [.scan (iHo D b) none (keepBody D b), copyP D b]) .skip,
    cntP b (iCnt D b), goP D b]

theorem tail_run {inp : ℤ → ℝ} (D b : ℕ) (E5 : Env) : ∃ E8 c, LExec inp (tailP D b) E5 E8 c ∧
    (E5.sc (iDone D b) ≠ 0 → c ≤ (E5.ls b).length + 10 ∧ E8.ls = E5.ls) ∧
    (E5.sc (iDone D b) = 0 →
      c ≤ (E5.ls (iHo D b)).length +
        2 * (E5.ls (iK D b) ++ (E5.ls (iHo D b)).flatMap (keepOut D)).length + 15 ∧
      E8.ls b = (E5.ls (iK D b) ++ (E5.ls (iHo D b)).flatMap (keepOut D)).map (trunc (D + 2))) ∧
    E8.sc (iCnt D b) = ((E8.ls b).length : ℝ) ∧
    E8.sc (iGo D b) = (if E8.sc (iDone D b) = 0 then ((E8.ls b).length : ℝ) - 1 else 0) ∧
    (∀ s, s ≠ iCnt D b → s ≠ iGo D b → E8.sc s = E5.sc s) := by
  have hbK : b ≠ iK D b := by unfold iK; omega
  have hcg : iCnt D b ≠ iGo D b := by unfold iCnt iGo; omega
  have hdc : iDone D b ≠ iCnt D b := by unfold iDone iCnt; omega
  have hdg : iDone D b ≠ iGo D b := by unfold iDone iGo; omega

  have fin : ∀ (E6 : Env) (c6 : ℕ), LExec inp (.ite (.mul (.v (iDone D b)) (.v (iDone D b)))
      (sq [.scan (iHo D b) none (keepBody D b), copyP D b]) .skip) E5 E6 c6 →
      E6.sc = E5.sc → ∃ E8 c, LExec inp (tailP D b) E5 E8 c ∧ c ≤ c6 + (E6.ls b).length + 8 ∧
        E8.ls = E6.ls ∧ E8.sc (iCnt D b) = ((E8.ls b).length : ℝ) ∧
        E8.sc (iGo D b) = (if E8.sc (iDone D b) = 0 then ((E8.ls b).length : ℝ) - 1 else 0) ∧
        (∀ s, s ≠ iCnt D b → s ≠ iGo D b → E8.sc s = E5.sc s) := by
    intro E6 c6 h6 hsc
    have h7 := cntP_run (inp := inp) b (iCnt D b) E6
    set E7 : Env := ⟨Function.update E6.sc (iCnt D b) ((E6.ls b).length : ℝ), E6.ls⟩
    obtain ⟨cg, hcg4, h8⟩ := goP_run (inp := inp) D b E7
    refine ⟨_, _, LExec.seq h6 (LExec.seq h7 (LExec.seq h8 LExec.skip)), by omega, rfl, ?_, ?_, ?_⟩
    · simp only [Function.update_of_ne hcg, E7, Function.update_self]
    · simp only [Function.update_self, Function.update_of_ne hdg, E7, Function.update_of_ne hdc,
        Function.update_of_ne hcg]
    · intro s h1 h2
      simp only [Function.update_of_ne h2, E7, Function.update_of_ne h1, hsc]
  by_cases hd : E5.sc (iDone D b) = 0
  · have hev : (Ex.mul (.v (iDone D b)) (.v (iDone D b))).evalO E5.sc ≤ 0 := by
      simp [Ex.evalO, Ex.eval, hd]
    have hk := keep_run (inp := inp) D b E5
    set E6 : Env := ⟨E5.sc, Function.update E5.ls (iK D b)
      (E5.ls (iK D b) ++ (E5.ls (iHo D b)).flatMap (keepOut D))⟩
    have hc := copyP_run (inp := inp) D b E6 hbK
    have h6 := LExec.iteT (b := .skip) hev (LExec.seq hk (LExec.seq hc LExec.skip))
    obtain ⟨E8, c, hE, hc8, hls, h1, h2, h3⟩ := fin _ _ h6 rfl
    have hK6 : E6.ls (iK D b) = E5.ls (iK D b) ++ (E5.ls (iHo D b)).flatMap (keepOut D) := by
      simp [E6]
    refine ⟨E8, c, hE, fun h => absurd hd h, fun _ => ⟨?_, ?_⟩, h1, h2, h3⟩
    · simp only [hK6, Function.update_self, List.length_map] at hc8; omega
    · rw [hls]; simp only [Function.update_self, hK6]
  · have hev : ¬ (Ex.mul (.v (iDone D b)) (.v (iDone D b))).evalO E5.sc ≤ 0 := by
      simp only [Ex.evalO, Ex.eval]; exact not_le.2 (mul_self_pos.2 hd)
    have h6 := LExec.iteF (a := sq [.scan (iHo D b) none (keepBody D b), copyP D b]) hev
      (LExec.skip (inp := inp) (E := E5))
    obtain ⟨E8, c, hE, hc8, hls, h1, h2, h3⟩ := fin _ _ h6 rfl
    exact ⟨E8, c, hE, fun _ => ⟨by omega, hls⟩, fun h => absurd h hd, h1, h2, h3⟩

theorem mds_call {D : ℕ} {mmD : ℕ → OS} {szD wD CD : ℕ} (hmm : MMOKD D mmD szD wD CD)
    {mds : ℕ → ℕ → ℕ → ℕ → ℕ → List (ℕ × ℕ) → OS → ℕ → ℕ → ℕ → ℕ → ℕ → OS}
    {szM wM CM AM : ℕ → ℕ → ℕ} (hmds : MDSOK mds szM wM CM AM) (b : ℕ) (inp : ℤ → ℝ)
    (G : List Row) (E4 : Env) (hG : E4.ls b = G) (hd : E4.sc (iDone D b) = 0)
    (hnd : ∀ r ∈ E4.ls (iH D b), ∃ j < D + 1, r j ≠ 0) :
    ∃ E5 c, LExec inp (mdsP D mmD szD b mds) E4 E5 c ∧
      c ≤ CM (D + 1) (2 * D + 4) * ((E4.ls (iH D b)).length + 1) +
        AM (D + 1) (2 * D + 4) * Ko D CD G.length ∧
      OInv D b G E5 ∧
      (∀ s, ¬ (iMds D szD b ≤ s ∧ s < iMds D szD b + szM (D + 1) (2 * D + 4)) → s ≠ iHo D b →
        ¬ (iQ D b ≤ s ∧ s ≤ iQ D b + (D + 1)) → ¬ OW D szD b s →
        E5.sc s = E4.sc s ∧ E5.ls s = E4.ls s) ∧
      (E5.sc (iDone D b) = 0 → E5.sc (iTh D b) ≤ E4.sc (iTh D b) ∧
        ((XS (D + 1) G (E4.sc (iTh D b))).Nonempty → (XS (D + 1) G (E5.sc (iTh D b))).Nonempty) ∧
        MDSOut (D + 1) (2 * D + 4) (D + 1) (liftAll [] E4.sc) (XS (D + 1) G (E5.sc (iTh D b)))
          (E4.ls (iH D b)) (E5.ls (iHo D b))) := by
  have hsz : 0 < szD := by have := hmm.szge; omega
  have hspec := hmds.spec (D + 1) (2 * D + 4) (iMds D szD b) (iH D b) (iHo D b) [] (orc D mmD b)
    (iQ D b) (iSg D b) (iDone D b) (iTh D b) (D + 1) inp (OInv D b G) (XS (D + 1) G)
    (Ko D CD G.length) (by omega) (by simp)
    (by unfold iH iMds; omega) (by unfold iHo iMds; omega) (by unfold iQ iMds; omega)
    (by unfold iSg iMds; omega) (by unfold iDone iMds; omega) (by unfold iTh iMds; omega)
    (by simp) (by unfold iH iHo; omega)
    (by intro s hs; unfold iQ iH iHo iSg iDone iTh at *; simp; omega)
    (by unfold iHo iSg; omega) (by unfold iHo iDone; omega) (by unfold iHo iTh; omega) (by simp)
    (by
      intro s hs
      have := orc_writes b hmm.writes hsz s hs
      unfold OW iDone iTh iSg iXh iVv iPf iSub at this
      unfold iMds iH iHo iQ
      simp only [List.not_mem_nil, false_imp_iff, implies_true, true_and, and_true]
      omega)
    (orc_ok hmm b inp G)
    (by
      intro E E' hI hag
      have hag' : ∀ s, s < iQ D b → E'.sc s = E.sc s ∧ E'.ls s = E.ls s := by
        intro s hs; apply hag; unfold iQ iMds iHo at *; omega
      obtain ⟨h1, h2⟩ := hI
      refine ⟨by rw [(hag' b (by unfold iQ; omega)).2, h1], fun hdn => ?_⟩
      have e1 := (hag' (iDone D b) (by unfold iQ iDone; omega)).1
      rw [e1] at hdn
      have h := h2 hdn
      rw [← (hag' b (by unfold iQ; omega)).1, ← (hag' (b + 1) (by unfold iQ; omega)).1] at h
      exact mmspec_congr_x h fun l hl => ((hag' (b + 2 + l) (by unfold iQ; omega)).1).symm)
    E4 ⟨hG, fun h => absurd hd h⟩ hnd (by simp)
  obtain ⟨E5, c, hex, hc, hI, -, hout⟩ := hspec
  refine ⟨E5, c, hex, hc, hI, ?_, hout⟩
  intro s h1 h2 h3 h4
  apply LExec.frame hex
  intro hw
  rcases hmds.writes _ _ _ _ _ _ _ _ _ _ _ _ s hw with h | h | h | h
  · exact h1 h
  · exact h2 h
  · exact h3 h
  · exact h4 (orc_writes b hmm.writes hsz s h)

end MegiddoLP.LL.MM


namespace MegiddoLP.LL.MM
open MegiddoLP.LL

def Rc (D CD CMn AMn : ℕ) : ℕ := CMn + AMn * (3 * CD + 4 * D + 100) + 40

theorem round_comb (D : ℕ) (G H Ho Kp : List Row) (Xs : Set (ℕ → ℝ))
    (hKp : Kp = (pairF D G).1) (hH : H = (pairF D G).2)
    (hperm : (Ho.map (trunc (3 * D + 6))).Perm (H.map (trunc (3 * D + 6))))
    (hsig : ∀ o ∈ Ho, o (3 * D + 6) ≠ 0 → (o (3 * D + 6) = 1 ∨ o (3 * D + 6) = -1) ∧
      ∀ x ∈ Xs, SignIs (dotN (D + 1) (trunc (D + 1) o) x - o (D + 1)) (o (3 * D + 6)))
    (hBc : Bc (D + 1) * (H.length : ℝ) ≤
      ((Ho.filter fun o => decide (o (3 * D + 6) ≠ 0)).length : ℝ))
    (hne : H ≠ [] → ∃ o ∈ Ho, o (3 * D + 6) ≠ 0) (hn : 2 ≤ G.length) :
    let G' := (Kp ++ (G.drop (G.length - G.length % 2)).map (trunc (D + 2)) ++
      Ho.flatMap (keepOut D)).map (trunc (D + 2))
    (∀ r' ∈ G', ∃ r ∈ G, ∀ y, gval (D + 1) r' y = gval (D + 1) r y) ∧
    (∀ y ∈ Xs, ∀ r ∈ G, ∃ r' ∈ G', gval (D + 1) r y ≤ gval (D + 1) r' y) ∧
    G'.length < G.length ∧
    Bc (D + 1) * ((G.length / 2 : ℕ) : ℝ) + (G'.length : ℝ) ≤ (G.length : ℝ) ∧
    Ho.length = H.length := by
  intro G'
  have gt : ∀ k : Row, ∀ y, gval (D + 1) (trunc (D + 2) k) y = gval (D + 1) k y :=
    fun k y => gval_trunc (D + 1) k y
  have hHrows := pairF_H D G
  rw [← hH] at hHrows
  have hlenHo : Ho.length = H.length := by simpa using hperm.length_eq
  refine ⟨?_, ?_, ?_, ?_, hlenHo⟩
  · intro r' hr'
    obtain ⟨k, hk, rfl⟩ := List.mem_map.1 hr'
    simp only [List.mem_append] at hk
    rcases hk with (hk | hk) | hk
    · rw [hKp] at hk
      obtain ⟨r, hr, he⟩ := pairF_K D G k hk
      exact ⟨r, hr, fun y => by rw [gt, he]⟩
    · obtain ⟨r, hr, rfl⟩ := List.mem_map.1 hk
      exact ⟨r, List.mem_of_mem_drop hr, fun y => by rw [gt, gt]⟩
    · obtain ⟨r, hr, he⟩ := keep_rows hperm hHrows k hk
      exact ⟨r, hr, fun y => by rw [gt, he]⟩
  · intro y hy r hr
    rcases pairF_cover D G r hr with ⟨k, hk, hle⟩ | ⟨p, q, hm, hpq⟩ | hd
    · refine ⟨trunc (D + 2) k, List.mem_map.2 ⟨k, ?_, rfl⟩, by rw [gt]; exact hle y⟩
      simp [hKp, hk]
    · rw [← hH] at hm
      obtain ⟨k, hk, hle⟩ := keep_dom hperm hsig hm hy r hpq
      exact ⟨trunc (D + 2) k, List.mem_map.2 ⟨k, by simp [hk], rfl⟩, by rw [gt]; exact hle⟩
    · refine ⟨trunc (D + 2) (trunc (D + 2) r), List.mem_map.2 ⟨trunc (D + 2) r, ?_, rfl⟩,
        by rw [gt, gt]⟩
      simp only [List.mem_append, List.mem_map]
      exact Or.inl (Or.inr ⟨r, hd, rfl⟩)
  all_goals
    have hl := pairF_len D G
    rw [← hKp, ← hH] at hl
    have hk := keepOut_len D Ho
    set S := (Ho.filter fun o => decide (o (3 * D + 6) ≠ 0)).length with hS
    have hG' : G'.length + Kp.length + S = G.length := by
      simp only [G', List.length_map, List.length_append, List.length_drop]
      have := Nat.mod_le G.length 2
      omega
  · have : 1 ≤ Kp.length + S := by
      by_cases hH0 : H = []
      · rw [hH0] at hl; simp at hl; omega
      · obtain ⟨o, ho, hos⟩ := hne hH0
        have : 0 < S := List.length_pos_of_mem (List.mem_filter.2 ⟨ho, by simpa using hos⟩)
        omega
    omega
  · have hdiv : G.length / 2 = Kp.length + H.length := by omega
    rw [hdiv]
    have hc : ((G'.length : ℕ) : ℝ) + Kp.length + S = G.length := by exact_mod_cast hG'
    obtain ⟨hb0, hb1⟩ := Bc_bounds (D + 1)
    have hK0 : (0 : ℝ) ≤ Kp.length := by positivity
    have : Bc (D + 1) * Kp.length ≤ Kp.length := by nlinarith
    push_cast
    nlinarith

theorem round_run {D : ℕ} {mmD : ℕ → OS} {szD wD CD : ℕ} (hmm : MMOKD D mmD szD wD CD)
    {mds : ℕ → ℕ → ℕ → ℕ → ℕ → List (ℕ × ℕ) → OS → ℕ → ℕ → ℕ → ℕ → ℕ → OS}
    {szM wM CM AM : ℕ → ℕ → ℕ} (hmds : MDSOK mds szM wM CM AM) (b : ℕ) (inp : ℤ → ℝ) (E : Env)
    (hdone : E.sc (iDone D b) = 0) (hn : 2 ≤ (E.ls b).length) :
    ∃ E' c, LExec inp (roundP D mmD szD b mds) E E' c ∧
      c ≤ Rc D CD (CM (D + 1) (2 * D + 4)) (AM (D + 1) (2 * D + 4)) * ((E.ls b).length + 1) ∧
      E'.sc (iCnt D b) = ((E'.ls b).length : ℝ) ∧
      E'.sc (iGo D b) = (if E'.sc (iDone D b) = 0 then ((E'.ls b).length : ℝ) - 1 else 0) ∧
      (E'.sc (iDone D b) ≠ 0 →
        MMSpec (D + 1) (E.ls b) (E'.sc b) (E'.sc (b + 1)) (fun l => E'.sc (b + 2 + l))) ∧
      (E'.sc (iDone D b) = 0 →
        (∀ fin val (x : ℕ → ℝ), MMSpec (D + 1) (E'.ls b) fin val x →
          MMSpec (D + 1) (E.ls b) fin val x) ∧
        (E'.ls b).length < (E.ls b).length ∧
        Bc (D + 1) * (((E.ls b).length / 2 : ℕ) : ℝ) + ((E'.ls b).length : ℝ) ≤
          ((E.ls b).length : ℝ)) := by
  set G := E.ls b with hGdef
  set n := G.length with hndef
  have hsz : 0 < szD := by have := hmm.szge; omega

  obtain ⟨θ0, hth, hθ⟩ := thP_run (inp := inp) D b E
  set E1 : Env := ⟨Function.update E.sc (iTh D b) θ0, E.ls⟩ with hE1

  obtain ⟨E4, c2, hpair, hc2, hH4, hK4, hL4, hS4⟩ := pairP_run D b (inp := inp) E1
  have hE1b : E1.ls b = G := rfl
  rw [hE1b] at hH4 hK4 hc2
  have hbH : b ≠ iH D b := by unfold iH; omega
  have hbK : b ≠ iK D b := by unfold iK; omega
  have hE4b : E4.ls b = G := by rw [hL4 b hbH hbK]
  have hE4d : E4.sc (iDone D b) = 0 := by
    rw [hS4 _ (by unfold iDone iFlag; omega) (by unfold iDone iS; omega)]
    simp only [hE1]; rw [Function.update_of_ne (by unfold iDone iTh; omega)]; exact hdone
  have hE4t : E4.sc (iTh D b) = θ0 := by
    rw [hS4 _ (by unfold iTh iFlag; omega) (by unfold iTh iS; omega)]; simp [hE1]
  have hnd : ∀ r ∈ E4.ls (iH D b), ∃ j < D + 1, r j ≠ 0 := by
    intro r hr
    rw [hH4] at hr
    obtain ⟨p, -, q, -, rfl, hnd⟩ := pairF_H D _ r hr
    unfold degP at hnd
    by_contra hall
    push Not at hall
    apply hnd
    refine le_of_eq (Finset.sum_eq_zero fun j hj => ?_)
    have hj' := Finset.mem_range.1 hj
    have := hall j hj'
    simp only [hrow, show j < 3 * D + 6 by omega, if_true, show j ≤ D + 1 by omega] at this
    rw [show q j - p j = 0 by linarith]; ring

  obtain ⟨E5, c3, hmdsx, hc3, ⟨hI1, hI2⟩, hfr, hout⟩ :=
    mds_call hmm hmds b inp G E4 hE4b hE4d hnd
  have hE5K : E5.ls (iK D b) = E4.ls (iK D b) := by
    refine (hfr _ ?_ ?_ ?_ ?_).2
    · unfold iK iMds; omega
    · unfold iK iHo; omega
    · unfold iK iQ; omega
    · unfold OW iK iDone iTh iSg iXh iVv iPf iSub; omega
  have hH4len : (E4.ls (iH D b)).length * 2 ≤ n := by
    have := pairF_len D G; rw [hH4]; omega

  obtain ⟨E8, c4, htail, hab, hok, hcnt, hgo, hsc8⟩ := tail_run (inp := inp) D b E5
  have hex : LExec inp (roundP D mmD szD b mds) E E8 ((n + 4) + (c2 + (c3 + c4))) :=
    LExec.seq hth (LExec.seq hpair (LExec.seq hmdsx htail))
  have hKo : Ko D CD G.length = (3 * CD + 4 * D + 100) * (n + 1) := rfl
  have hcost3 : c3 ≤ CM (D + 1) (2 * D + 4) * (n + 1) +
      AM (D + 1) (2 * D + 4) * (3 * CD + 4 * D + 100) * (n + 1) := by
    rw [hKo] at hc3
    have : CM (D + 1) (2 * D + 4) * ((E4.ls (iH D b)).length + 1) ≤
        CM (D + 1) (2 * D + 4) * (n + 1) := Nat.mul_le_mul_left _ (by omega)
    rw [Nat.mul_assoc]; omega
  have hRc : Rc D CD (CM (D + 1) (2 * D + 4)) (AM (D + 1) (2 * D + 4)) * (n + 1) =
      CM (D + 1) (2 * D + 4) * (n + 1) +
        AM (D + 1) (2 * D + 4) * (3 * CD + 4 * D + 100) * (n + 1) + 40 * (n + 1) := by
    unfold Rc; ring
  have hc2' : c2 ≤ n + 7 := hc2
  have hscx : ∀ s, s ≠ iCnt D b → s ≠ iGo D b → s ≠ iTh D b → s ≠ iFlag D b →
      ¬ (iS D b ≤ s ∧ s < iS D b + (D + 2)) → E8.sc s = E5.sc s := fun s h1 h2 _ _ _ => hsc8 s h1 h2
  have hd85 : E8.sc (iDone D b) = E5.sc (iDone D b) :=
    hsc8 _ (by unfold iDone iCnt; omega) (by unfold iDone iGo; omega)
  by_cases hd5 : E5.sc (iDone D b) = 0
  · obtain ⟨hc4, hls8⟩ := hok hd5
    obtain ⟨hθle, hXne, hperm, hsig, hBc, hne⟩ := hout hd5
    rw [hE5K, hK4] at hc4 hls8
    have hsig' : ∀ o ∈ E5.ls (iHo D b), o (3 * D + 6) ≠ 0 →
        (o (3 * D + 6) = 1 ∨ o (3 * D + 6) = -1) ∧
        ∀ x ∈ XS (D + 1) G (E5.sc (iTh D b)),
          SignIs (dotN (D + 1) (trunc (D + 1) o) x - o (D + 1)) (o (3 * D + 6)) := by
      have hS : D + 1 + 1 + (2 * D + 4) = 3 * D + 6 := by ring
      simpa only [hS, liftAll, List.foldl_nil] using hsig
    have hS : D + 1 + 1 + (2 * D + 4) = 3 * D + 6 := by ring
    rw [hS, hH4] at hperm hBc
    rw [hS] at hne
    rw [hH4] at hne
    obtain ⟨c1, c2', c3', c4', c5'⟩ := round_comb D G (pairF D G).2 (E5.ls (iHo D b)) (pairF D G).1
      (XS (D + 1) G (E5.sc (iTh D b))) rfl rfl hperm hsig' hBc
      (fun h => by obtain ⟨o, ho, h'⟩ := hne h; exact ⟨o, ho, h'⟩) hn
    have hK6 := c3'
    simp only [List.length_map] at hK6
    rw [← hls8] at c1 c2' c3' c4'
    refine ⟨E8, _, hex, ?_, hcnt, hgo, fun h => absurd (hd85 ▸ hd5) h, fun _ => ⟨?_, c3', c4'⟩⟩
    · have : (E5.ls (iHo D b)).length ≤ n := by rw [c5']; rw [hH4] at hH4len; omega
      rw [hRc]; omega
    · intro fin val x hsp
      refine mmspec_transfer c1 (fun y hy => c2' y hy) ?_ hsp
      apply hXne
      refine ⟨fun _ => 0, fun r hr => ?_⟩
      rw [hE4t]
      have := hθ r hr
      simpa [gval, dotN] using this
  · obtain ⟨hc4, hls8⟩ := hab hd5
    have hE5b : E5.ls b = G := hI1
    refine ⟨E8, _, hex, ?_, hcnt, hgo, fun _ => ?_, fun h => absurd (hd85 ▸ h) hd5⟩
    · rw [hE5b] at hc4; rw [hRc]; omega
    · have h := hI2 hd5
      have e0 : E8.sc b = E5.sc b := hsc8 _ (by unfold iCnt; omega) (by unfold iGo; omega)
      have e1 : E8.sc (b + 1) = E5.sc (b + 1) := hsc8 _ (by unfold iCnt; omega) (by unfold iGo; omega)
      rw [e0, e1]
      exact mmspec_congr_x h fun l hl =>
        (hsc8 _ (by unfold iCnt; omega) (by unfold iGo; omega)).symm

end MegiddoLP.LL.MM


namespace MegiddoLP.LL.MM
open MegiddoLP.LL

theorem colLt_map_range {W n : ℕ} (f : ℕ → Ex) (h : ∀ l < n, (f l).colLt W) :
    ∀ e ∈ (List.range n).map f, e.colLt W := by
  intro e he
  simp only [List.mem_map, List.mem_range] at he
  obtain ⟨l, hl, rfl⟩ := he
  exact h l hl

theorem idx_le {j l D : ℕ} (hj : j ≤ D) (hl : l < D) : idx j l ≤ D := by
  unfold idx; split_ifs <;> omega

section
variable {D : ℕ} {W V : ℕ} (b : ℕ) (hW : 3 * D + 7 ≤ W)
include hW

theorem rEs_ok (j : ℕ) (hj : j ≤ D) (bconst βe : Ex) (hb : bconst.colLt W) (hβ : βe.colLt W) :
    (rEs D b j bconst βe).length ≤ W ∧ ∀ e ∈ rEs D b j bconst βe, e.colLt W := by
  refine ⟨by simp [rEs]; omega, colLt_map_range _ fun l hl => ?_⟩
  split_ifs with h
  · have := idx_le hj h
    exact ⟨show idx j l < W by omega, ⟨show j < W by omega, trivial⟩, trivial⟩
  · exact ⟨hb, ⟨show j < W by omega, hβ⟩, trivial⟩

theorem eAct_colLt : (eAct D b).colLt W := by
  refine ⟨⟨by show D + 1 < W; omega, colLt_exSum _ _ fun l hl => ⟨by show l < W; omega, trivial⟩⟩,
    trivial⟩

end

section
variable {D : ℕ} {mmD : ℕ → OS} {szD wD : ℕ} {W V : ℕ} (b : ℕ)
  (hmwf : ∀ b W V, wD ≤ W → b + szD ≤ V → (mmD b).wf W V)
  (hW : 3 * D + 7 ≤ W) (hwD : wD ≤ W) (hV : b + 4 * D + 19 + szD ≤ V) (hsz : 0 < szD)
include hmwf hW hwD hV hsz

theorem obody_wf (j : ℕ) (hj : j ≤ D) : (obody D mmD b j).wf W V := by
  have hsub : (mmD (iSub D b)).wf W V := hmwf _ W V hwD (by unfold iSub; omega)
  have hsV : iSub D b < V := by unfold iSub; omega
  have hbV : b < V := by omega
  have hb : iSub D b ≠ b := by unfold iSub; omega
  have r1 := rEs_ok b hW j hj (.col (D + 1)) (.v (iQ D b + (D + 1))) (by show D + 1 < W; omega) trivial
  have r2 := fun s : ℝ => rEs_ok b hW j hj (.c 0) (.c s) trivial trivial
  have hx : ∀ l < D + 1, (xhE D b j l).noCol := by
    intro l _
    unfold xhE
    split_ifs
    · trivial
    · exact ⟨⟨trivial, noCol_exSum _ _ fun _ _ => ⟨trivial, trivial⟩⟩, trivial⟩
    · trivial
  have hdir : ∀ s : ℝ, (dirP D mmD b j s).wf W V := by
    intro s
    have e1 := eAct_colLt b hW
    have e2 := (r2 s).1
    have e3 := (r2 s).2
    simp only [dirP, sq, OS.wf, RS.wf, Ex.noCol]
    repeat' (first | assumption | trivial | omega | (intro _ h; cases h) | (intro h; cases h) | apply And.intro)
  have hside : ∀ s : ℝ, (sideP D b s).wf W V := by
    intro s; simp only [sideP, sq, OS.wf, Ex.noCol]; and_intros <;> trivial
  have hs1 := wf_setMany (W := W) (V := V) (iXh D b) _ _ hx
  have hs2 := wf_setMany (W := W) (V := V) (b + 2) (fun l => Ex.v (iXh D b + l)) (D + 1)
    (fun _ _ => trivial)
  have hd1 := hdir 1
  have hd2 := hdir (-1)
  have hi1 := hside 1
  have hi2 := hside (-1)
  have r11 := r1.1
  have r12 := r1.2
  simp only [obody, restrictP, liftP, globP, unbP, sq, OS.wf, RS.wf, Ex.noCol]
  repeat' (first | assumption | trivial | omega | (intro _ h; cases h) | (intro h; cases h) | apply And.intro)

theorem orc_wf : (orc D mmD b).wf W V := by
  have : ∀ l : List ℕ, (∀ j ∈ l, j ≤ D) → (casc D mmD b l).wf W V := by
    intro l
    induction l with
    | nil => intro _; trivial
    | cons j t ih =>
      intro h
      exact ⟨⟨trivial, trivial⟩, ih fun k hk => h k (by simp [hk]),
        obody_wf b hmwf hW hwD hV hsz j (h j (by simp))⟩
  exact ⟨⟨trivial, trivial⟩, this _ fun j hj => by simp at hj; omega, trivial⟩

end

end MegiddoLP.LL.MM


namespace MegiddoLP.LL.MM
open MegiddoLP.LL

section
variable {D : ℕ} {mmD : ℕ → OS} {szD wD CD : ℕ} (hmm : MMOKD D mmD szD wD CD)
  {mds : ℕ → ℕ → ℕ → ℕ → ℕ → List (ℕ × ℕ) → OS → ℕ → ℕ → ℕ → ℕ → ℕ → OS}
  {szM wM CM AM : ℕ → ℕ → ℕ} (hmds : MDSOK mds szM wM CM AM)
include hmm hmds

theorem mainP_wf (b W V : ℕ) (hW : wStep D wD wM ≤ W) (hV : b + szStep D szD szM ≤ V) :
    (mainP D mmD szD b mds).wf W V := by
  have hsz : 0 < szD := by have := hmm.szge; omega
  unfold wStep at hW
  unfold szStep at hV
  have hW1 : 3 * D + 7 ≤ W := by omega
  have ho := orc_wf (W := W) (V := V) b hmm.wf hW1 (by omega) (by omega) hsz
  have hm : (mdsP D mmD szD b mds).wf W V :=
    hmds.wf _ _ _ _ _ _ _ _ _ _ _ _ W V (by omega) (by omega) (by unfold iMds; omega)
      (by unfold iH; omega) (by unfold iHo; omega) ho
  have hb : b < V := by omega
  have hH : iH D b < V := by unfold iH; omega
  have hK : iK D b < V := by unfold iK; omega
  have hHo : iHo D b < V := by unfold iHo; omega
  have hKb : iK D b ≠ b := by unfold iK; omega
  have hHb : iH D b ≠ b := by unfold iH; omega
  have hKHo : iK D b ≠ iHo D b := by unfold iK iHo; omega
  have hc1 : ∀ e ∈ colsEs (D + 2), e.colLt W := colsEs_colLt (by omega)
  have hc2 : (colsEs (D + 2)).length ≤ W := by rw [colsEs_length]; omega
  have hp1 : ∀ e ∈ prevEs D b, e.colLt W := colLt_map_range _ fun _ _ => trivial
  have hp2 : (prevEs D b).length ≤ W := by simp [prevEs]; omega
  have hh1 : ∀ e ∈ hEs D b, e.colLt W := colLt_map_range _ fun l hl => by
    split_ifs
    · exact ⟨trivial, show l < W by omega⟩
    · trivial
    · show l - (2 * D + 4) < W; omega
  have hh2 : (hEs D b).length ≤ W := by simp [hEs]; omega
  have hq1 : ∀ e ∈ pEs D, e.colLt W := colLt_map_range _ fun l hl => show D + 2 + l < W by omega
  have hq2 : (pEs D).length ≤ W := by simp [pEs]; omega
  have hq3 : ∀ e ∈ qEs D, e.colLt W := colLt_map_range _ fun l hl => show 2 * D + 4 + l < W by omega
  have hq4 : (qEs D).length ≤ W := by simp [qEs]; omega
  have hdeg : (eDeg D b).colLt W :=
    colLt_exSum _ _ fun l hl => ⟨⟨show l < W by omega, trivial⟩, ⟨show l < W by omega, trivial⟩⟩
  have hrs : (rsetMany (iS D b) (fun l => Ex.col l) (D + 2)).wf W V b none :=
    wf_rsetMany _ _ _ fun l hl => show l < W by omega
  have hsum : (exSum (fun l => Ex.mul (Ex.col l) (Ex.col l)) (D + 1)).colLt W :=
    colLt_exSum _ _ fun l hl => ⟨show l < W by omega, show l < W by omega⟩
  have hsm : (setMany (b + 2) (fun _ => Ex.c 0) (D + 1)).wf W V := wf_setMany _ _ _ fun _ _ => trivial
  have hcol : Ex.colLt W (Ex.col (D + 1)) := show D + 1 < W by omega
  have hcol2 : Ex.colLt W (Ex.col (3 * D + 6)) := show 3 * D + 6 < W by omega
  have hKH : iK D b ≠ iH D b := by unfold iK iH; omega
  have hHK : iH D b ≠ iK D b := by unfold iK iH; omega
  have hbK : b ≠ iK D b := by unfold iK; omega
  have w1 : (thP D b).wf W V := by
    simp only [thP, sq, OS.wf, RS.wf, Ex.noCol]
    repeat' (first | assumption | exact True.intro | omega | (intro _ h; cases h) | (intro h; cases h) | apply And.intro)
  have w2 : (pairP D b).wf W V := by
    have : (pairBody D b).wf W V b none := by
      simp only [pairBody, RS.wf]
      repeat' (first | assumption | exact True.intro | omega | (intro _ h; cases h) | (intro h; cases h) | apply And.intro)
    simp only [pairP, sq, OS.wf, RS.wf]
    repeat' (first | assumption | exact True.intro | omega | (intro _ h; cases h) | (intro h; cases h) | apply And.intro)
  have w3 : (OS.scan (iHo D b) none (keepBody D b)).wf W V := by
    simp only [keepBody, OS.wf, RS.wf]
    repeat' (first | assumption | exact True.intro | omega | (intro _ h; cases h) | (intro h; cases h) | apply And.intro)
  have w4 : (copyP D b).wf W V := by
    simp only [copyP, sq, OS.wf, RS.wf]
    repeat' (first | assumption | exact True.intro | omega | (intro _ h; cases h) | (intro h; cases h) | apply And.intro)
  have w5 : ∀ Y c, Y < V → (cntP Y c).wf W V := by
    intro Y c hY
    simp only [cntP, sq, OS.wf, RS.wf]
    repeat' (first | assumption | exact True.intro | omega | (intro _ h; cases h) | (intro h; cases h) | apply And.intro)
  have w6 : (goP D b).wf W V := by
    simp only [goP, sq, OS.wf, Ex.noCol]
    repeat' (first | assumption | exact True.intro | omega | (intro _ h; cases h) | (intro h; cases h) | apply And.intro)
  have w7 : (finalP D b).wf W V := by
    simp only [finalP, sq, OS.wf, RS.wf, Ex.noCol]
    repeat' (first | assumption | exact True.intro | omega | (intro _ h; cases h) | (intro h; cases h) | apply And.intro)
  have w8 := w5 b (iCnt D b) hb
  have w9 : (roundP D mmD szD b mds).wf W V := by
    simp only [roundP, sq, OS.wf]
    exact ⟨w1, w2, hm, ⟨⟨trivial, trivial⟩, ⟨w3, w4, trivial⟩, trivial⟩, w8, w6, trivial⟩
  simp only [mainP, sq, OS.wf]
  exact ⟨trivial, w8, w6, ⟨trivial, w9⟩, w7, trivial⟩

theorem mainP_writes (b s : ℕ) (h : (mainP D mmD szD b mds).writes s) :
    b ≤ s ∧ s < b + szStep D szD szM := by
  have hsz : 0 < szD := by have := hmm.szge; omega
  unfold szStep
  by_cases h1 : (mdsP D mmD szD b mds).writes s
  · rcases hmds.writes _ _ _ _ _ _ _ _ _ _ _ _ s h1 with h | h | h | h
    · unfold iMds at h; omega
    · unfold iHo at h; omega
    · unfold iQ at h; omega
    · have := orc_writes b hmm.writes hsz s h
      unfold OW iDone iTh iSg iXh iVv iPf iSub at this; omega
  by_cases h2 : (rsetMany (iS D b) (fun l => Ex.col l) (D + 2)).writes s
  · have := writes_rsetMany _ _ _ _ h2; unfold iS at this; omega
  by_cases h3 : (setMany (b + 2) (fun _ => Ex.c 0) (D + 1)).writes s
  · have := writes_setMany _ _ _ _ h3; omega
  simp only [mainP, roundP, thP, pairP, pairBody, keepBody, copyP, cntP, goP, finalP, sq, OS.writes,
    RS.writes, h1, h2, h3, or_false, false_or] at h
  simp only [iDone, iTh, iGo, iCnt, iFlag, iH, iHo, iK] at h
  omega

end

end MegiddoLP.LL.MM


namespace MegiddoLP.LL.MM
open MegiddoLP.LL

theorem lp_cnt_fold (cnt : ℕ) (rows : List Row) (sc : ℕ → ℝ) :
    rows.foldl (fun sc (_ : Row) => Function.update sc cnt (sc cnt + 1)) sc =
      Function.update sc cnt (sc cnt + rows.length) := by
  induction rows generalizing sc with
  | nil => simp
  | cons r rows ih =>
    rw [List.foldl_cons, ih]
    simp only [Function.update_self, Function.update_idem, List.length_cons, Nat.cast_succ]
    congr 1; ring

theorem lp_cntP (inp : ℤ → ℝ) (Y cnt : ℕ) (E : Env) :
    ∃ E' c, LExec inp (cntP Y cnt) E E' c ∧ c = (E.ls Y).length + 3 ∧
      E'.sc = Function.update E.sc cnt ((E.ls Y).length : ℝ) ∧ E'.ls = E.ls := by
  set E1 : Env := ⟨Function.update E.sc cnt ((Ex.c 0).evalO E.sc), E.ls⟩
  have h1 : LExec inp (.set cnt (.c 0)) E E1 1 := LExec.set
  have h2 : LExec inp (.scan Y none (.set cnt (.add (.v cnt) (.c 1)))) E1
      (scanEnv E1 none (.set cnt (.add (.v cnt) (.c 1))) (E1.ls Y)) ((E1.ls Y).length + 1) :=
    LExec.scan
  refine ⟨_, _, exec_sq_cons h1 (exec_sq_cons h2 (exec_sq_nil _)), by simp [E1]; omega, ?_, ?_⟩
  · rw [scan_sc E1 _ (fun _ sc => Function.update sc cnt (sc cnt + 1)) (fun r st => rfl)]
    simp only [lp_cnt_fold, E1]
    simp [Ex.evalO, Ex.eval]
  · rw [scan_sc E1 _ (fun _ sc => Function.update sc cnt (sc cnt + 1)) (fun r st => rfl)]

theorem lp_goP (inp : ℤ → ℝ) (D b : ℕ) (E : Env) :
    ∃ E' c, LExec inp (goP D b) E E' c ∧ c = 4 ∧
      E'.sc = Function.update E.sc (iGo D b)
        (if E.sc (iDone D b) = 0 then E.sc (iCnt D b) - 1 else 0) ∧ E'.ls = E.ls := by
  set E1 : Env := ⟨Function.update E.sc (iGo D b) ((Ex.sub (.v (iCnt D b)) (.c 1)).evalO E.sc), E.ls⟩
  have h1 : LExec inp (.set (iGo D b) (.sub (.v (iCnt D b)) (.c 1))) E E1 1 := LExec.set
  have hgd : iDone D b ≠ iGo D b := by unfold iDone iGo; omega
  have hd : E1.sc (iDone D b) = E.sc (iDone D b) := by simp [E1, Function.update_of_ne hgd]
  by_cases h0 : E.sc (iDone D b) = 0
  · have h2 : LExec inp (.ite (.mul (.v (iDone D b)) (.v (iDone D b))) .skip
        (.set (iGo D b) (.c 0))) E1 E1 2 :=
      LExec.iteT (by simp [Ex.evalO, Ex.eval, hd, h0]) LExec.skip
    refine ⟨_, _, exec_sq_cons h1 (exec_sq_cons h2 (exec_sq_nil _)), rfl, ?_, rfl⟩
    simp [E1, h0, Ex.evalO, Ex.eval]
  · have h2 : LExec inp (.ite (.mul (.v (iDone D b)) (.v (iDone D b))) .skip
        (.set (iGo D b) (.c 0))) E1 ⟨Function.update E1.sc (iGo D b) ((Ex.c 0).evalO E1.sc), E1.ls⟩
        2 :=
      LExec.iteF (by
        simp only [Ex.evalO, Ex.eval, hd, not_le]
        exact mul_self_pos.2 h0) LExec.set
    refine ⟨_, _, exec_sq_cons h1 (exec_sq_cons h2 (exec_sq_nil _)), rfl, ?_, rfl⟩
    simp [E1, h0, Ex.evalO, Ex.eval]

noncomputable def FF (D b : ℕ) (r : Row) (sc : ℕ → ℝ) : ℕ → ℝ :=
  if ∑ l ∈ Finset.range (D + 1), r l * r l ≤ 0 then
    Function.update (Function.update sc b 1) (b + 1) (r (D + 1)) else sc

theorem lp_finalP_done (inp : ℤ → ℝ) (D b : ℕ) (E : Env) (h : E.sc (iDone D b) ≠ 0) :
    LExec inp (finalP D b) E E 2 :=
  LExec.iteF (by simp only [Ex.evalO, Ex.eval, not_le]; exact mul_self_pos.2 h) LExec.skip

theorem lp_finalP (inp : ℤ → ℝ) (D b : ℕ) (E : Env) (h : E.sc (iDone D b) = 0)
    (hG : (E.ls b).length ≤ 1) :
    ∃ E' c, LExec inp (finalP D b) E E' c ∧ c ≤ D + 8 ∧ E'.ls = E.ls ∧
      MMSpec (D + 1) (E.ls b) (E'.sc b) (E'.sc (b + 1)) (fun l => E'.sc (b + 2 + l)) := by
  set E1 : Env := ⟨Function.update E.sc b ((Ex.c 0).evalO E.sc), E.ls⟩
  have h1 : LExec inp (.set b (.c 0)) E E1 1 := LExec.set
  have h2 := exec_setMany (inp := inp) (b + 2) (fun _ => Ex.c 0) (D + 1) (fun _ _ => trivial) E1
  set E2 : Env := ⟨fun s => if b + 2 ≤ s ∧ s < b + 2 + (D + 1) then (Ex.c 0).evalO E1.sc
    else E1.sc s, E1.ls⟩
  set body : RS := .ite (exSum (fun l => .mul (.col l) (.col l)) (D + 1))
    (.seq (.set b (.c 1)) (.set (b + 1) (.col (D + 1)))) .skip
  have h3 : LExec inp (.scan b none body) E2 (scanEnv E2 none body (E2.ls b))
      ((E2.ls b).length + 1) := LExec.scan
  have hrun : ∀ r (st : RSt), body.run r st = ⟨FF D b r st.sc, st.out, st.cur, st.r2⟩ := by
    intro r st
    simp only [body, RS.run, eval_exSum, Ex.eval, FF]
    split_ifs <;> rfl
  have hall := LExec.iteT (a := sq [.set b (.c 0), setMany (b + 2) (fun _ => .c 0) (D + 1),
      .scan b none body]) (b := .skip)
    (e := .mul (.v (iDone D b)) (.v (iDone D b)))
    (by simp [Ex.evalO, Ex.eval, h]) (exec_sq_cons h1 (exec_sq_cons h2 (exec_sq_cons h3 (exec_sq_nil _))))
  refine ⟨_, _, hall, ?_, ?_, ?_⟩
  · simp only [E2, E1]; omega
  · rw [scan_sc E2 body (FF D b) hrun]
  · rw [scan_sc E2 body (FF D b) hrun]
    have hE2b : E2.sc b = 0 := by
      simp [E2, E1, Ex.evalO, Ex.eval]
    have hls : E2.ls b = E.ls b := rfl
    simp only [hls]
    rcases hlen : E.ls b with _ | ⟨r, t⟩
    · simp only [List.foldl_nil, hE2b]; exact mmspec_nil _ _ _
    · have ht : t = [] := by
        rw [hlen] at hG; simp at hG; exact hG
      subst ht
      simp only [List.foldl_cons, List.foldl_nil, FF]
      by_cases hs : ∑ l ∈ Finset.range (D + 1), r l * r l ≤ 0
      · simp only [hs, if_true, Function.update_self]
        rw [Function.update_of_ne (by omega : b ≠ b + 1), Function.update_self]
        exact mmspec_single_const hs
      · simp only [hs, if_false]
        exact mmspec_single_unb hs (le_of_eq hE2b)

def LInv (D b : ℕ) (G0 : List Row) (E : Env) : Prop :=
  E.sc (iGo D b) = (if E.sc (iDone D b) = 0 then ((E.ls b).length : ℝ) - 1 else 0) ∧
  (E.sc (iDone D b) ≠ 0 → MMSpec (D + 1) G0 (E.sc b) (E.sc (b + 1)) (fun l => E.sc (b + 2 + l))) ∧
  (E.sc (iDone D b) = 0 → ∀ fin val (x : ℕ → ℝ), MMSpec (D + 1) (E.ls b) fin val x →
    MMSpec (D + 1) G0 fin val x)

noncomputable def Lcst (D CD CMn AMn : ℕ) : ℕ := ⌈4 * ((Rc D CD CMn AMn : ℝ) + 1) / Bc (D + 1)⌉₊

theorem Lcst_spec (D CD CMn AMn : ℕ) :
    4 * ((Rc D CD CMn AMn : ℝ) + 1) ≤ (Lcst D CD CMn AMn : ℝ) * Bc (D + 1) := by
  have hB := (Bc_bounds (D + 1)).1
  have := Nat.le_ceil (4 * ((Rc D CD CMn AMn : ℝ) + 1) / Bc (D + 1))
  rw [div_le_iff₀ hB] at this
  exact this

noncomputable def Cst (D CD CMn AMn : ℕ) : ℕ := Lcst D CD CMn AMn + D + 20

section
variable {D : ℕ} {mmD : ℕ → OS} {szD wD CD : ℕ} (hmm : MMOKD D mmD szD wD CD)
  {mds : ℕ → ℕ → ℕ → ℕ → ℕ → List (ℕ × ℕ) → OS → ℕ → ℕ → ℕ → ℕ → ℕ → OS}
  {szM wM CM AM : ℕ → ℕ → ℕ} (hmds : MDSOK mds szM wM CM AM)
include hmm hmds

theorem lp_loop (b : ℕ) (inp : ℤ → ℝ) (G0 : List Row) (Lc : ℕ)
    (hLc : (4 * ((Rc D CD (CM (D + 1) (2 * D + 4)) (AM (D + 1) (2 * D + 4)) : ℝ) + 1)) ≤
      (Lc : ℝ) * Bc (D + 1)) :
    ∀ n (E : Env), (E.ls b).length = n → LInv D b G0 E →
      ∃ E' c, LExec inp (.loop (.v (iGo D b)) (roundP D mmD szD b mds)) E E' c ∧
        c ≤ Lc * n + 1 ∧ LInv D b G0 E' ∧ E'.sc (iGo D b) ≤ 0 := by
  set R := Rc D CD (CM (D + 1) (2 * D + 4)) (AM (D + 1) (2 * D + 4))
  obtain ⟨hB0, hB1⟩ := Bc_bounds (D + 1)
  have hLc8 : (8 * ((R : ℝ) + 1)) ≤ Lc := by
    have : (Lc : ℝ) * Bc (D + 1) ≤ Lc * (1 / 2) :=
      mul_le_mul_of_nonneg_left hB1 (Nat.cast_nonneg _)
    linarith
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
  intro E hn hI
  obtain ⟨hgo, hmsp, htr⟩ := hI
  by_cases hg : E.sc (iGo D b) ≤ 0
  · exact ⟨E, 1, LExec.loopExit hg, by omega, ⟨hgo, hmsp, htr⟩, hg⟩
  have hd : E.sc (iDone D b) = 0 := by
    by_contra hd; rw [if_neg hd] at hgo; exact hg (le_of_eq hgo)
  rw [if_pos hd] at hgo
  have hn2 : 2 ≤ n := by
    have : (1 : ℝ) < (E.ls b).length := by linarith [not_le.1 hg]
    rw [hn] at this; exact_mod_cast this
  obtain ⟨E1, c1, hx1, hc1, hcnt1, hgo1, hab1, hnd1⟩ := round_run hmm hmds b inp E hd (hn ▸ hn2)
  rw [hn] at hc1
  by_cases hd1 : E1.sc (iDone D b) = 0
  · obtain ⟨htr1, hlt1, hbc1⟩ := hnd1 hd1
    rw [hn] at hlt1 hbc1
    have hI1 : LInv D b G0 E1 :=
      ⟨hgo1, fun h => absurd hd1 h, fun _ fin val x h => htr hd fin val x (htr1 fin val x h)⟩
    obtain ⟨E2, c2, hx2, hc2, hI2, hg2⟩ := ih _ hlt1 E1 rfl hI1
    refine ⟨E2, c1 + c2 + 1, LExec.loopStep hg hx1 hx2, ?_, hI2, hg2⟩

    set n1 := (E1.ls b).length
    have hk : 1 ≤ n / 2 := by omega
    have hk2 : n ≤ 2 * (n / 2) + 1 := by omega
    have hc1' : (c1 : ℝ) ≤ R * (n + 1) := by exact_mod_cast hc1
    have hc2' : (c2 : ℝ) ≤ Lc * n1 + 1 := by exact_mod_cast hc2
    have hk' : (1 : ℝ) ≤ ((n / 2 : ℕ) : ℝ) := by exact_mod_cast hk
    have hk2' : (n : ℝ) ≤ 2 * ((n / 2 : ℕ) : ℝ) + 1 := by exact_mod_cast hk2
    have e1 : (Lc : ℝ) * (Bc (D + 1) * ((n / 2 : ℕ) : ℝ)) ≤ Lc * (n - n1) :=
      mul_le_mul_of_nonneg_left (by linarith) (Nat.cast_nonneg _)
    have e2 : (4 * ((R : ℝ) + 1)) * ((n / 2 : ℕ) : ℝ) ≤ (Lc * Bc (D + 1)) * ((n / 2 : ℕ) : ℝ) :=
      mul_le_mul_of_nonneg_right hLc (Nat.cast_nonneg _)
    have hR : (0 : ℝ) ≤ R := Nat.cast_nonneg _
    have : ((c1 + c2 + 1 : ℕ) : ℝ) ≤ Lc * n + 1 := by
      push_cast
      nlinarith
    exact_mod_cast this
  · have hI1 : LInv D b G0 E1 :=
      ⟨hgo1, fun _ => htr hd _ _ _ (hab1 hd1), fun h => absurd h hd1⟩
    have hg1 : E1.sc (iGo D b) ≤ 0 := by rw [hgo1, if_neg hd1]
    refine ⟨E1, c1 + 1 + 1, LExec.loopStep hg hx1 (LExec.loopExit hg1), ?_, hI1, hg1⟩
    have hc1' : (c1 : ℝ) ≤ R * (n + 1) := by exact_mod_cast hc1
    have hn2' : (2 : ℝ) ≤ n := by exact_mod_cast hn2
    have hR : (0 : ℝ) ≤ R := Nat.cast_nonneg _
    have : ((c1 + 1 + 1 : ℕ) : ℝ) ≤ Lc * n + 1 := by
      push_cast
      nlinarith
    exact_mod_cast this

theorem step_spec (b : ℕ) (inp : ℤ → ℝ) (E : Env) :
    ∃ E' c, LExec inp (mainP D mmD szD b mds) E E' c ∧
      c ≤ Cst D CD (CM (D + 1) (2 * D + 4)) (AM (D + 1) (2 * D + 4)) * ((E.ls b).length + 1) ∧
      MMSpec (D + 1) (E.ls b) (E'.sc b) (E'.sc (b + 1)) (fun j => E'.sc (b + 2 + j)) := by
  set G0 := E.ls b
  set n := G0.length
  set Lc := Lcst D CD (CM (D + 1) (2 * D + 4)) (AM (D + 1) (2 * D + 4))
  set E1 : Env := ⟨Function.update E.sc (iDone D b) ((Ex.c 0).evalO E.sc), E.ls⟩
  have h1 : LExec inp (.set (iDone D b) (.c 0)) E E1 1 := LExec.set
  obtain ⟨E2, c2, h2, hc2, hs2, hl2⟩ := lp_cntP inp b (iCnt D b) E1
  obtain ⟨E3, c3, h3, hc3, hs3, hl3⟩ := lp_goP inp D b E2
  have hcd : iCnt D b ≠ iDone D b := by unfold iCnt iDone; omega
  have hgd : iGo D b ≠ iDone D b := by unfold iGo iDone; omega
  have hgc : iGo D b ≠ iCnt D b := by unfold iGo iCnt; omega
  have hls3 : E3.ls b = G0 := by rw [hl3, hl2]
  have hd1 : E1.sc (iDone D b) = 0 := by
    show Function.update E.sc (iDone D b) ((Ex.c 0).evalO E.sc) (iDone D b) = 0
    simp [Ex.evalO, Ex.eval]
  have hd2 : E2.sc (iDone D b) = 0 := by
    rw [hs2, Function.update_of_ne hcd.symm]; exact hd1
  have hd3 : E3.sc (iDone D b) = 0 := by
    rw [hs3, Function.update_of_ne hgd.symm]; exact hd2
  have hI3 : LInv D b G0 E3 := by
    refine ⟨?_, fun h => absurd hd3 h, fun _ _ _ _ h => by rwa [hls3] at h⟩
    rw [hd3, if_pos rfl, hls3, hs3, Function.update_self, if_pos hd2, hs2, Function.update_self]
  obtain ⟨E4, c4, h4, hc4, ⟨hgo4, hmsp4, htr4⟩, hg4⟩ :=
    lp_loop hmm hmds b inp G0 Lc (Lcst_spec D CD _ _) n E3 (by rw [hls3]) hI3
  by_cases hd4 : E4.sc (iDone D b) = 0
  · have hG4 : (E4.ls b).length ≤ 1 := by
      rw [hgo4, if_pos hd4] at hg4
      have : ((E4.ls b).length : ℝ) ≤ 1 := by linarith
      exact_mod_cast this
    obtain ⟨E5, c5, h5, hc5, _, hsp5⟩ := lp_finalP inp D b E4 hd4 hG4
    refine ⟨E5, _, exec_sq_cons h1 (exec_sq_cons h2 (exec_sq_cons h3 (exec_sq_cons h4
      (exec_sq_cons h5 (exec_sq_nil _))))), ?_, htr4 hd4 _ _ _ hsp5⟩
    have hl1 : (E1.ls b).length = n := rfl
    rw [hc2, hl1, hc3]
    unfold Cst
    nlinarith
  · have h5 := lp_finalP_done inp D b E4 hd4
    refine ⟨E4, _, exec_sq_cons h1 (exec_sq_cons h2 (exec_sq_cons h3 (exec_sq_cons h4
      (exec_sq_cons h5 (exec_sq_nil _))))), ?_, hmsp4 hd4⟩
    have hl1 : (E1.ls b).length = n := rfl
    rw [hc2, hl1, hc3]
    unfold Cst
    nlinarith

theorem step_ok :
    MMOKD (D + 1) (fun b => mainP D mmD szD b mds) (szStep D szD szM) (wStep D wD wM)
      (Cst D CD (CM (D + 1) (2 * D + 4)) (AM (D + 1) (2 * D + 4))) where
  szge := by unfold szStep; omega
  wf := fun b W V hW hV => mainP_wf hmm hmds b W V hW hV
  writes := fun b s h => mainP_writes hmm hmds b s h
  spec := fun b inp E => step_spec hmm hmds b inp E

end

end MegiddoLP.LL.MM


namespace MegiddoLP.LL.MM
open MegiddoLP.LL

def body0 (b : ℕ) : RS :=
  .ite (.v b) (.seq (.set b (.c 1)) (.set (b + 1) (.col 0)))
    (.ite (.sub (.col 0) (.v (b + 1))) .skip (.set (b + 1) (.col 0)))

def mm0 (b : ℕ) : OS := sq [.set b (.c 0), .scan b none (body0 b)]

noncomputable def F0 (b : ℕ) (r : Row) (sc : ℕ → ℝ) : ℕ → ℝ :=
  if sc b ≤ 0 then Function.update (Function.update sc b 1) (b + 1) (r 0)
  else if r 0 - sc (b + 1) ≤ 0 then sc else Function.update sc (b + 1) (r 0)

theorem body0_run (b : ℕ) (r : Row) (st : RSt) :
    (body0 b).run r st = ⟨F0 b r st.sc, st.out, st.cur, st.r2⟩ := by
  unfold body0 F0
  by_cases h1 : st.sc b ≤ 0
  · simp [RS.run, Ex.eval, h1]
  · by_cases h2 : r 0 - st.sc (b + 1) ≤ 0
    · simp [RS.run, Ex.eval, h1, h2]
    · simp [RS.run, Ex.eval, h1, h2]

theorem F0_fold (b : ℕ) (G : List Row) (sc : ℕ → ℝ) (h0 : sc b = 0) :
    let sc' := G.foldl (fun sc r => F0 b r sc) sc
    (G = [] → sc' b = 0) ∧
      (G ≠ [] → sc' b = 1 ∧ (∀ r ∈ G, r 0 ≤ sc' (b + 1)) ∧ ∃ r ∈ G, r 0 = sc' (b + 1)) := by
  refine foldl_induct (fun sc r => F0 b r sc)
    (fun pre sc' => (pre = [] → sc' b = 0) ∧
      (pre ≠ [] → sc' b = 1 ∧ (∀ r ∈ pre, r 0 ≤ sc' (b + 1)) ∧ ∃ r ∈ pre, r 0 = sc' (b + 1)))
    G sc ⟨fun _ => h0, fun h => absurd rfl h⟩ ?_
  rintro pre a sc' ⟨h1, h2⟩
  refine ⟨fun h => absurd h (by simp), fun _ => ?_⟩
  have hb1 : b + 1 ≠ b := by omega
  by_cases hp : pre = []
  · subst hp
    have hs : sc' b ≤ 0 := by rw [h1 rfl]
    simp [F0, hs, Function.update_of_ne hb1]
  · obtain ⟨e1, e2, ⟨r1, hr1, e3⟩⟩ := h2 hp
    have hs : ¬ sc' b ≤ 0 := by rw [e1]; norm_num
    by_cases ha : a 0 - sc' (b + 1) ≤ 0
    · simp only [F0, hs, ha, if_false, if_true]
      refine ⟨e1, fun r hr => ?_, r1, by simp [hr1], e3⟩
      rcases List.mem_append.1 hr with hr | hr
      · exact e2 r hr
      · rw [List.mem_singleton.1 hr]; linarith
    · simp only [F0, hs, ha, if_false]
      refine ⟨by rw [Function.update_of_ne (by omega)]; exact e1, fun r hr => ?_, a, by simp, by simp⟩
      simp only [Function.update_self]
      rcases List.mem_append.1 hr with hr | hr
      · have := e2 r hr; linarith
      · rw [List.mem_singleton.1 hr]

theorem mm0_ok : MMOKD 0 mm0 2 1 3 where
  szge := le_rfl
  wf := by
    intro b W V hW hV
    simp only [mm0, sq, OS.wf, body0, RS.wf, Ex.noCol, Ex.colLt]
    refine ⟨trivial, ⟨by omega, by simp, ?_⟩, trivial⟩
    exact ⟨trivial, ⟨trivial, by omega⟩, ⟨⟨by omega, trivial⟩, trivial, by omega⟩⟩
  writes := by
    intro b s
    simp only [mm0, sq, OS.writes, body0, RS.writes]
    intro h; rcases h with h | ((h | h) | h | h) | h <;> first | omega | exact h.elim
  spec := by
    intro b inp E
    set E1 : Env := ⟨Function.update E.sc b ((Ex.c 0).evalO E.sc), E.ls⟩
    have h1 : LExec inp (.set b (.c 0)) E E1 1 := LExec.set
    have h2 : LExec inp (.scan b none (body0 b)) E1 (scanEnv E1 none (body0 b) (E1.ls b))
        ((E1.ls b).length + 1) := LExec.scan
    have h3 := exec_sq_cons h1 (exec_sq_cons h2 (exec_sq_nil _))
    refine ⟨_, _, h3, ?_, ?_⟩
    · simp only [E1]; nlinarith
    · rw [scan_sc E1 (body0 b) (F0 b) (body0_run b)]
      have hE1 : E1.sc b = 0 := by simp [E1, Ex.evalO, Ex.eval]
      obtain ⟨hA, hB⟩ := F0_fold b (E1.ls b) E1.sc hE1
      simp only [E1] at hA hB ⊢
      by_cases hG : E.ls b = []
      · rw [hG] at hA ⊢; rw [hA rfl]; exact mmspec_nil 0 _ _
      · obtain ⟨e1, e2, r1, hr1, e3⟩ := hB hG
        refine Or.inr ⟨by rw [e1]; norm_num, fun r hr => ?_, fun y => ⟨r1, hr1, ?_⟩⟩
        · simp only [gval, dotN, Finset.range_zero, Finset.sum_empty, sub_zero]; exact e2 r hr
        · simp only [gval, dotN, Finset.range_zero, Finset.sum_empty, sub_zero]; rw [e3]

end MegiddoLP.LL.MM


namespace MegiddoLP.LL.MM
open MegiddoLP.LL

theorem exists_level : ∀ D, ∃ (m : ℕ → OS) (sz w C : ℕ), MMOKD D m sz w C := by
  obtain ⟨mds, szM, wM, CM, AM, hmds⟩ := mds_spec
  intro D
  induction D with
  | zero => exact ⟨mm0, 2, 1, 3, mm0_ok⟩
  | succ D ih =>
    obtain ⟨m, sz, w, C, hm⟩ := ih
    exact ⟨_, _, _, _, step_ok hm hmds⟩

theorem mm_spec' : ∃ (mm : ℕ → ℕ → OS) (sz w C : ℕ → ℕ), MMOK mm sz w C := by
  choose m sz w C h using exists_level
  exact ⟨m, sz, w, C, fun D => (h D).szge, fun D b W V => (h D).wf b W V,
    fun D b s => (h D).writes b s, fun D b inp E => (h D).spec b inp E⟩

end MegiddoLP.LL.MM


open MegiddoLP.LL in
theorem solution : ∃ (mm : ℕ → ℕ → OS) (sz w C : ℕ → ℕ), MMOK mm sz w C :=
  MegiddoLP.LL.MM.mm_spec'
