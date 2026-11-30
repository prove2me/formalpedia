-- Prove2me | solution 1 for ContiguousCake597.Approximate.MEM.room_answer
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-28T02:37:41.109735+00:00
-- url     : https://prove2.me/submissions/d9f7e469-7b4a-49b8-a11e-075f24d36c41

import Definitions.hex_10.hex_5e.Def_ContiguousCake597_Approximate_MEMDefs

namespace ContiguousCake597.Approximate.MEM
open Equiv
variable {d : ℕ}

/-! ## Overlap and valueQ lemmas -/

theorem ov_split (x y z u v : ℚ) (hxy : x ≤ y) (hyz : y ≤ z) :
    max 0 (min z v - max x u) = max 0 (min y v - max x u) + max 0 (min z v - max y u) := by
  simp only [_root_.max_def, _root_.min_def]
  split_ifs <;> linarith

theorem ov_clamp (t t' u v : ℚ) (htt : t ≤ t') (huv : u ≤ v) :
    max 0 (min t' v - max t u) = max t (min t' v) - max t (min t' u) := by
  simp only [_root_.max_def, _root_.min_def]
  split_ifs <;> linarith

theorem ov_nonneg (x y u v : ℚ) : 0 ≤ max 0 (min y v - max x u) := le_max_left _ _

theorem ov_empty (x u v : ℚ) : max 0 (min x v - max x u) = 0 := by
  apply le_antisymm _ (le_max_left _ _)
  apply max_le le_rfl
  have h1 : min x v ≤ x := min_le_left _ _
  have h2 : x ≤ max x u := le_max_left _ _
  linarith

theorem valueQ_add (dn : StepDensity) (x y z : ℚ) (hxy : x ≤ y) (hyz : y ≤ z) :
    valueQ dn x z = valueQ dn x y + valueQ dn y z := by
  unfold valueQ
  rw [← List.sum_map_add]
  congr 1
  apply List.map_congr_left
  intro k _
  rw [ov_split x y z _ _ hxy hyz]
  ring

theorem valueQ_empty (dn : StepDensity) (x : ℚ) : valueQ dn x x = 0 := by
  unfold valueQ
  apply List.sum_eq_zero
  intro a ha
  obtain ⟨k, _, rfl⟩ := List.mem_map.1 ha
  rw [ov_empty]; ring

theorem list_range_sum (m : ℕ) (f : ℕ → ℚ) :
    ((List.range m).map f).sum = ∑ k ∈ Finset.range m, f k := by
  induction m with
  | zero => simp
  | succ m ih => rw [List.range_succ, List.map_append, List.sum_append, ih, Finset.sum_range_succ]; simp

theorem valueQ_nonneg (dn : StepDensity) (hdn : dn.WellFormed) (x y : ℚ) : 0 ≤ valueQ dn x y := by
  unfold valueQ
  apply List.sum_nonneg
  intro a ha
  obtain ⟨k, hk, rfl⟩ := List.mem_map.1 ha
  apply mul_nonneg _ (ov_nonneg _ _ _ _)
  have hk' : k < dn.levels.length := List.mem_range.1 hk
  rw [List.getElem?_eq_getElem hk']
  exact hdn.2.2.2.2 _ (List.getElem_mem hk')

theorem valueQ_le (dn : StepDensity) (hdn : dn.WellFormed) (L : ℚ) (hL0 : 0 ≤ L)
    (hL : ∀ r ∈ dn.levels, r ≤ L)
    (t t' : ℚ) (htt : t ≤ t') : valueQ dn t t' ≤ L * (t' - t) := by
  set m := dn.levels.length with hm
  let κ : ℕ → ℚ := fun k => dn.knots[k]?.getD 0
  let φ : ℚ → ℚ := fun s => max t (min t' s)
  have hsorted : ∀ k, k < m → κ k ≤ κ (k+1) := by
    intro k hk
    have hlen : dn.knots.length = m + 1 := hdn.1
    have h1 : k < dn.knots.length := by omega
    have h2 : k + 1 < dn.knots.length := by omega
    have := List.pairwise_iff_getElem.1 hdn.2.2.2.1 k (k+1) h1 h2 (by omega)
    simp only [κ, List.getElem?_eq_getElem h1, List.getElem?_eq_getElem h2, Option.getD_some]
    exact le_of_lt this
  unfold valueQ
  rw [list_range_sum]
  calc ∑ k ∈ Finset.range m, (dn.levels[k]?.getD 0) *
          max 0 (min t' (dn.knots[k+1]?.getD 0) - max t (dn.knots[k]?.getD 0))
      ≤ ∑ k ∈ Finset.range m, L * (φ (κ (k+1)) - φ (κ k)) := by
        apply Finset.sum_le_sum
        intro k hk
        have hk' : k < m := Finset.mem_range.1 hk
        have hov := ov_clamp t t' (κ k) (κ (k+1)) htt (hsorted k hk')
        simp only [κ] at hov
        rw [hov]
        have hlev : dn.levels[k]?.getD 0 ≤ L := by
          rw [List.getElem?_eq_getElem hk']; exact hL _ (List.getElem_mem hk')
        have hnn : 0 ≤ φ (κ (k+1)) - φ (κ k) := by
          have := ov_nonneg t t' (κ k) (κ (k+1)); rw [ov_clamp t t' _ _ htt (hsorted k hk')] at this
          exact this
        exact mul_le_mul_of_nonneg_right hlev hnn
    _ = L * (φ (κ m) - φ (κ 0)) := by
        rw [← Finset.mul_sum, Finset.sum_range_sub (fun k => φ (κ k))]
    _ ≤ L * (t' - t) := by
        apply mul_le_mul_of_nonneg_left _ hL0
        have a1 : φ (κ m) ≤ t' := max_le htt (min_le_left _ _)
        have a2 : t ≤ φ (κ 0) := le_max_left _ _
        linarith


theorem valueQ_cast (dn : StepDensity) (a b : ℚ) :
    ((valueQ dn a b : ℚ) : ℝ) = dn.value (a : ℝ) (b : ℝ) := by
  unfold valueQ StepDensity.value
  rw [Rat.cast_list_sum, List.map_map]
  congr 1
  apply List.map_congr_left
  intro k _
  simp only [Function.comp_apply]
  push_cast
  rfl

theorem valueQ_split (dn : StepDensity) (x y : ℚ) (hx : 0 ≤ x) (hxy : x ≤ y) :
    valueQ dn x y = valueQ dn 0 y - valueQ dn 0 x := by
  rw [valueQ_add dn 0 x y hx hxy]; ring

/-! ## cut lemmas -/

theorem cut_zero (M : ℕ) (y : Fin d → ℕ) : cut M y 0 = 0 := by simp [cut]

theorem cut_last (M : ℕ) (y : Fin d → ℕ) : cut M y (d+1) = M := by
  unfold cut; rw [dif_neg (by omega), if_neg (by omega)]

theorem cut_mid (M : ℕ) (y : Fin d → ℕ) (j : ℕ) (h : 1 ≤ j ∧ j ≤ d) :
    cut M y j = y ⟨j - 1, by omega⟩ := by
  unfold cut; rw [dif_pos h]

theorem cut_le (M : ℕ) (y : Fin d → ℕ) (hy : InDelta M y) (j : ℕ) : cut M y j ≤ M := by
  unfold cut
  split_ifs with h1 h2
  · exact hy.2 _
  · omega
  · exact le_refl _

theorem cut_mono (M : ℕ) (y : Fin d → ℕ) (hy : InDelta M y) (j : ℕ) (hj : j ≤ d) :
    cut M y j ≤ cut M y (j+1) := by
  rcases Nat.eq_zero_or_pos j with rfl | hj0
  · rw [cut_zero]; exact Nat.zero_le _
  · by_cases hjd : j = d
    · subst hjd; rw [cut_last]; exact cut_le M y hy _
    · rw [cut_mid M y j ⟨hj0, hj⟩, cut_mid M y (j+1) ⟨by omega, by omega⟩]
      apply hy.1
      show j - 1 ≤ j + 1 - 1
      omega

theorem cut_near (M : ℕ) (y y' : Fin d → ℕ) (h1 : ∀ i, y i ≤ y' i) (h2 : ∀ i, y' i ≤ y i + 1)
    (j : ℕ) : cut M y j ≤ cut M y' j ∧ cut M y' j ≤ cut M y j + 1 := by
  unfold cut
  split_ifs with h3 h4
  · exact ⟨h1 _, h2 _⟩
  · omega
  · omega

/-! ## argmax -/

theorem argmax_spec (n : ℕ) (f : ℕ → ℚ) :
    let L := (List.range (n+1)).filter fun j =>
      (List.range (n+1)).all fun j' => decide (f j' ≤ f j)
    L.headD 0 ≤ n ∧ ∀ j' ≤ n, f j' ≤ f (L.headD 0) := by
  intro L
  obtain ⟨j0, hj0, hmax⟩ := Finset.exists_max_image (Finset.range (n+1)) f ⟨0, by simp⟩
  have hmem : j0 ∈ L := by
    simp only [L, List.mem_filter, List.mem_range, List.all_eq_true, decide_eq_true_eq]
    exact ⟨Finset.mem_range.1 hj0, fun j' hj' => hmax j' (Finset.mem_range.2 hj')⟩
  have hne : L ≠ [] := List.ne_nil_of_mem hmem
  obtain ⟨a, l, hal⟩ := List.exists_cons_of_ne_nil hne
  have ha : a ∈ L := by rw [hal]; simp
  rw [hal, List.headD_cons]
  simp only [L, List.mem_filter, List.mem_range, List.all_eq_true, decide_eq_true_eq] at ha
  exact ⟨by omega, fun j' hj' => ha.2 j' (by omega)⟩

theorem cakeLab_spec (D : CakeData) (M : ℕ) (y : Fin d → ℕ) :
    cakeLab D M y ≤ d ∧ ∀ j' ≤ d, pieceQ D M (owner y) y j' ≤ pieceQ D M (owner y) y (cakeLab D M y) :=
  argmax_spec d (fun j => pieceQ D M (owner y) y j)

/-! ## maxLevel -/

theorem le_foldr_max (l : List ℚ) : ∀ x ∈ l, x ≤ l.foldr max 0 := by
  induction l with
  | nil => simp
  | cons a l ih =>
    intro x hx
    simp only [List.foldr_cons]
    rcases List.mem_cons.1 hx with rfl | hx
    · exact le_max_left _ _
    · exact le_trans (ih x hx) (le_max_right _ _)

theorem maxLevel_nonneg (D : CakeData) : 0 ≤ maxLevel D := by
  unfold maxLevel
  induction ((List.finRange D.n).flatMap fun i => (D.densities i).levels) with
  | nil => simp
  | cons a l ih => simp only [List.foldr_cons]; exact le_trans ih (le_max_right _ _)

theorem level_le_maxLevel (D : CakeData) (i : Fin D.n) : ∀ r ∈ (D.densities i).levels, r ≤ maxLevel D := by
  intro r hr
  apply le_foldr_max
  exact List.mem_flatMap.2 ⟨i, List.mem_finRange i, hr⟩


/-! ## vertices -/

theorem vert_zero (R : Room d) (i : Fin d) : R.vert 0 i = R.x i := by simp [Room.vert]

theorem vert_near (R : Room d) (t : ℕ) (i : Fin d) :
    R.vert 0 i ≤ R.vert t i ∧ R.vert t i ≤ R.vert 0 i + 1 := by
  simp only [Room.vert]; split_ifs <;> simp_all

theorem vert_sum (R : Room d) (t : ℕ) (ht : t ≤ d) : ∑ i, R.vert t i = ∑ i, R.x i + t := by
  simp only [Room.vert, Finset.sum_add_distrib]
  congr 1
  rw [Equiv.sum_comp R.π.symm (fun s : Fin d => if s.val < t then 1 else 0)]
  rw [Fin.sum_univ_eq_sum_range (fun k => if k < t then 1 else 0) d, Finset.sum_boole]
  have : (Finset.range d).filter (fun k => k < t) = Finset.range t := by
    ext k; simp; omega
  simp [this]

/-! ## piece values -/

theorem pieceQ_eq (D : CakeData) (M : ℕ) (i : ℕ) (hi : i < D.n) (y : Fin d → ℕ) (j : ℕ) :
    pieceQ D M i y j = valueQ (D.densities ⟨i, hi⟩) ((cut M y j : ℚ) / M) ((cut M y (j+1) : ℚ) / M) := by
  simp [pieceQ, hi]

theorem pieces_sum (D : CakeData) (hD : D.Valid) (M : ℕ) (hM : 1 ≤ M) (i : ℕ) (hi : i < D.n)
    (y : Fin d → ℕ) (hy : InDelta M y) :
    ∑ j ∈ Finset.range (d+1), pieceQ D M i y j = 1 := by
  set dn := D.densities ⟨i, hi⟩
  have hMq : (0 : ℚ) < M := by exact_mod_cast hM
  let c : ℕ → ℚ := fun j => (cut M y j : ℚ) / M
  have hc0 : ∀ j, 0 ≤ c j := fun j => div_nonneg (Nat.cast_nonneg _) hMq.le
  have hcm : ∀ j ≤ d, c j ≤ c (j+1) := fun j hj =>
    div_le_div_of_nonneg_right (by exact_mod_cast cut_mono M y hy j hj) hMq.le
  have hterm : ∀ j ∈ Finset.range (d+1), pieceQ D M i y j = valueQ dn 0 (c (j+1)) - valueQ dn 0 (c j) := by
    intro j hj
    rw [pieceQ_eq D M i hi]
    exact valueQ_split dn _ _ (hc0 j) (hcm j (by simpa [Nat.lt_succ_iff] using hj))
  rw [Finset.sum_congr rfl hterm, Finset.sum_range_sub (fun j => valueQ dn 0 (c j))]
  have h1 : c (d+1) = 1 := by simp only [c]; rw [cut_last]; field_simp
  have h0 : c 0 = 0 := by simp only [c]; rw [cut_zero]; simp
  rw [h1, h0, valueQ_empty, sub_zero]
  have hv := (hD.2 ⟨i, hi⟩).2
  have hc := valueQ_cast dn 0 1
  rw [Rat.cast_zero, Rat.cast_one] at hc
  exact_mod_cast hc.trans hv

theorem owner_lt (y : Fin d → ℕ) : owner y < d + 1 := Nat.mod_lt _ (Nat.succ_pos _)

theorem cake_boundary (D : CakeData) (hD : D.Valid) (hd : D.n = d + 1) (M : ℕ) (hM : 1 ≤ M) :
    Boundary M (cakeLab (d := d) D M) := by
  intro y hy
  obtain ⟨hle, hmax⟩ := cakeLab_spec D M y
  refine ⟨hle, ?_⟩
  intro j hj hcut hlab
  have hi : owner y < D.n := by rw [hd]; exact owner_lt y
  have hsum := pieces_sum D hD M hM (owner y) hi y hy
  obtain ⟨j', hj', hpos⟩ : ∃ j' ∈ Finset.range (d+1), (0 : ℚ) < pieceQ D M (owner y) y j' := by
    by_contra hcon
    push Not at hcon
    have := Finset.sum_nonpos hcon
    linarith
  have hz : pieceQ D M (owner y) y j = 0 := by
    rw [pieceQ_eq D M _ hi, hcut, valueQ_empty]
  have := hmax j' (by simpa [Nat.lt_succ_iff] using hj')
  rw [hlab, hz] at this
  linarith


theorem mod_aux (S i d : ℕ) (hi : i ≤ d) :
    (S + (i + (d+1) - S % (d+1) % (d+1)) % (d+1)) % (d+1) = i := by
  have hr : S % (d+1) < d+1 := Nat.mod_lt _ (Nat.succ_pos _)
  rw [Nat.mod_eq_of_lt hr]
  have key : (S + (i + (d+1) - S % (d+1)) % (d+1)) % (d+1) = (S + (i + (d+1) - S % (d+1))) % (d+1) := by
    rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod]
  rw [key]
  have hdm := Nat.div_add_mod S (d+1)
  have : S + (i + (d+1) - S % (d+1)) = i + (d+1) * (S / (d+1) + 1) := by
    rw [Nat.mul_add]; omega
  rw [this, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (by omega)]

theorem owner_ownedVertex (R : Room d) (i : ℕ) (hi : i ≤ d) :
    owner (R.vert (ownedVertex R i)) = i := by
  have ht : ownedVertex R i ≤ d := by
    unfold ownedVertex; exact Nat.le_of_lt_succ (Nat.mod_lt _ (Nat.succ_pos _))
  unfold owner
  rw [vert_sum R _ ht]
  unfold ownedVertex owner
  rw [vert_sum R 0 (Nat.zero_le _), Nat.add_zero]
  exact mod_aux _ i d hi

theorem pieceQ_near (D : CakeData) (hD : D.Valid) (M : ℕ) (hM : 1 ≤ M) (i : ℕ) (hi : i < D.n)
    (y w : Fin d → ℕ) (hy : InDelta M y) (hw : InDelta M w)
    (h1 : ∀ k, y k ≤ w k) (h2 : ∀ k, w k ≤ y k + 1) (j : ℕ) (hj : j ≤ d) :
    pieceQ D M i w j ≤ pieceQ D M i y j + maxLevel D / M ∧
      pieceQ D M i y j ≤ pieceQ D M i w j + maxLevel D / M := by
  set dn := D.densities ⟨i, hi⟩
  have hwf := (hD.2 ⟨i, hi⟩).1
  have hMq : (0 : ℚ) < M := by exact_mod_cast hM
  set L := maxLevel D
  have hL0 := maxLevel_nonneg D
  have hLl := level_le_maxLevel D ⟨i, hi⟩
  let cy : ℕ → ℚ := fun k => (cut M y k : ℚ) / M
  let cw : ℕ → ℚ := fun k => (cut M w k : ℚ) / M
  have hcy0 : ∀ k, 0 ≤ cy k := fun k => div_nonneg (Nat.cast_nonneg _) hMq.le
  have hcw0 : ∀ k, 0 ≤ cw k := fun k => div_nonneg (Nat.cast_nonneg _) hMq.le
  have hyw : ∀ k, cy k ≤ cw k ∧ cw k ≤ cy k + 1 / M := by
    intro k
    obtain ⟨a, b⟩ := cut_near M y w h1 h2 k
    simp only [cy, cw]
    constructor
    · exact div_le_div_of_nonneg_right (by exact_mod_cast a) hMq.le
    · rw [← add_div]; exact div_le_div_of_nonneg_right (by exact_mod_cast b) hMq.le
  have hG : ∀ k, 0 ≤ valueQ dn 0 (cw k) - valueQ dn 0 (cy k) ∧
      valueQ dn 0 (cw k) - valueQ dn 0 (cy k) ≤ L / M := by
    intro k
    rw [← valueQ_split dn _ _ (hcy0 k) (hyw k).1]
    refine ⟨valueQ_nonneg dn hwf _ _, ?_⟩
    have := valueQ_le dn hwf L hL0 hLl _ _ (hyw k).1
    have h3 : L * (cw k - cy k) ≤ L * (1 / M) :=
      mul_le_mul_of_nonneg_left (by linarith [(hyw k).2]) hL0
    rw [mul_one_div] at h3
    linarith
  have hcym : cy j ≤ cy (j+1) := div_le_div_of_nonneg_right (by exact_mod_cast cut_mono M y hy j hj) hMq.le
  have hcwm : cw j ≤ cw (j+1) := div_le_div_of_nonneg_right (by exact_mod_cast cut_mono M w hw j hj) hMq.le
  rw [pieceQ_eq D M i hi, pieceQ_eq D M i hi]
  change valueQ dn (cw j) (cw (j+1)) ≤ valueQ dn (cy j) (cy (j+1)) + L / M ∧
    valueQ dn (cy j) (cy (j+1)) ≤ valueQ dn (cw j) (cw (j+1)) + L / M
  rw [valueQ_split dn _ _ (hcw0 j) hcwm, valueQ_split dn _ _ (hcy0 j) hcym]
  have a := hG j
  have b := hG (j+1)
  constructor <;> linarith [a.1, a.2, b.1, b.2]


theorem room_answer (D : CakeData) (hD : D.Valid) (hd : D.n = d + 1) (M : ℕ) (hM : 1 ≤ M)
    (e : ℚ) (he : 0 < e) (hMe : 4 * maxLevel D ≤ e * M)
    (R : Room d) (hR : R.Complete M (cakeLab D M)) :
    ∃ T : Allocation ℚ D.n,
      (∀ j : Fin (D.n+1), T.cuts j = roomCuts M R ⟨j.val, by omega⟩) ∧
      (∀ i : Fin D.n, (T.assign i).val = roomAssign D M R i.val) ∧
      CakeAnswer D e T := by
  obtain ⟨n, dens⟩ := D
  dsimp only at hd
  subst hd
  obtain ⟨⟨hk, hfix, hΔ, _⟩, hkd, hall⟩ := hR
  have hB := cake_boundary ⟨d+1, dens⟩ hD rfl M hM
  have hΔ' : ∀ t ≤ d, InDelta M (R.vert t) := fun t ht => hΔ t (by omega)
  let f : Fin (d+1) → Fin (d+1) := fun t =>
    ⟨cakeLab ⟨d+1, dens⟩ M (R.vert t), Nat.lt_succ_of_le (hB _ (hΔ' t (Nat.le_of_lt_succ t.2))).1⟩
  have hfs : Function.Surjective f := by
    intro c
    have := hall c.val (Nat.le_of_lt_succ c.2)
    simp only [Room.labels, hkd, List.mem_map, List.mem_range] at this
    obtain ⟨t, ht, htc⟩ := this
    exact ⟨⟨t, ht⟩, Fin.ext htc⟩
  have hfi : Function.Injective f := Finite.injective_iff_surjective.2 hfs
  let ov : Fin (d+1) → Fin (d+1) := fun i => ⟨ownedVertex R i.val, Nat.mod_lt _ (Nat.succ_pos _)⟩
  have hovi : Function.Injective ov := by
    intro a b hab
    have ha := owner_ownedVertex R a.val (Nat.le_of_lt_succ a.2)
    have hb := owner_ownedVertex R b.val (Nat.le_of_lt_succ b.2)
    have : ownedVertex R a.val = ownedVertex R b.val := congrArg Fin.val hab
    rw [this] at ha; exact Fin.ext (ha.symm.trans hb)
  let σ := f ∘ ov
  have hσ : Function.Bijective σ := Finite.injective_iff_bijective.1 (hfi.comp hovi)
  refine ⟨⟨fun j => roomCuts M R ⟨j.val, j.2⟩, Equiv.ofBijective σ hσ⟩,
    fun j => rfl, fun i => rfl, ?_⟩
  have hMq : (0 : ℚ) < M := by exact_mod_cast hM
  have hv0 : InDelta M (R.vert 0) := hΔ' 0 (Nat.zero_le _)
  refine ⟨⟨?_, ?_, ?_⟩, ?_⟩
  · simp [Allocation.realize, roomCuts, cut_zero]
  · simp only [Allocation.realize, roomCuts]
    rw [cut_last]; push_cast; field_simp
  · simp only [Allocation.realize]
    apply Fin.monotone_iff_le_succ.2
    intro i
    simp only [roomCuts, Fin.val_castSucc, Fin.val_succ]
    exact_mod_cast div_le_div_of_nonneg_right
      (by exact_mod_cast cut_mono M (R.vert 0) hv0 i.val (Nat.le_of_lt_succ i.2)) hMq.le
  · intro i j
    simp only [Allocation.realize, roomCuts, Fin.val_castSucc, Fin.val_succ]
    have hi : i.val < (⟨d+1, dens⟩ : CakeData).n := i.2
    have hdi : dens i = (⟨d+1, dens⟩ : CakeData).densities ⟨i.val, hi⟩ := rfl
    rw [hdi]
    have cv : ∀ a b : ℕ, (dens i).value (((a : ℚ) / M : ℚ) : ℝ) (((b : ℚ) / M : ℚ) : ℝ) =
        ((valueQ (dens i) ((a : ℚ) / M) ((b : ℚ) / M) : ℚ) : ℝ) := fun a b => (valueQ_cast _ _ _).symm
    rw [hdi] at cv
    rw [cv, cv]
    rw [← pieceQ_eq _ M i.val hi, ← pieceQ_eq _ M i.val hi]
    -- the rational inequality
    set t := ownedVertex R i.val with ht
    have htd : t ≤ d := Nat.le_of_lt_succ (Nat.mod_lt _ (Nat.succ_pos _))
    have how : owner (R.vert t) = i.val := owner_ownedVertex R i.val (Nat.le_of_lt_succ i.2)
    have hσi : ((Equiv.ofBijective σ hσ) i).val = cakeLab ⟨d+1, dens⟩ M (R.vert t) := rfl
    obtain ⟨_, hmax⟩ := cakeLab_spec (⟨d+1, dens⟩ : CakeData) M (R.vert t)
    rw [how] at hmax
    have hw := hΔ' t htd
    have h1 : ∀ k, R.vert 0 k ≤ R.vert t k := fun k => (vert_near R t k).1
    have h2 : ∀ k, R.vert t k ≤ R.vert 0 k + 1 := fun k => (vert_near R t k).2
    have nσ := pieceQ_near _ hD M hM i.val hi _ _ hv0 hw h1 h2 _
      (Nat.le_of_lt_succ ((Equiv.ofBijective σ hσ) i).2)
    have nj := pieceQ_near _ hD M hM i.val hi _ _ hv0 hw h1 h2 j.val (Nat.le_of_lt_succ j.2)
    have hm := hmax j.val (Nat.le_of_lt_succ j.2)
    rw [← hσi] at hm
    have hL0 := maxLevel_nonneg (⟨d+1, dens⟩ : CakeData)
    have hLM : maxLevel (⟨d+1, dens⟩ : CakeData) / M ≤ e / 4 := by
      rw [div_le_div_iff₀ hMq (by norm_num)]; linarith
    have key : pieceQ ⟨d+1, dens⟩ M i.val (R.vert 0) j.val - e ≤
        pieceQ ⟨d+1, dens⟩ M i.val (R.vert 0) ((Equiv.ofBijective σ hσ) i).val := by
      linarith [nσ.1, nσ.2, nj.1, nj.2]
    exact_mod_cast key

end ContiguousCake597.Approximate.MEM

open ContiguousCake597.Approximate ContiguousCake597.Approximate.MEM in
theorem solution {d : ℕ} (D : CakeData) (hD : D.Valid) (hd : D.n = d + 1) (M : ℕ) (hM : 1 ≤ M)
    (e : ℚ) (he : 0 < e) (hMe : 4 * maxLevel D ≤ e * M)
    (R : Room d) (hR : R.Complete M (cakeLab D M)) :
    ∃ T : Allocation ℚ D.n,
      (∀ j : Fin (D.n+1), T.cuts j = roomCuts M R ⟨j.val, by omega⟩) ∧
      (∀ i : Fin D.n, (T.assign i).val = roomAssign D M R i.val) ∧
      CakeAnswer D e T :=
  room_answer D hD hd M hM e he hMe R hR
