-- Prove2me | solution 1 for NetworkEquilibriumCLS.LinearNash.CLSPPAD.room_answer
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-28T12:00:05.688305+00:00
-- url     : https://prove2.me/submissions/e3bfbdde-e4e2-4887-bd89-4f96bee3f38b

import Definitions.hex_a7.hex_d5.Def_NetworkEquilibriumCLS_LinearNash_CLSPPAD

set_option autoImplicit false

namespace CLSPPADMath
open NetworkEquilibriumCLS.LinearNash NetworkEquilibriumCLS.LinearNash.CLSPPAD
open ContiguousCake597.Approximate.MEM

def lst (y : Fin 3 → ℕ) : List ℕ := (List.finRange 3).map y

theorem lst_length (y : Fin 3 → ℕ) : (lst y).length = 3 := by simp [lst]

theorem lst_getD (y : Fin 3 → ℕ) (i : ℕ) : (lst y).getD i 0 = if h : i < 3 then y ⟨i, h⟩ else 0 := by
  unfold lst
  split_ifs with h
  · rw [List.getD_eq_getElem _ _ (by simpa using h)]
    simp
  · rw [List.getD_eq_default _ _ (by simp; omega)]

theorem getD_map_range (n i : ℕ) (f : ℕ → ℚ) :
    ((List.range n).map f).getD i 0 = if i < n then f i else 0 := by
  split_ifs with h
  · rw [List.getD_eq_getElem _ _ (by simpa using h)]
    simp
  · rw [List.getD_eq_default _ _ (by simp; omega)]

theorem cutN_lst (M : ℕ) (y : Fin 3 → ℕ) (j : ℕ) : cutN M (lst y) j = cut M y j := by
  unfold cutN cut
  rw [lst_length]
  split_ifs with h1 h2
  · rw [lst_getD, dif_pos (by omega)]
  · rfl
  · rfl

theorem clipQ_bounds (q : ℚ) : 0 ≤ clipQ q ∧ clipQ q ≤ 1 := by
  unfold clipQ
  constructor
  · exact le_max_left _ _
  · exact max_le (by norm_num) (min_le_left _ _)

theorem gq_length (s : List Bool) (x : List ℚ) : (gq s x).length = 3 := by simp [gq]

theorem gq_getD (s : List Bool) (x : List ℚ) (i : ℕ) :
    0 ≤ (gq s x).getD i 0 ∧ (gq s x).getD i 0 ≤ 1 := by
  unfold gq
  rw [getD_map_range]
  split_ifs
  · exact clipQ_bounds _
  · exact ⟨le_refl _, by norm_num⟩

theorem pt_length (s : List Bool) (y : List ℕ) : (pt s y).length = 3 := by simp [pt]

theorem pt_getD (s : List Bool) (y : List ℕ) (i : ℕ) (hi : i < 3) :
    (pt s y).getD i 0 = min 1 (4 * (pc (Mof s) y i : ℚ) / (Mof s : ℚ)) := by
  unfold pt
  rw [getD_map_range, if_pos hi]

theorem Mof_pos (s : List Bool) : (0 : ℚ) < (Mof s : ℚ) := by
  unfold Mof; positivity

theorem pt_bounds (s : List Bool) (y : List ℕ) (i : ℕ) :
    0 ≤ (pt s y).getD i 0 ∧ (pt s y).getD i 0 ≤ 1 := by
  by_cases hi : i < 3
  · rw [pt_getD s y i hi]
    have hM := Mof_pos s
    exact ⟨le_min (by norm_num) (by positivity), min_le_left _ _⟩
  · unfold pt
    rw [getD_map_range, if_neg hi]
    exact ⟨le_refl _, by norm_num⟩

theorem ofFn_getD3 (l : List ℚ) (hl : l.length = 3) : List.ofFn (fun i : Fin 3 => l.getD i 0) = l := by
  apply List.ext_getElem (by simp [hl])
  intro n h1 h2
  rw [List.getElem_ofFn]
  exact List.getD_eq_getElem _ _ h2

/-- Sum of the embedded coordinates. -/
theorem emb_sum (M : ℕ) (z : List ℚ) :
    emb M z 0 + emb M z 1 + emb M z 2 + emb M z 3 = M := by
  simp only [emb]
  norm_num
  ring

theorem emb_nonneg (M : ℕ) (z : List ℚ) (hz : ∀ i, 0 ≤ z.getD i 0 ∧ z.getD i 0 ≤ 1) (j : ℕ) :
    0 ≤ emb M z j := by
  unfold emb
  have h0 := hz 0; have h1 := hz 1; have h2 := hz 2; have hj := hz j
  have hM : (0 : ℚ) ≤ M := by positivity
  split_ifs
  · have := mul_nonneg hM hj.1; linarith
  · have : 0 ≤ 1 - (z.getD 0 0 + z.getD 1 0 + z.getD 2 0) / 4 := by linarith
    exact mul_nonneg hM this

/-- Pieces of a monotone grid point, as rationals. -/
theorem pc_eq (M : ℕ) (y : Fin 3 → ℕ) (hy : InDelta M y) (j : ℕ) (hj : j ≤ 3) :
    (pc M (lst y) j : ℚ) = (cut M y (j + 1) : ℚ) - (cut M y j : ℚ) := by
  unfold pc
  rw [cutN_lst, cutN_lst]
  have hmono : cut M y j ≤ cut M y (j + 1) := by
    obtain ⟨hm, hle⟩ := hy
    unfold cut
    interval_cases j
    · simp
    · simp; exact hm (by decide)
    · simp; exact hm (by decide)
    · simp; exact hle _
  push_cast [hmono]
  ring

theorem pc_sum (M : ℕ) (y : Fin 3 → ℕ) (hy : InDelta M y) :
    (pc M (lst y) 0 : ℚ) + pc M (lst y) 1 + pc M (lst y) 2 + pc M (lst y) 3 = M := by
  rw [pc_eq M y hy 0 (by norm_num), pc_eq M y hy 1 (by norm_num), pc_eq M y hy 2 (by norm_num),
    pc_eq M y hy 3 (by norm_num)]
  simp [cut]


/-- The labelling test. -/
def T (s : List Bool) (y : List ℕ) (j : ℕ) : Bool :=
  decide (0 < pc (Mof s) y j) && decide (emb (Mof s) (gq s (pt s y)) j ≤ (pc (Mof s) y j : ℚ))

theorem labCLS_eq (s : List Bool) (y : List ℕ) : labCLS s y = ((List.range 4).filter (T s y)).headD 0 := rfl

theorem label_mem (s : List Bool) (y : Fin 3 → ℕ) (hy : InDelta (Mof s) y) :
    labCLS s (lst y) < 4 ∧ 0 < pc (Mof s) (lst y) (labCLS s (lst y)) ∧
      emb (Mof s) (gq s (pt s (lst y))) (labCLS s (lst y)) ≤ (pc (Mof s) (lst y) (labCLS s (lst y)) : ℚ) := by
  set M := Mof s with hMdef
  set z := gq s (pt s (lst y)) with hz
  have hzb : ∀ i, 0 ≤ z.getD i 0 ∧ z.getD i 0 ≤ 1 := fun i => gq_getD s _ i
  have hne : (List.range 4).filter (T s (lst y)) ≠ [] := by
    intro hnil
    rw [List.filter_eq_nil_iff] at hnil
    have hge : ∀ j < 4, (pc M (lst y) j : ℚ) ≤ emb M z j ∧
        ((0 : ℚ) < pc M (lst y) j → (pc M (lst y) j : ℚ) < emb M z j) := by
      intro j hj
      have h := hnil j (List.mem_range.mpr hj)
      simp only [T, Bool.and_eq_true, decide_eq_true_eq, not_and, not_le] at h
      by_cases hp : 0 < pc M (lst y) j
      · have := h hp
        exact ⟨this.le, fun _ => this⟩
      · have h0 : pc M (lst y) j = 0 := by omega
        rw [h0]
        exact ⟨by simpa using emb_nonneg M z hzb j, fun h => by simp at h⟩
    have hs := pc_sum M y hy
    have he := emb_sum M z
    have hMpos : (0 : ℚ) < M := Mof_pos s
    obtain ⟨a0, b0⟩ := hge 0 (by norm_num)
    obtain ⟨a1, b1⟩ := hge 1 (by norm_num)
    obtain ⟨a2, b2⟩ := hge 2 (by norm_num)
    obtain ⟨a3, b3⟩ := hge 3 (by norm_num)
    have hp : ∀ j, (0 : ℚ) ≤ pc M (lst y) j := fun j => by positivity
    by_cases c0 : (0 : ℚ) < pc M (lst y) 0
    · have := b0 c0; linarith
    by_cases c1 : (0 : ℚ) < pc M (lst y) 1
    · have := b1 c1; linarith
    by_cases c2 : (0 : ℚ) < pc M (lst y) 2
    · have := b2 c2; linarith
    by_cases c3 : (0 : ℚ) < pc M (lst y) 3
    · have := b3 c3; linarith
    have := hp 0; have := hp 1; have := hp 2; have := hp 3
    linarith
  rw [labCLS_eq]
  obtain ⟨a, l, hl⟩ := List.exists_cons_of_ne_nil hne
  have hmem : a ∈ (List.range 4).filter (T s (lst y)) := by rw [hl]; exact List.mem_cons_self
  rw [hl, List.headD_cons]
  rw [List.mem_filter] at hmem
  obtain ⟨h1, h2⟩ := hmem
  simp only [T, Bool.and_eq_true, decide_eq_true_eq] at h2
  exact ⟨List.mem_range.mp h1, h2⟩

/-- The Sperner boundary condition. -/
theorem boundary (s : List Bool) : Boundary (Mof s) (fun y : Fin 3 → ℕ => labCLS s (lst y)) := by
  intro y hy
  obtain ⟨h1, h2, -⟩ := label_mem s y hy
  dsimp only
  refine ⟨by omega, ?_⟩
  intro j _ hcut hlab
  rw [hlab] at h2
  unfold pc at h2
  rw [cutN_lst, cutN_lst, hcut] at h2
  omega


/-! ### Estimates in a complete room -/

theorem vert_cut (M : ℕ) (R : Room 3) (b k : ℕ) :
    cut M (R.vert 0) k ≤ cut M (R.vert b) k ∧ cut M (R.vert b) k ≤ cut M (R.vert 0) k + 1 := by
  unfold cut Room.vert
  split_ifs <;> omega

theorem pc_diff (M : ℕ) (R : Room 3) (b j : ℕ) (hb : InDelta M (R.vert b)) (h0 : InDelta M (R.vert 0))
    (hj : j ≤ 3) : |(pc M (lst (R.vert b)) j : ℚ) - pc M (lst (R.vert 0)) j| ≤ 1 := by
  rw [pc_eq M _ hb j hj, pc_eq M _ h0 j hj]
  obtain ⟨a1, a2⟩ := vert_cut M R b j
  obtain ⟨c1, c2⟩ := vert_cut M R b (j + 1)
  have a1' : ((cut M (R.vert 0) j : ℕ) : ℚ) ≤ cut M (R.vert b) j := by exact_mod_cast a1
  have a2' : ((cut M (R.vert b) j : ℕ) : ℚ) ≤ cut M (R.vert 0) j + 1 := by exact_mod_cast a2
  have c1' : ((cut M (R.vert 0) (j + 1) : ℕ) : ℚ) ≤ cut M (R.vert b) (j + 1) := by exact_mod_cast c1
  have c2' : ((cut M (R.vert b) (j + 1) : ℕ) : ℚ) ≤ cut M (R.vert 0) (j + 1) + 1 := by exact_mod_cast c2
  rw [abs_le]
  constructor <;> linarith

theorem pt_diff (s : List Bool) (R : Room 3) (b i : ℕ) (hb : InDelta (Mof s) (R.vert b))
    (h0 : InDelta (Mof s) (R.vert 0)) (hi : i < 3) :
    |(pt s (lst (R.vert b))).getD i 0 - (pt s (lst (R.vert 0))).getD i 0| ≤ 4 / (Mof s : ℚ) := by
  rw [pt_getD _ _ _ hi, pt_getD _ _ _ hi]
  have hd := pc_diff (Mof s) R b i hb h0 (by omega)
  have hM := Mof_pos s
  set P := (pc (Mof s) (lst (R.vert b)) i : ℚ)
  set P' := (pc (Mof s) (lst (R.vert 0)) i : ℚ)
  calc |min 1 (4 * P / Mof s) - min 1 (4 * P' / Mof s)| ≤ |4 * P / Mof s - 4 * P' / Mof s| := by
        have := abs_min_sub_min_le_max (1 : ℚ) (4 * P / Mof s) 1 (4 * P' / Mof s)
        simpa using this
    _ = 4 * |P - P'| / Mof s := by
        rw [show 4 * P / (Mof s : ℚ) - 4 * P' / Mof s = 4 * (P - P') / Mof s by ring, abs_div, abs_mul,
          abs_of_pos hM]
        norm_num
    _ ≤ 4 * 1 / Mof s := by gcongr
    _ = 4 / Mof s := by ring

theorem dist3_le (x z : List ℚ) (r : ℚ) (h : ∀ i < 3, |x.getD i 0 - z.getD i 0| ≤ r) : dist3 x z ≤ r := by
  unfold dist3
  exact max_le (h 0 (by norm_num)) (max_le (h 1 (by norm_num)) (h 2 (by norm_num)))

theorem le_dist3 (x z : List ℚ) (i : ℕ) (hi : i < 3) : |x.getD i 0 - z.getD i 0| ≤ dist3 x z := by
  unfold dist3
  interval_cases i
  · exact le_max_left _ _
  · exact (le_max_left _ _).trans (le_max_right _ _)
  · exact (le_max_right _ _).trans (le_max_right _ _)

theorem emb_diff (M : ℕ) (z z' : List ℚ) (d : ℚ) (h : ∀ i < 3, |z.getD i 0 - z'.getD i 0| ≤ d) (j : ℕ) :
    |emb M z j - emb M z' j| ≤ 3 * M * d / 4 := by
  have hM : (0 : ℚ) ≤ M := by positivity
  have h0 := h 0 (by norm_num)
  have h1 := h 1 (by norm_num)
  have h2 := h 2 (by norm_num)
  have hd : 0 ≤ d := (abs_nonneg _).trans h0
  unfold emb
  split_ifs with hj
  · have := h j hj
    rw [show (M : ℚ) * z.getD j 0 / 4 - M * z'.getD j 0 / 4 = M / 4 * (z.getD j 0 - z'.getD j 0) by ring,
      abs_mul, abs_of_nonneg (by positivity)]
    calc (M : ℚ) / 4 * |z.getD j 0 - z'.getD j 0| ≤ M / 4 * d := mul_le_mul_of_nonneg_left this (by positivity)
      _ ≤ 3 * M * d / 4 := by nlinarith
  · rw [show (M : ℚ) * (1 - (z.getD 0 0 + z.getD 1 0 + z.getD 2 0) / 4) -
        M * (1 - (z'.getD 0 0 + z'.getD 1 0 + z'.getD 2 0) / 4) =
        M / 4 * ((z'.getD 0 0 - z.getD 0 0) + (z'.getD 1 0 - z.getD 1 0) + (z'.getD 2 0 - z.getD 2 0)) by ring,
      abs_mul, abs_of_nonneg (by positivity)]
    have ht := abs_add_three (z'.getD 0 0 - z.getD 0 0) (z'.getD 1 0 - z.getD 1 0) (z'.getD 2 0 - z.getD 2 0)
    rw [abs_sub_comm (z'.getD 0 0), abs_sub_comm (z'.getD 1 0), abs_sub_comm (z'.getD 2 0)] at ht
    calc (M : ℚ) / 4 * |(z'.getD 0 0 - z.getD 0 0) + (z'.getD 1 0 - z.getD 1 0) + (z'.getD 2 0 - z.getD 2 0)|
        ≤ M / 4 * (d + d + d) := mul_le_mul_of_nonneg_left (by linarith) (by positivity)
      _ = 3 * M * d / 4 := by ring

theorem min_one_sub (t g : ℚ) (ht : 0 ≤ t) (hg0 : 0 ≤ g) (hg1 : g ≤ 1) : |min 1 t - g| ≤ |t - g| := by
  by_cases h : t ≤ 1
  · rw [min_eq_right h]
  · rw [min_eq_left (le_of_lt (not_le.mp h)), abs_of_nonneg (by linarith), abs_of_nonneg (by linarith)]
    linarith


/-- In a complete room without Lipschitz violations of `g` at vertex 0, the point of vertex 0
is an approximate fixed point of `g`. -/
theorem fixed_point_bound (s : List Bool) (L : ℚ) (hL : 0 ≤ L) (R : Room 3)
    (hc : R.Complete (Mof s) (fun y : Fin 3 → ℕ => labCLS s (lst y)))
    (hng : ∀ b, 1 ≤ b → b ≤ 3 →
      dist3 (gq s (pt s (lst (R.vert 0)))) (gq s (pt s (lst (R.vert b)))) ≤
        L * dist3 (pt s (lst (R.vert 0))) (pt s (lst (R.vert b)))) :
    dist3 (pt s (lst (R.vert 0))) (gq s (pt s (lst (R.vert 0)))) ≤ (36 * L + 12) / (Mof s : ℚ) := by
  set M := Mof s with hMdef
  have hM : (0 : ℚ) < M := Mof_pos s
  obtain ⟨⟨-, -, hvalid, -⟩, hk, hall⟩ := hc
  have hval : ∀ j ≤ 3, InDelta M (R.vert j) := fun j hj => hvalid j (by omega)
  set X : ℕ → List ℚ := fun b => pt s (lst (R.vert b)) with hX
  set G : ℕ → List ℚ := fun b => gq s (X b) with hG
  set P : ℕ → ℕ → ℚ := fun b j => (pc M (lst (R.vert b)) j : ℚ) with hP
  -- distances between vertex points
  have hXd : ∀ b ≤ 3, dist3 (X 0) (X b) ≤ 4 / M := by
    intro b hb
    apply dist3_le
    intro i hi
    rw [abs_sub_comm]
    exact pt_diff s R b i (hval b hb) (hval 0 (by norm_num)) hi
  have hGd : ∀ b ≤ 3, ∀ i < 3, |(G b).getD i 0 - (G 0).getD i 0| ≤ 4 * L / M := by
    intro b hb i hi
    rcases Nat.eq_zero_or_pos b with rfl | hb1
    · rw [sub_self, abs_zero]; positivity
    · rw [abs_sub_comm]
      calc |(G 0).getD i 0 - (G b).getD i 0| ≤ dist3 (G 0) (G b) := le_dist3 _ _ i hi
        _ ≤ L * dist3 (X 0) (X b) := hng b hb1 hb
        _ ≤ L * (4 / M) := mul_le_mul_of_nonneg_left (hXd b hb) hL
        _ = 4 * L / M := by ring
  have hEd : ∀ b ≤ 3, ∀ j, emb M (G 0) j ≤ emb M (G b) j + 3 * L := by
    intro b hb j
    have := emb_diff M (G b) (G 0) (4 * L / M) (hGd b hb) j
    have e : 3 * (M : ℚ) * (4 * L / M) / 4 = 3 * L := by field_simp
    rw [e, abs_le] at this
    linarith
  -- each label is carried by some vertex
  have hlabv : ∀ c ≤ 3, emb M (G 0) c ≤ P 0 c + (3 * L + 1) := by
    intro c hc3
    have hm := hall c hc3
    unfold Room.labels at hm
    rw [hk] at hm
    obtain ⟨b, hbr, hbc⟩ := List.mem_map.mp hm
    have hb : b ≤ 3 := by have := List.mem_range.mp hbr; omega
    obtain ⟨-, -, hle⟩ := label_mem s (R.vert b) (hval b hb)
    simp only at hbc
    rw [hbc] at hle
    have hpd := pc_diff M R b c (hval b hb) (hval 0 (by norm_num)) hc3
    rw [abs_le] at hpd
    have := hEd b hb c
    simp only [hP, hG, hX] at hle this ⊢
    linarith
  have hsum := emb_sum M (G 0)
  have hpsum := pc_sum M (R.vert 0) (hval 0 (by norm_num))
  have l0 := hlabv 0 (by norm_num)
  have l1 := hlabv 1 (by norm_num)
  have l2 := hlabv 2 (by norm_num)
  have l3 := hlabv 3 (by norm_num)
  simp only [hP] at l0 l1 l2 l3
  apply dist3_le
  intro i hi
  have hgb := gq_getD s (X 0) i
  rw [pt_getD s _ i hi]
  have hemb : emb M (G 0) i = M * (G 0).getD i 0 / 4 := by unfold emb; rw [if_pos hi]
  have hDi : |emb M (G 0) i - P 0 i| ≤ 3 * (3 * L + 1) := by
    rw [abs_le]
    interval_cases i <;> constructor <;> simp only [hP] <;> linarith
  have hpos : (0 : ℚ) ≤ 4 * (pc M (lst (R.vert 0)) i : ℚ) / M := by positivity
  calc |min 1 (4 * (pc M (lst (R.vert 0)) i : ℚ) / M) - (gq s (pt s (lst (R.vert 0)))).getD i 0|
      ≤ |4 * (pc M (lst (R.vert 0)) i : ℚ) / M - (gq s (pt s (lst (R.vert 0)))).getD i 0| :=
        min_one_sub _ _ hpos hgb.1 hgb.2
    _ = 4 / M * |emb M (G 0) i - P 0 i| := by
        rw [hemb]
        simp only [hP, hG, hX]
        have e : 4 * (pc M (lst (R.vert 0)) i : ℚ) / M - (gq s (pt s (lst (R.vert 0)))).getD i 0 =
            -(4 / M * (M * (gq s (pt s (lst (R.vert 0)))).getD i 0 / 4 - (pc M (lst (R.vert 0)) i : ℚ))) := by
          field_simp
          ring
        rw [e, abs_neg, abs_mul, abs_of_pos (show (0 : ℚ) < 4 / M by positivity)]
    _ ≤ 4 / M * (3 * (3 * L + 1)) := mul_le_mul_of_nonneg_left hDi (by positivity)
    _ = (36 * L + 12) / M := by ring


theorem encList_eq (l : List ℚ) (hl : l.length = 3) :
    encList encRat l = encVector (fun i : Fin 3 => l.getD i 0) := by
  unfold encVector
  rw [ofFn_getD3 l hl]

theorem room_answer_aux (s : List Bool) (hL : 0 < lipOf s)
    (hεM : lipOf s * (36 * lipOf s + 12) ≤ epsOf s * (Mof s : ℚ))
    (R : Room 3) (hc : R.Complete (Mof s) (fun y : Fin 3 → ℕ => labCLS s (lst y))) :
    let t := ansCLS s ((List.range 4).map fun j => lst (R.vert j))
    (∃ z : Fin 3 → ℚ, t = false :: encVector z ∧ (∀ i, 0 ≤ z i ∧ z i ≤ 1) ∧
        pq s (List.ofFn z) - epsOf s ≤ pq s (gq s (List.ofFn z))) ∨
    (∃ (z w : Fin 3 → ℚ) (which : Bool), t = true :: which :: (encVector z ++ encVector w) ∧
        (∀ i, 0 ≤ z i ∧ z i ≤ 1) ∧ (∀ i, 0 ≤ w i ∧ w i ≤ 1) ∧
        lipOf s * dist3 (List.ofFn z) (List.ofFn w) <
          (if which then dist3 (gq s (List.ofFn z)) (gq s (List.ofFn w))
           else |pq s (List.ofFn z) - pq s (List.ofFn w)|)) := by
  intro t
  set vs := (List.range 4).map fun j => lst (R.vert j) with hvs
  have hget : ∀ b < 4, vs.getD b [] = lst (R.vert b) := by
    intro b hb
    rw [hvs, List.getD_eq_getElem _ _ (by simpa using hb)]
    simp
  have ht : t = ansCLS s vs := rfl
  dsimp only [ansCLS] at ht
  rw [hget 0 (by norm_num)] at ht
  set x0 := pt s (lst (R.vert 0)) with hx0
  set bad := (List.range 3).filter fun b => decide (lipOf s * dist3 x0 (pt s (vs.getD (b + 1) [])) <
    dist3 (gq s x0) (gq s (pt s (vs.getD (b + 1) [])))) with hbad
  by_cases hb : bad = []
  · rw [if_pos hb] at ht
    by_cases hp : pq s x0 - epsOf s ≤ pq s (gq s x0)
    · rw [if_pos hp] at ht
      left
      refine ⟨fun i => x0.getD i 0, ?_, fun i => pt_bounds s _ i, ?_⟩
      · rw [ht, encList_eq x0 (pt_length _ _)]
      · rw [ofFn_getD3 x0 (pt_length _ _)]; exact hp
    · rw [if_neg hp] at ht
      right
      refine ⟨fun i => x0.getD i 0, fun i => (gq s x0).getD i 0, false, ?_, fun i => pt_bounds s _ i,
        fun i => gq_getD s _ i, ?_⟩
      · rw [ht, encList_eq x0 (pt_length _ _), encList_eq (gq s x0) (gq_length _ _)]
      · rw [ofFn_getD3 x0 (pt_length _ _), ofFn_getD3 _ (gq_length _ _)]
        simp only [Bool.false_eq_true, if_false]
        have hng : ∀ b, 1 ≤ b → b ≤ 3 → dist3 (gq s x0) (gq s (pt s (lst (R.vert b)))) ≤
            lipOf s * dist3 x0 (pt s (lst (R.vert b))) := by
          intro b hb1 hb3
          have hmem : b - 1 ∉ bad := by rw [hb]; simp
          rw [hbad, List.mem_filter] at hmem
          have h2 : ¬ (lipOf s * dist3 x0 (pt s (vs.getD (b - 1 + 1) [])) <
              dist3 (gq s x0) (gq s (pt s (vs.getD (b - 1 + 1) [])))) := by
            intro hcon
            exact hmem ⟨List.mem_range.mpr (by omega), by simpa using hcon⟩
          rw [show b - 1 + 1 = b by omega, hget b (by omega)] at h2
          exact not_lt.mp h2
        have hfp := fixed_point_bound s (lipOf s) hL.le R hc hng
        have hM := Mof_pos s
        have h1 : lipOf s * dist3 x0 (gq s x0) ≤ epsOf s := by
          calc lipOf s * dist3 x0 (gq s x0) ≤ lipOf s * ((36 * lipOf s + 12) / Mof s) :=
                mul_le_mul_of_nonneg_left hfp hL.le
            _ = lipOf s * (36 * lipOf s + 12) / Mof s := by ring
            _ ≤ epsOf s * Mof s / Mof s := div_le_div_of_nonneg_right hεM hM.le
            _ = epsOf s := by field_simp
        rw [not_le] at hp
        have hd0 : 0 ≤ dist3 x0 (gq s x0) := (abs_nonneg _).trans (le_dist3 _ _ 0 (by norm_num))
        have := mul_nonneg hL.le hd0
        rw [abs_of_pos (by linarith)]
        linarith
  · rw [if_neg hb] at ht
    right
    obtain ⟨a, l, hl⟩ := List.exists_cons_of_ne_nil hb
    have hmem : a ∈ bad := by rw [hl]; exact List.mem_cons_self
    have hhead : bad.headD 0 = a := by rw [hl]; rfl
    rw [hhead] at ht
    rw [hbad, List.mem_filter] at hmem
    obtain ⟨ha3, hlt⟩ := hmem
    have ha3' := List.mem_range.mp ha3
    simp only [decide_eq_true_eq] at hlt
    rw [hget (a + 1) (by omega)] at hlt ht
    refine ⟨fun i => x0.getD i 0, fun i => (pt s (lst (R.vert (a + 1)))).getD i 0, true, ?_,
      fun i => pt_bounds s _ i, fun i => pt_bounds s _ i, ?_⟩
    · rw [ht, encList_eq x0 (pt_length _ _), encList_eq _ (pt_length _ _)]
    · rw [ofFn_getD3 x0 (pt_length _ _), ofFn_getD3 _ (pt_length _ _), if_pos rfl]
      exact hlt

end CLSPPADMath

open NetworkEquilibriumCLS.LinearNash NetworkEquilibriumCLS.LinearNash.CLSPPAD
  ContiguousCake597.Approximate.MEM in
theorem solution (s : List Bool) :
    Boundary (Mof s) (fun y : Fin 3 → ℕ => labCLS s ((List.finRange 3).map y)) ∧
    (0 < lipOf s → lipOf s * (36 * lipOf s + 12) ≤ epsOf s * (Mof s : ℚ) →
      ∀ R : Room 3, R.Complete (Mof s) (fun y : Fin 3 → ℕ => labCLS s ((List.finRange 3).map y)) →
        let t := ansCLS s ((List.range 4).map fun j => (List.finRange 3).map (R.vert j))
        (∃ z : Fin 3 → ℚ, t = false :: encVector z ∧ (∀ i, 0 ≤ z i ∧ z i ≤ 1) ∧
            pq s (List.ofFn z) - epsOf s ≤ pq s (gq s (List.ofFn z))) ∨
        (∃ (z w : Fin 3 → ℚ) (which : Bool), t = true :: which :: (encVector z ++ encVector w) ∧
            (∀ i, 0 ≤ z i ∧ z i ≤ 1) ∧ (∀ i, 0 ≤ w i ∧ w i ≤ 1) ∧
            lipOf s * dist3 (List.ofFn z) (List.ofFn w) <
              (if which then dist3 (gq s (List.ofFn z)) (gq s (List.ofFn w))
               else |pq s (List.ofFn z) - pq s (List.ofFn w)|))) :=
  ⟨CLSPPADMath.boundary s, fun hL hεM R hc => CLSPPADMath.room_answer_aux s hL hεM R hc⟩
