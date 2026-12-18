-- Prove2me | solution 1 for ChoresWMMS.claim_8
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-18T07:31:31.949827+00:00
-- url     : https://prove2.me/submissions/bf5cf8ee-b7e7-43dd-a0d3-d0b499528791

import Definitions.hex_96.hex_97.Def_ChoresWMMS_Alg

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

noncomputable section

namespace ChoresWMMS.Grp

open Finset

/-- The rank of `orderEmbOfFin s i` in `s` is `i`. -/
theorem rank_orderEmb (s : Finset ℝ) (i : Fin s.card) :
    (s.filter (· < s.orderEmbOfFin rfl i)).card = i := by
  set f := s.orderEmbOfFin rfl
  have : s.filter (· < f i) = (univ.filter (fun j : Fin s.card => j < i)).image f := by
    ext u
    simp only [mem_filter, mem_image, mem_univ, true_and]
    constructor
    · rintro ⟨hu, hlt⟩
      have : u ∈ Set.range f := by rw [range_orderEmbOfFin]; exact hu
      obtain ⟨j, rfl⟩ := this
      exact ⟨j, f.lt_iff_lt.mp hlt, rfl⟩
    · rintro ⟨j, hj, rfl⟩
      exact ⟨orderEmbOfFin_mem s rfl j, f.lt_iff_lt.mpr hj⟩
  rw [this, Finset.card_image_of_injective _ f.injective]
  have : (univ.filter (fun j : Fin s.card => j < i)) = Finset.Iio i := by ext j; simp
  rw [this, Fin.card_Iio]

theorem card_lt_add_card_gt (s : Finset ℝ) (x : ℝ) (hx : x ∈ s) :
    (s.filter (· < x)).card + (s.filter (x < ·)).card + 1 = s.card := by
  have h1 := Finset.card_filter_add_card_filter_not (s := s) (p := (· < x))
  have h2 : s.filter (fun u => ¬ u < x) = insert x (s.filter (x < ·)) := by
    ext u
    simp only [mem_filter, mem_insert, not_lt]
    constructor
    · rintro ⟨hu, hle⟩
      rcases eq_or_lt_of_le hle with h | h
      · left; exact h.symm
      · right; exact ⟨hu, h⟩
    · rintro (rfl | ⟨hu, h⟩)
      · exact ⟨hx, le_rfl⟩
      · exact ⟨hu, h.le⟩
  rw [h2, Finset.card_insert_of_notMem (by simp)] at h1
  omega

variable {n m : ℕ} [NeZero n]

theorem groupOf_le (I : Instance (Fin n) (Fin m)) (a : Fin n) :
    1 ≤ groupOf I a ∧ groupOf I a ≤ numGroups I := by
  unfold groupOf numGroups
  have hx : I.w a ∈ weightValues I := by unfold weightValues; simp
  have := card_lt_add_card_gt (weightValues I) (I.w a) hx
  constructor <;> omega

/-- The weight of an agent's group is her weight. -/
theorem groupWeight_groupOf (I : Instance (Fin n) (Fin m)) (a : Fin n) :
    groupWeight I (groupOf I a) = I.w a := by
  obtain ⟨h1, h2⟩ := groupOf_le I a
  unfold groupWeight
  rw [dif_pos ⟨h1, h2⟩]
  set s := weightValues I
  have hx : I.w a ∈ s := by simp [s, weightValues]
  obtain ⟨i, hi⟩ : ∃ i, s.orderEmbOfFin rfl i = I.w a := by
    have : I.w a ∈ Set.range (s.orderEmbOfFin rfl) := by rw [range_orderEmbOfFin]; exact hx
    exact this
  have hr := rank_orderEmb s i
  rw [hi] at hr
  have hc := card_lt_add_card_gt s (I.w a) hx
  rw [← hi]
  congr 1
  ext
  simp only [groupOf, numGroups] at *
  show s.card - (1 + (s.filter (fun u => I.w a < u)).card) = i.val
  omega

/-- Agents in a lower-indexed group have a strictly larger weight. -/
theorem w_lt_of_groupOf_lt (I : Instance (Fin n) (Fin m)) (a b : Fin n)
    (h : groupOf I a < groupOf I b) : I.w b < I.w a := by
  by_contra hle
  push Not at hle
  have : groupOf I b ≤ groupOf I a := by
    unfold groupOf
    have : (weightValues I).filter (fun u => I.w b < u) ⊆ (weightValues I).filter (fun u => I.w a < u) := by
      intro u hu; simp only [mem_filter] at hu ⊢; exact ⟨hu.1, lt_of_le_of_lt hle hu.2⟩
    have := Finset.card_le_card this
    omega
  omega

end ChoresWMMS.Grp

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

noncomputable section

namespace ChoresWMMS.C1

open Finset

variable {n m : ℕ} [NeZero n]

/-- Every group index `1 ≤ r ≤ k` is the group of some agent. -/
theorem exists_groupOf (I : Instance (Fin n) (Fin m)) (r : ℕ) (hr1 : 1 ≤ r)
    (hrk : r ≤ numGroups I) : ∃ b, groupOf I b = r := by
  set s := weightValues I
  have hk : numGroups I = s.card := rfl
  set idx : Fin s.card := ⟨numGroups I - r, by omega⟩
  set x := s.orderEmbOfFin rfl idx
  have hx : x ∈ s := orderEmbOfFin_mem s rfl _
  obtain ⟨b, -, hb⟩ : ∃ b ∈ (univ : Finset (Fin n)), I.w b = x := by
    simpa [s, weightValues] using hx
  refine ⟨b, ?_⟩
  have hr := Grp.rank_orderEmb s idx
  have hc := Grp.card_lt_add_card_gt s x hx
  unfold groupOf
  rw [hb]
  show 1 + (s.filter (fun u => x < u)).card = r
  have hr' : (s.filter (· < x)).card = numGroups I - r := hr
  have hc' : (s.filter (· < x)).card + (s.filter (x < ·)).card + 1 = numGroups I := hc
  omega

theorem groupOf_lt_iff (I : Instance (Fin n) (Fin m)) (a b : Fin n) :
    groupOf I a < groupOf I b ↔ I.w b < I.w a := by
  constructor
  · exact Grp.w_lt_of_groupOf_lt I a b
  · intro h
    unfold groupOf
    have hsub : (weightValues I).filter (fun u => I.w a < u) ⊂
        (weightValues I).filter (fun u => I.w b < u) := by
      rw [Finset.ssubset_iff_of_subset]
      · refine ⟨I.w a, ?_, ?_⟩
        · simp [weightValues, h]
        · simp
      · intro u hu; simp only [mem_filter] at hu ⊢; exact ⟨hu.1, lt_trans h hu.2⟩
    have := Finset.card_lt_card hsub
    omega

theorem sum_groupTotal (I : Instance (Fin n) (Fin m)) (r : ℕ) (b0 : Fin n)
    (hb0 : groupOf I b0 = r) :
    ∑ j ∈ Ico 1 r, groupTotal I j = ∑ b ∈ univ.filter (fun b => I.w b0 < I.w b), I.w b := by
  have hfil : univ.filter (fun b => I.w b0 < I.w b) =
      univ.filter (fun b => groupOf I b ∈ Ico 1 r) := by
    ext b
    simp only [mem_filter, mem_univ, true_and, mem_Ico]
    rw [← groupOf_lt_iff, hb0]
    have := (Grp.groupOf_le I b).1
    constructor
    · intro h; exact ⟨this, h⟩
    · intro h; exact h.2
  rw [hfil]
  rw [← Finset.sum_fiberwise_of_maps_to (s := univ.filter (fun b => groupOf I b ∈ Ico 1 r))
    (t := Ico 1 r) (g := groupOf I) (fun b hb => by simp only [mem_filter] at hb; exact hb.2)]
  apply Finset.sum_congr rfl
  intro j hj
  unfold groupTotal groupSize
  rw [Finset.filter_filter]
  have : (univ.filter fun b => groupOf I b ∈ Ico 1 r ∧ groupOf I b = j) =
      univ.filter fun b => groupOf I b = j := by
    ext b; simp only [mem_filter, mem_univ, true_and]
    constructor
    · exact fun h => h.2
    · intro h; exact ⟨h ▸ hj, h⟩
  rw [this]
  rw [Finset.card_eq_sum_ones, Nat.cast_sum, Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro b hb
  simp only [mem_filter] at hb
  rw [Nat.cast_one, one_mul, ← hb.2, Grp.groupWeight_groupOf]

theorem claim_1_main (I : Instance (Fin n) (Fin m)) (hI : IsCanonical I)
    (a : Fin n) (e : Fin m) (r : ℕ) (hr1 : 1 ≤ r) (hrk : r ≤ numGroups I)
    (he : threshold I r < (e.val + 1 : ℕ)) :
    I.v a e ≤ groupWeight I r := by
  obtain ⟨⟨hw, hv⟩, -, -, -, -, -, hido, hwm⟩ := hI
  obtain ⟨b0, hb0⟩ := exists_groupOf I r hr1 hrk
  have hu : groupWeight I r = I.w b0 := by rw [← hb0, Grp.groupWeight_groupOf]
  rw [hu]
  set u := I.w b0 with hu_def
  have hupos : 0 < u := hw b0
  by_contra hgt
  push Not at hgt
  -- a WMMS-defining partition with bundles within the weights
  obtain ⟨P, _, hP⟩ := Finset.exists_mem_eq_inf' (univ_nonempty (α := Fin m → Fin n))
    (fun A => unfairness I a A)
  have hun : unfairness I a P = 1 := by
    have h1 := hwm a
    unfold WMMS at h1
    rw [hP] at h1
    have := hw a
    field_simp at h1
    linarith
  have hPj : ∀ j, I.cost a (bundle P j) ≤ I.w j := by
    intro j
    have h := Finset.le_sup' (fun j => I.cost a (bundle P j) / I.w j) (mem_univ j)
    have h' : I.cost a (bundle P j) / I.w j ≤ unfairness I a P := h
    rw [hun, div_le_one (hw j)] at h'
    exact h'
  set T := univ.filter (fun e' : Fin m => e'.val ≤ e.val) with hT
  have hcardT : T.card = e.val + 1 := by
    have : T = Finset.Iic e := by
      ext e'; simp only [hT, mem_filter, mem_univ, true_and, Finset.mem_Iic, Fin.le_def]
    rw [this, Fin.card_Iic]
  have hbig : ∀ e' ∈ T, u < I.v a e' := by
    intro e' he'
    simp only [hT, mem_filter, mem_univ, true_and] at he'
    exact lt_of_lt_of_le hgt (hido a (show e' ≤ e from Fin.le_def.mpr he'))
  have hinP : ∀ e' ∈ T, u < I.w (P e') := by
    intro e' he'
    have h1 : I.v a e' ≤ I.cost a (bundle P (P e')) :=
      Finset.single_le_sum (fun x _ => hv a x) (by simp [bundle])
    linarith [hbig e' he', hPj (P e')]
  -- upper bound
  have hup : ∑ e' ∈ T, I.v a e' ≤ ∑ j ∈ univ.filter (fun j => u < I.w j), I.w j := by
    calc ∑ e' ∈ T, I.v a e'
        ≤ ∑ e' ∈ univ.filter (fun e' => u < I.w (P e')), I.v a e' := by
          apply Finset.sum_le_sum_of_subset_of_nonneg
          · intro e' he'; simp only [mem_filter, mem_univ, true_and]; exact hinP e' he'
          · intro x _ _; exact hv a x
      _ = ∑ j ∈ univ.filter (fun j => u < I.w j), I.cost a (bundle P j) := by
          unfold Instance.cost bundle
          rw [← Finset.sum_fiberwise_of_maps_to (s := univ.filter (fun e' => u < I.w (P e')))
            (t := univ.filter (fun j => u < I.w j)) (g := P)
            (fun x hx => by simp only [mem_filter, mem_univ, true_and] at hx ⊢; exact hx)]
          apply Finset.sum_congr rfl
          intro j hj
          simp only [mem_filter, mem_univ, true_and] at hj
          apply Finset.sum_congr
          · ext x; simp only [mem_filter, mem_univ, true_and]
            constructor
            · exact fun h => h.2
            · intro h; exact ⟨h ▸ hj, h⟩
          · intro _ _; rfl
      _ ≤ ∑ j ∈ univ.filter (fun j => u < I.w j), I.w j :=
          Finset.sum_le_sum (fun j _ => hPj j)
  have hsumW := sum_groupTotal I r b0 hb0
  have hthr : threshold I r * u = ∑ j ∈ univ.filter (fun j => u < I.w j), I.w j := by
    unfold threshold
    rw [hu, hsumW, div_mul_cancel₀ _ hupos.ne']
  -- lower bound
  have hlow : (e.val + 1 : ℝ) * u < ∑ e' ∈ T, I.v a e' := by
    have hT0 : T.Nonempty := ⟨e, by simp [hT]⟩
    have := Finset.sum_lt_sum_of_nonempty hT0 (fun e' he' => hbig e' he')
    rw [Finset.sum_const, hcardT, nsmul_eq_mul] at this
    push_cast at this
    exact this
  have : (e.val + 1 : ℝ) * u ≤ threshold I r * u := by
    rw [hthr]; linarith
  have h2 : threshold I r < (e.val + 1 : ℝ) := by exact_mod_cast he
  nlinarith

end ChoresWMMS.C1

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

noncomputable section

namespace ChoresWMMS.C6

open Finset

variable {n m : ℕ} [NeZero n]

theorem groupWeight_lt (I : Instance (Fin n) (Fin m)) {q q' : ℕ} (h1 : 1 ≤ q) (hqq : q < q')
    (hq' : q' ≤ numGroups I) : groupWeight I q' < groupWeight I q := by
  obtain ⟨b, hb⟩ := C1.exists_groupOf I q h1 (by omega)
  obtain ⟨b', hb'⟩ := C1.exists_groupOf I q' (by omega) hq'
  rw [← hb, ← hb', Grp.groupWeight_groupOf, Grp.groupWeight_groupOf]
  exact Grp.w_lt_of_groupOf_lt I b b' (by omega)

theorem groupWeight_anti (I : Instance (Fin n) (Fin m)) {q q' : ℕ} (h1 : 1 ≤ q) (hqq : q ≤ q')
    (hq' : q' ≤ numGroups I) : groupWeight I q' ≤ groupWeight I q := by
  rcases hqq.lt_or_eq with h | h
  · exact (groupWeight_lt I h1 h hq').le
  · rw [h]

theorem groupWeight_pos (I : Instance (Fin n) (Fin m)) (hv : I.Valid) {q : ℕ} (h1 : 1 ≤ q)
    (hq : q ≤ numGroups I) : 0 < groupWeight I q := by
  obtain ⟨b, hb⟩ := C1.exists_groupOf I q h1 hq
  rw [← hb, Grp.groupWeight_groupOf]
  exact hv.1 b

/-- `W_1 + ⋯ + W_{q−1}` is the total weight of the agents of groups `< q`. -/
theorem sum_groupTotal_lt (I : Instance (Fin n) (Fin m)) (q : ℕ) :
    ∑ j ∈ Ico 1 q, groupTotal I j = ∑ b ∈ univ.filter (fun b => groupOf I b < q), I.w b := by
  have hfil : univ.filter (fun b => groupOf I b < q) =
      univ.filter (fun b => groupOf I b ∈ Ico 1 q) := by
    ext b
    simp only [mem_filter, mem_univ, true_and, mem_Ico]
    have := (Grp.groupOf_le I b).1
    constructor
    · intro h; exact ⟨this, h⟩
    · intro h; exact h.2
  rw [hfil]
  rw [← Finset.sum_fiberwise_of_maps_to (s := univ.filter (fun b => groupOf I b ∈ Ico 1 q))
    (t := Ico 1 q) (g := groupOf I) (fun b hb => by simp only [mem_filter] at hb; exact hb.2)]
  apply Finset.sum_congr rfl
  intro j hj
  unfold groupTotal groupSize
  rw [Finset.filter_filter]
  have : (univ.filter fun b => groupOf I b ∈ Ico 1 q ∧ groupOf I b = j) =
      univ.filter fun b => groupOf I b = j := by
    ext b; simp only [mem_filter, mem_univ, true_and]
    constructor
    · exact fun h => h.2
    · intro h; exact ⟨h ▸ hj, h⟩
  rw [this]
  rw [Finset.card_eq_sum_ones, Nat.cast_sum, Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro b hb
  simp only [mem_filter] at hb
  rw [Nat.cast_one, one_mul, ← hb.2, Grp.groupWeight_groupOf]

/-- On a canonical instance `L_r` is a natural number. -/
theorem threshold_nat (I : Instance (Fin n) (Fin m)) (hI : IsCanonical I) (r : ℕ) (hr1 : 1 ≤ r)
    (hrk : r ≤ numGroups I) : ∃ N : ℕ, threshold I r = N := by
  obtain ⟨⟨hw, hv⟩, -, -, hwd, -, -, -, -⟩ := hI
  obtain ⟨b0, hb0⟩ := C1.exists_groupOf I r hr1 hrk
  have hu : groupWeight I r = I.w b0 := by rw [← hb0, Grp.groupWeight_groupOf]
  unfold threshold
  rw [C1.sum_groupTotal I r b0 hb0, hu, Finset.sum_div]
  obtain ⟨p0, hp0⟩ := hwd b0
  have hw0 : 0 < I.w 0 := hw 0
  have key : ∀ b ∈ univ.filter (fun b => I.w b0 < I.w b), ∃ k : ℕ, I.w b / I.w b0 = k := by
    intro b hb
    simp only [mem_filter, mem_univ, true_and] at hb
    obtain ⟨pb, hpb⟩ := hwd b
    rw [hpb, hp0] at hb ⊢
    have hlt : pb < p0 := by
      by_contra hc
      push Not at hc
      have h2 : (2:ℝ) ^ p0 ≤ 2 ^ pb := pow_le_pow_right₀ (by norm_num) hc
      have h3 : I.w 0 / 2 ^ pb ≤ I.w 0 / 2 ^ p0 :=
        div_le_div_of_nonneg_left hw0.le (by positivity) h2
      linarith
    refine ⟨2 ^ (p0 - pb), ?_⟩
    have h4 : (2:ℝ) ^ p0 = 2 ^ pb * 2 ^ (p0 - pb) := by
      rw [← pow_add]; congr 1; omega
    rw [h4]
    push_cast
    field_simp
  choose! f hf using key
  refine ⟨∑ b ∈ univ.filter (fun b => I.w b0 < I.w b), f b, ?_⟩
  push_cast
  exact Finset.sum_congr rfl hf

theorem proxy_ge (I : Instance (Fin n) (Fin m)) (r q h : ℕ) (hr1 : 1 ≤ r) (hrq : r ≤ q)
    (hqk : q ≤ numGroups I)
    (hh : (h : ℝ) ≤ threshold I r + ∑ s ∈ Icc r q, (groupSize I s : ℝ)) :
    groupWeight I q ≤ proxyCost I r h := by
  unfold proxyCost
  simp only
  have hmem : q ∈ (Icc r (numGroups I)).filter (fun q =>
      (h : ℝ) ≤ threshold I r + ∑ s ∈ Icc r q, (groupSize I s : ℝ)) := by
    simp only [mem_filter, mem_Icc]; exact ⟨⟨hrq, hqk⟩, hh⟩
  split_ifs with hS
  · have hmin := Finset.min'_le _ q hmem
    have hm := Finset.min'_mem _ hS
    simp only [mem_filter, mem_Icc] at hm
    exact groupWeight_anti I (by omega) hmin hqk
  · exact absurd ⟨q, hmem⟩ hS

theorem proxy_le (I : Instance (Fin n) (Fin m)) (hv : I.Valid) (r h : ℕ) (hr1 : 1 ≤ r)
    (hrk : r ≤ numGroups I) :
    0 ≤ proxyCost I r h ∧ proxyCost I r h ≤ groupWeight I r := by
  unfold proxyCost
  simp only
  split_ifs with hS
  · have hm := Finset.min'_mem _ hS
    simp only [mem_filter, mem_Icc] at hm
    exact ⟨(groupWeight_pos I hv (by omega) hm.1.2).le, groupWeight_anti I hr1 hm.1.1 hm.1.2⟩
  · exact ⟨le_refl 0, (groupWeight_pos I hv hr1 hrk).le⟩

/-- If `v*_r(e_h) < w_r`, then `h` lies beyond the block of some group `q ≥ r`, and the agents
whose weight exceeds `v*_r(e_h)` are exactly those of groups `≤ q`. -/
theorem proxy_struct (I : Instance (Fin n) (Fin m)) (hv : I.Valid) (r h : ℕ) (hr1 : 1 ≤ r)
    (hrk : r ≤ numGroups I) (hlt : proxyCost I r h < groupWeight I r) :
    ∃ q, r ≤ q ∧ q ≤ numGroups I ∧
      threshold I r + ∑ s ∈ Icc r q, (groupSize I s : ℝ) < h ∧
      ∀ b, proxyCost I r h < I.w b ↔ groupOf I b < q + 1 := by
  unfold proxyCost at hlt ⊢
  simp only at hlt ⊢
  split_ifs at hlt ⊢ with hS
  · set q' := ((Icc r (numGroups I)).filter (fun q =>
      (h : ℝ) ≤ threshold I r + ∑ s ∈ Icc r q, (groupSize I s : ℝ))).min' hS with hq'
    have hm := Finset.min'_mem _ hS
    rw [← hq'] at hm
    simp only [mem_filter, mem_Icc] at hm
    have hne : q' ≠ r := by
      intro heq; rw [heq] at hlt; exact lt_irrefl _ hlt
    refine ⟨q' - 1, by omega, by omega, ?_, ?_⟩
    · by_contra hc
      push Not at hc
      have hmem : q' - 1 ∈ (Icc r (numGroups I)).filter (fun q =>
          (h : ℝ) ≤ threshold I r + ∑ s ∈ Icc r q, (groupSize I s : ℝ)) := by
        simp only [mem_filter, mem_Icc]; exact ⟨⟨by omega, by omega⟩, hc⟩
      have := Finset.min'_le _ _ hmem
      rw [← hq'] at this
      omega
    · intro b
      obtain ⟨b', hb'⟩ := C1.exists_groupOf I q' (by omega) hm.1.2
      rw [← hb', Grp.groupWeight_groupOf]
      have := C1.groupOf_lt_iff I b b'
      rw [hb'] at this
      rw [← this]
      omega
  · refine ⟨numGroups I, hrk, le_rfl, ?_, ?_⟩
    · by_contra hc
      push Not at hc
      exact hS ⟨numGroups I, by simp only [mem_filter, mem_Icc]; exact ⟨⟨hrk, le_rfl⟩, hc⟩⟩
    · intro b
      have := (Grp.groupOf_le I b).2
      have := hv.1 b
      constructor
      · intro _; omega
      · intro _; assumption

theorem proxy_block (I : Instance (Fin n) (Fin m)) (hv : I.Valid) (r L : ℕ) (hr1 : 1 ≤ r)
    (hrk : r ≤ numGroups I) (hL : threshold I r = L) :
    ∀ q, r ≤ q → q ≤ numGroups I →
      (L : ℝ) * groupWeight I r + ∑ s ∈ Icc r q, groupTotal I s ≤
        ∑ h ∈ Ioc 0 (L + ∑ s ∈ Icc r q, groupSize I s), proxyCost I r h := by
  intro q hrq
  induction q, hrq using Nat.le_induction with
  | base =>
    intro hk
    rw [Finset.Icc_self, sum_singleton, sum_singleton]
    have hall : ∀ h ∈ Ioc 0 (L + groupSize I r), groupWeight I r ≤ proxyCost I r h := by
      intro h hh
      simp only [mem_Ioc] at hh
      apply proxy_ge I r r h hr1 le_rfl hk
      rw [hL, Icc_self, sum_singleton]
      exact_mod_cast hh.2
    have := Finset.card_nsmul_le_sum _ _ _ hall
    rw [Nat.card_Ioc, nsmul_eq_mul, Nat.sub_zero] at this
    unfold groupTotal
    push_cast at this ⊢
    have e : (Ioc 0 (L + groupSize I r)).sum (proxyCost I r) =
        ∑ h ∈ Ioc 0 (L + groupSize I r), proxyCost I r h := rfl
    linarith
  | succ q hrq ih =>
    intro hk
    have ih' := ih (by omega)
    set S := ∑ s ∈ Icc r q, groupSize I s with hSdef
    have hS1 : ∑ s ∈ Icc r (q + 1), groupSize I s = S + groupSize I (q + 1) :=
      Finset.sum_Icc_succ_top (by omega) _
    have hS2 : ∑ s ∈ Icc r (q + 1), groupTotal I s =
        ∑ s ∈ Icc r q, groupTotal I s + groupTotal I (q + 1) :=
      Finset.sum_Icc_succ_top (by omega) _
    have hidx : L + (S + groupSize I (q + 1)) = (L + S) + groupSize I (q + 1) := by ring
    rw [hS1, hS2, hidx]
    rw [← Finset.sum_Ioc_consecutive _ (Nat.zero_le (L + S)) (Nat.le_add_right _ _)]
    have hall : ∀ h ∈ Ioc (L + S) (L + S + groupSize I (q + 1)),
        groupWeight I (q + 1) ≤ proxyCost I r h := by
      intro h hh
      simp only [mem_Ioc] at hh
      apply proxy_ge I r (q + 1) h hr1 (by omega) hk
      rw [hL, Finset.sum_Icc_succ_top (by omega)]
      have : (h : ℝ) ≤ ((L + S + groupSize I (q + 1) : ℕ) : ℝ) := by exact_mod_cast hh.2
      push_cast at this
      rw [hSdef] at this
      push_cast at this
      linarith
    have := Finset.card_nsmul_le_sum _ _ _ hall
    rw [Nat.card_Ioc, nsmul_eq_mul] at this
    have hc : ((L + S + groupSize I (q + 1) - (L + S) : ℕ) : ℝ) = groupSize I (q + 1) := by
      congr 1; omega
    rw [hc] at this
    unfold groupTotal
    unfold groupTotal at ih'
    linarith

theorem V_succ (I : Instance (Fin n) (Fin m)) (a : Fin n) (j : ℕ) (hj : j < m) :
    I.cost a (itemInterval 1 (j + 1)) = I.cost a (itemInterval 1 j) + I.v a ⟨j, hj⟩ := by
  have h : (itemInterval 1 (j + 1) : Finset (Fin m)) = insert ⟨j, hj⟩ (itemInterval 1 j) := by
    ext e
    simp only [itemInterval, mem_filter, mem_univ, true_and, mem_insert, Fin.ext_iff]
    omega
  have hn : (⟨j, hj⟩ : Fin m) ∉ (itemInterval 1 j : Finset (Fin m)) := by
    simp [itemInterval]
  unfold Instance.cost
  rw [h, sum_insert hn]
  ring

theorem V_split (I : Instance (Fin n) (Fin m)) (a : Fin n) (d j : ℕ) (hdj : d ≤ j) :
    I.cost a (itemInterval (d + 1) j) =
      I.cost a (itemInterval 1 j) - I.cost a (itemInterval 1 d) := by
  have h := Finset.sum_filter_add_sum_filter_not (itemInterval 1 j)
    (fun e : Fin m => e.val + 1 ≤ d) (I.v a)
  have h1 : (itemInterval 1 j).filter (fun e : Fin m => e.val + 1 ≤ d) =
      (itemInterval 1 d : Finset (Fin m)) := by
    ext e; simp only [itemInterval, mem_filter, mem_univ, true_and]; omega
  have h2 : (itemInterval 1 j).filter (fun e : Fin m => ¬ (e.val + 1 ≤ d)) =
      (itemInterval (d + 1) j : Finset (Fin m)) := by
    ext e; simp only [itemInterval, mem_filter, mem_univ, true_and]; omega
  unfold Instance.cost
  rw [h1, h2] at h
  linarith

theorem P_split (I : Instance (Fin n) (Fin m)) (r d j : ℕ) (hdj : d ≤ j) :
    proxySum I r (d + 1) j = proxySum I r 1 j - proxySum I r 1 d := by
  unfold proxySum
  have e1 : (Icc 1 j : Finset ℕ) = Ioc 0 j := by ext; simp only [mem_Icc, mem_Ioc]; omega
  have e2 : (Icc 1 d : Finset ℕ) = Ioc 0 d := by ext; simp only [mem_Icc, mem_Ioc]; omega
  have e3 : (Icc (d + 1) j : Finset ℕ) = Ioc d j := by ext; simp only [mem_Icc, mem_Ioc]; omega
  rw [e1, e2, e3, ← Finset.sum_Ioc_consecutive _ (Nat.zero_le d) hdj]
  ring

theorem P_succ (I : Instance (Fin n) (Fin m)) (r j : ℕ) :
    proxySum I r 1 (j + 1) = proxySum I r 1 j + proxyCost I r (j + 1) := by
  unfold proxySum
  exact Finset.sum_Icc_succ_top (by omega) _

/-- Capacity: if `v_a(e) > u`, the items `e_1, …, e` fit only into the WMMS bins of the agents
heavier than `u`, so they cost `a` at most the total weight of those agents. -/
theorem capacity (I : Instance (Fin n) (Fin m)) (hI : IsCanonical I) (a : Fin n) (e : Fin m)
    (u : ℝ) (hgt : u < I.v a e) :
    I.cost a (itemInterval 1 (e.val + 1)) ≤ ∑ j ∈ univ.filter (fun j => u < I.w j), I.w j := by
  obtain ⟨⟨hw, hv⟩, -, -, -, -, -, hido, hwm⟩ := hI
  obtain ⟨P, _, hP⟩ := Finset.exists_mem_eq_inf' (univ_nonempty (α := Fin m → Fin n))
    (fun A => unfairness I a A)
  have hun : unfairness I a P = 1 := by
    have h1 := hwm a
    unfold WMMS at h1
    rw [hP] at h1
    have := hw a
    field_simp at h1
    linarith
  have hPj : ∀ j, I.cost a (bundle P j) ≤ I.w j := by
    intro j
    have h := Finset.le_sup' (fun j => I.cost a (bundle P j) / I.w j) (mem_univ j)
    have h' : I.cost a (bundle P j) / I.w j ≤ unfairness I a P := h
    rw [hun, div_le_one (hw j)] at h'
    exact h'
  set T := (itemInterval 1 (e.val + 1) : Finset (Fin m)) with hT
  have hbig : ∀ e' ∈ T, u < I.v a e' := by
    intro e' he'
    simp only [hT, itemInterval, mem_filter, mem_univ, true_and] at he'
    exact lt_of_lt_of_le hgt (hido a (show e' ≤ e from Fin.le_def.mpr (by omega)))
  have hinP : ∀ e' ∈ T, u < I.w (P e') := by
    intro e' he'
    have h1 : I.v a e' ≤ I.cost a (bundle P (P e')) :=
      Finset.single_le_sum (fun x _ => hv a x) (by simp [bundle])
    linarith [hbig e' he', hPj (P e')]
  unfold Instance.cost
  calc ∑ e' ∈ T, I.v a e'
      ≤ ∑ e' ∈ univ.filter (fun e' => u < I.w (P e')), I.v a e' := by
        apply Finset.sum_le_sum_of_subset_of_nonneg
        · intro e' he'; simp only [mem_filter, mem_univ, true_and]; exact hinP e' he'
        · intro x _ _; exact hv a x
    _ = ∑ j ∈ univ.filter (fun j => u < I.w j), I.cost a (bundle P j) := by
        unfold Instance.cost bundle
        rw [← Finset.sum_fiberwise_of_maps_to (s := univ.filter (fun e' => u < I.w (P e')))
          (t := univ.filter (fun j => u < I.w j)) (g := P)
          (fun x hx => by simp only [mem_filter, mem_univ, true_and] at hx ⊢; exact hx)]
        apply Finset.sum_congr rfl
        intro j hj
        simp only [mem_filter, mem_univ, true_and] at hj
        apply Finset.sum_congr
        · ext x; simp only [mem_filter, mem_univ, true_and]
          constructor
          · exact fun h => h.2
          · intro h; exact ⟨h ▸ hj, h⟩
        · intro _ _; rfl
    _ ≤ ∑ j ∈ univ.filter (fun j => u < I.w j), I.w j :=
        Finset.sum_le_sum (fun j _ => hPj j)

theorem le_of_gt_lastAbove' (I : Instance (Fin n) (Fin m)) (a : Fin n) (u : ℝ) (e : Fin m)
    (he : lastAbove I a u + 1 ≤ e.val + 1) : I.v a e ≤ u := by
  by_contra hlt
  push Not at hlt
  have : e.val + 1 ≤ lastAbove I a u := by
    unfold lastAbove
    exact Finset.le_sup (f := fun e : Fin m => e.val + 1) (by simp [hlt])
  omega

theorem lt_of_le_lastAbove (I : Instance (Fin n) (Fin m)) (hido : ∀ i, Antitone (I.v i))
    (a : Fin n) (u : ℝ) (e : Fin m) (he : e.val + 1 ≤ lastAbove I a u) : u < I.v a e := by
  have hne : (univ.filter fun e : Fin m => u < I.v a e).Nonempty := by
    by_contra hne
    rw [not_nonempty_iff_eq_empty] at hne
    have : lastAbove I a u = 0 := by unfold lastAbove; rw [hne]; rfl
    omega
  obtain ⟨e', he', hsup⟩ := Finset.exists_mem_eq_sup _ hne (fun e : Fin m => e.val + 1)
  simp only [mem_filter, mem_univ, true_and] at he'
  have hsup' : lastAbove I a u = e'.val + 1 := hsup
  have : e ≤ e' := by rw [Fin.le_def]; omega
  exact lt_of_lt_of_le he' (hido a this)

theorem claim_6_main (I : Instance (Fin n) (Fin m)) (hI : IsCanonical I)
    (a : Fin n) (j : ℕ) (hj : lastAbove I a (groupWeight I (groupOf I a)) < j) (hjm : j ≤ m) :
    I.cost a (itemInterval (lastAbove I a (groupWeight I (groupOf I a)) + 1) j) ≤
      proxySum I (groupOf I a) (lastAbove I a (groupWeight I (groupOf I a)) + 1) j := by
  have hI' := hI
  obtain ⟨hval, -, -, -, -, -, hido, -⟩ := hI'
  obtain ⟨hr1, hrk⟩ := Grp.groupOf_le I a
  set r := groupOf I a with hr
  set u := groupWeight I r with hu
  set d := lastAbove I a u with hd
  have hdm : d ≤ m := by
    rw [hd]; unfold lastAbove
    apply Finset.sup_le
    intro e _
    omega
  obtain ⟨L, hL⟩ := threshold_nat I hI r hr1 hrk
  have hpre : ∀ i, i ≤ d → proxySum I r 1 i ≤ I.cost a (itemInterval 1 i) := by
    intro i
    induction i with
    | zero =>
      intro _
      have h0 : (itemInterval 1 0 : Finset (Fin m)) = ∅ := by
        ext e; simp [itemInterval]
      simp [proxySum, Instance.cost, h0]
    | succ i ih =>
      intro hi
      rw [V_succ I a i (by omega), P_succ]
      have h1 := lt_of_le_lastAbove I hido a u ⟨i, by omega⟩ (by simp only; omega)
      have h2 := (proxy_le I hval r (i + 1) hr1 hrk).2
      linarith [ih (by omega)]
  have hmain : ∀ i, d ≤ i → i ≤ m →
      I.cost a (itemInterval 1 i) - proxySum I r 1 i ≤
        I.cost a (itemInterval 1 d) - proxySum I r 1 d := by
    intro i hdi
    induction i, hdi using Nat.le_induction with
    | base => intro _; exact le_rfl
    | succ i hdi ih =>
      intro him
      have ih' := ih (by omega)
      by_cases hc : I.v a ⟨i, by omega⟩ ≤ proxyCost I r (i + 1)
      · rw [V_succ I a i (by omega), P_succ]
        linarith
      · push Not at hc
        have hle : I.v a ⟨i, by omega⟩ ≤ u :=
          le_of_gt_lastAbove' I a u ⟨i, by omega⟩ (by simp only; omega)
        obtain ⟨q, hrq, hqk, hcq, hiff⟩ :=
          proxy_struct I hval r (i + 1) hr1 hrk (by linarith)
        have hcap : I.cost a (itemInterval 1 (i + 1)) ≤
            ∑ b ∈ univ.filter (fun b => proxyCost I r (i + 1) < I.w b), I.w b :=
          capacity I hI a ⟨i, by omega⟩ (proxyCost I r (i + 1)) hc
        have hfil : univ.filter (fun b => proxyCost I r (i + 1) < I.w b) =
            univ.filter (fun b => groupOf I b < q + 1) := by
          ext b; simp only [mem_filter, mem_univ, true_and]; exact hiff b
        rw [hfil, ← sum_groupTotal_lt] at hcap
        have hblk := proxy_block I hval r L hr1 hrk hL q hrq hqk
        have hupos : 0 < u := groupWeight_pos I hval hr1 hrk
        have hsplit : ∑ s ∈ Ico 1 (q + 1), groupTotal I s =
            L * u + ∑ s ∈ Icc r q, groupTotal I s := by
          rw [← Finset.sum_Ico_consecutive _ hr1 (by omega : r ≤ q + 1)]
          have h1 : ∑ s ∈ Ico 1 r, groupTotal I s = L * u := by
            have h2 : threshold I r * u = ∑ s ∈ Ico 1 r, groupTotal I s := by
              unfold threshold; rw [← hu, div_mul_cancel₀ _ hupos.ne']
            rw [← h2, hL]
          rw [h1]
          congr 1
        have hC : L + ∑ s ∈ Icc r q, groupSize I s ≤ i + 1 := by
          have h3 : ((L + ∑ s ∈ Icc r q, groupSize I s : ℕ) : ℝ) < ((i + 1 : ℕ) : ℝ) := by
            push_cast
            rw [hL] at hcq
            push_cast at hcq
            linarith
          have := Nat.cast_lt.mp h3
          omega
        have hmono : ∑ h ∈ Ioc 0 (L + ∑ s ∈ Icc r q, groupSize I s), proxyCost I r h ≤
            proxySum I r 1 (i + 1) := by
          unfold proxySum
          apply Finset.sum_le_sum_of_subset_of_nonneg
          · intro x hx; simp only [mem_Ioc, mem_Icc] at hx ⊢; omega
          · intro x _ _; exact (proxy_le I hval r x hr1 hrk).1
        have hd' := hpre d le_rfl
        linarith
  rw [V_split I a d j hj.le, P_split I r d j hj.le]
  have := hmain j hj.le hjm
  linarith

end ChoresWMMS.C6

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

noncomputable section

namespace ChoresWMMS.C5

open Finset

variable {n m : ℕ} [NeZero n]

/-- A WMMS-defining partition of agent `a` on a canonical instance: every bin costs `a` at most
the weight of its owner. -/
theorem exists_part (I : Instance (Fin n) (Fin m)) (hI : IsCanonical I) (a : Fin n) :
    ∃ P : Fin m → Fin n, ∀ j, I.cost a (bundle P j) ≤ I.w j := by
  obtain ⟨⟨hw, hv⟩, -, -, -, -, -, hido, hwm⟩ := hI
  obtain ⟨P, _, hP⟩ := Finset.exists_mem_eq_inf' (univ_nonempty (α := Fin m → Fin n))
    (fun A => unfairness I a A)
  have hun : unfairness I a P = 1 := by
    have h1 := hwm a
    unfold WMMS at h1
    rw [hP] at h1
    have := hw a
    field_simp at h1
    linarith
  refine ⟨P, fun j => ?_⟩
  have h := Finset.le_sup' (fun j => I.cost a (bundle P j) / I.w j) (mem_univ j)
  have h' : I.cost a (bundle P j) / I.w j ≤ unfairness I a P := h
  rw [hun, div_le_one (hw j)] at h'
  exact h'

theorem card_itemInterval_le (t : ℕ) : (itemInterval 1 t : Finset (Fin m)).card ≤ t := by
  have : (itemInterval 1 t : Finset (Fin m)).card ≤ (range t).card := by
    apply Finset.card_le_card_of_injOn (fun e : Fin m => e.val)
    · intro e he
      simp only [itemInterval, coe_filter, mem_univ, true_and, Set.mem_setOf_eq] at he
      simp only [coe_range, Set.mem_Iio]; omega
    · intro x _ y _ hxy; exact Fin.ext hxy
  simpa using this

/-- Per-agent bound: the first `t` items cost `a` at most `∑_{w_j > u} w_j + t u`. -/
theorem agent_bound (I : Instance (Fin n) (Fin m)) (hI : IsCanonical I) (a : Fin n) (t : ℕ)
    (u : ℝ) (hu : 0 ≤ u) :
    I.cost a (itemInterval 1 t) ≤ ∑ j ∈ univ.filter (fun j => u < I.w j), I.w j + t * u := by
  obtain ⟨P, hPj⟩ := exists_part I hI a
  have hv := hI.1.2
  set T := (itemInterval 1 t : Finset (Fin m)) with hT
  have hsplit := Finset.sum_filter_add_sum_filter_not T (fun e => u < I.w (P e)) (I.v a)
  have hle1 : ∑ e ∈ T.filter (fun e => u < I.w (P e)), I.v a e ≤
      ∑ j ∈ univ.filter (fun j => u < I.w j), I.w j := by
    calc ∑ e ∈ T.filter (fun e => u < I.w (P e)), I.v a e
        ≤ ∑ e' ∈ univ.filter (fun e' => u < I.w (P e')), I.v a e' := by
          apply Finset.sum_le_sum_of_subset_of_nonneg
          · intro e' he'; simp only [mem_filter, mem_univ, true_and] at he' ⊢; exact he'.2
          · intro x _ _; exact hv a x
      _ = ∑ j ∈ univ.filter (fun j => u < I.w j), I.cost a (bundle P j) := by
          unfold Instance.cost bundle
          rw [← Finset.sum_fiberwise_of_maps_to (s := univ.filter (fun e' => u < I.w (P e')))
            (t := univ.filter (fun j => u < I.w j)) (g := P)
            (fun x hx => by simp only [mem_filter, mem_univ, true_and] at hx ⊢; exact hx)]
          apply Finset.sum_congr rfl
          intro j hj
          simp only [mem_filter, mem_univ, true_and] at hj
          apply Finset.sum_congr
          · ext x; simp only [mem_filter, mem_univ, true_and]
            constructor
            · exact fun h => h.2
            · intro h; exact ⟨h ▸ hj, h⟩
          · intro _ _; rfl
      _ ≤ ∑ j ∈ univ.filter (fun j => u < I.w j), I.w j :=
          Finset.sum_le_sum (fun j _ => hPj j)
  have hle2 : ∑ e ∈ T.filter (fun e => ¬ u < I.w (P e)), I.v a e ≤ t * u := by
    calc ∑ e ∈ T.filter (fun e => ¬ u < I.w (P e)), I.v a e
        ≤ ∑ e ∈ T.filter (fun e => ¬ u < I.w (P e)), u := by
          apply Finset.sum_le_sum
          intro e he
          simp only [mem_filter] at he
          have h1 : I.v a e ≤ I.cost a (bundle P (P e)) :=
            Finset.single_le_sum (fun x _ => hv a x) (by simp [bundle])
          linarith [hPj (P e), not_lt.mp he.2]
      _ = (T.filter (fun e => ¬ u < I.w (P e))).card * u := by rw [sum_const, nsmul_eq_mul]
      _ ≤ t * u := by
          apply mul_le_mul_of_nonneg_right _ hu
          have h1 := Finset.card_filter_le T (fun e => ¬ u < I.w (P e))
          have h2 := card_itemInterval_le (m := m) t
          exact_mod_cast le_trans h1 h2
  unfold Instance.cost
  rw [← hsplit]
  linarith

/-- Dyadic costs: a strictly smaller cost is at most half. -/
theorem two_mul_le (I : Instance (Fin n) (Fin m)) (hI : IsCanonical I) (a b : Fin n) (e : Fin m)
    (hstrict : I.v a e < I.v b e) : 2 * I.v a e ≤ I.v b e := by
  obtain ⟨⟨hw, hv⟩, -, -, hwd, -, hvd, hido, -⟩ := hI
  obtain ⟨p, hp⟩ := hvd a e
  obtain ⟨q, hq⟩ := hvd b e
  have hω : 0 < I.w 0 := hw 0
  have hqp : q < p := by
    by_contra h
    push Not at h
    have : (2 : ℝ) ^ p ≤ 2 ^ q := pow_le_pow_right₀ (by norm_num) h
    rw [hp, hq] at hstrict
    have := (div_lt_div_iff_of_pos_left hω (by positivity) (by positivity)).mp hstrict
    linarith
  rw [hp, hq]
  have : (2 : ℝ) ^ p = 2 ^ (p - q - 1) * 2 * 2 ^ q := by
    rw [← pow_succ, ← pow_add]; congr 1; omega
  rw [this]
  have h3 : (1 : ℝ) ≤ 2 ^ (p - q - 1) := one_le_pow₀ (by norm_num)
  rw [mul_div_assoc', div_le_div_iff₀ (by positivity) (by positivity)]
  have : 0 < I.w 0 * 2 ^ q := by positivity
  nlinarith

/-- The part of item `e`'s cost paid by agents of `S`. -/
def rcS (I : Instance (Fin n) (Fin m)) (own : Fin m → Option (Fin n)) (S : Finset (Fin n))
    (e : Fin m) : ℝ :=
  ∑ a ∈ S, if own e = some a then I.v a e else 0

theorem rcS_some (I : Instance (Fin n) (Fin m)) (own : Fin m → Option (Fin n))
    (S : Finset (Fin n)) (e : Fin m) (a : Fin n) (ha : own e = some a) :
    rcS I own S e = if a ∈ S then I.v a e else 0 := by
  unfold rcS
  rw [ha]
  simp only [Option.some.injEq]
  rw [Finset.sum_ite_eq]

theorem sc_items (I : Instance (Fin n) (Fin m)) (own : Fin m → Option (Fin n)) (t : ℕ)
    (S : Finset (Fin n)) :
    socialCost I own t S = ∑ e ∈ itemInterval 1 t, rcS I own S e := by
  unfold socialCost Instance.cost bundleAfter itemInterval rcS
  simp only [Finset.sum_filter]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro e _
  by_cases ht : e.val + 1 ≤ t
  · have h1 : 1 ≤ e.val + 1 := by omega
    simp only [ht, h1, true_and, and_self, if_true]
  · simp only [ht, false_and, and_false, if_false, Finset.sum_const_zero]

theorem items_split (f : Fin m → ℝ) (d t : ℕ) (hdt : d ≤ t) :
    ∑ e ∈ (itemInterval 1 t : Finset (Fin m)), f e =
      ∑ e ∈ (itemInterval 1 d : Finset (Fin m)), f e +
        ∑ e ∈ (itemInterval (d + 1) t : Finset (Fin m)), f e := by
  have h := Finset.sum_filter_add_sum_filter_not (itemInterval 1 t)
    (fun e : Fin m => e.val + 1 ≤ d) f
  have h1 : (itemInterval 1 t).filter (fun e : Fin m => e.val + 1 ≤ d) =
      (itemInterval 1 d : Finset (Fin m)) := by
    ext e; simp only [itemInterval, mem_filter, mem_univ, true_and]; omega
  have h2 : (itemInterval 1 t).filter (fun e : Fin m => ¬ (e.val + 1 ≤ d)) =
      (itemInterval (d + 1) t : Finset (Fin m)) := by
    ext e; simp only [itemInterval, mem_filter, mem_univ, true_and]; omega
  rw [h1, h2] at h
  linarith

theorem rcS_nonneg (I : Instance (Fin n) (Fin m)) (hv : I.Valid) (own : Fin m → Option (Fin n))
    (S : Finset (Fin n)) (e : Fin m) : 0 ≤ rcS I own S e := by
  unfold rcS
  apply Finset.sum_nonneg
  intro a _
  split_ifs
  · exact hv.2 a e
  · exact le_refl 0

theorem rcS_mono (I : Instance (Fin n) (Fin m)) (hv : I.Valid) (own : Fin m → Option (Fin n))
    (S : Finset (Fin n)) (e : Fin m) : rcS I own S e ≤ rcS I own univ e := by
  unfold rcS
  apply Finset.sum_le_sum_of_subset_of_nonneg (subset_univ S)
  intro a _ _
  split_ifs
  · exact hv.2 a e
  · exact le_refl 0

theorem bundle_mono (own : Fin m → Option (Fin n)) (a : Fin n) {s t : ℕ} (hst : s ≤ t) :
    bundleAfter own s a ⊆ bundleAfter own t a := by
  intro e he
  simp only [bundleAfter, mem_filter, mem_univ, true_and] at he ⊢
  exact ⟨by omega, he.2⟩

theorem cost_mono (I : Instance (Fin n) (Fin m)) (hv : I.Valid) (a : Fin n) {S T : Finset (Fin m)}
    (hST : S ⊆ T) : I.cost a S ≤ I.cost a T := by
  unfold Instance.cost
  exact Finset.sum_le_sum_of_subset_of_nonneg hST (fun x _ _ => hv.2 a x)

/-- `d · w_b ≤ cost_b([1,d])` when every item of `[1,d]` costs `b` more than `w_b`. -/
theorem lin_lower (I : Instance (Fin n) (Fin m)) (hido : ∀ i, Antitone (I.v i)) (b : Fin n)
    (d : ℕ) (hd : d ≤ lastAbove I b (I.w b)) (hdm : d ≤ m) :
    (d : ℝ) * I.w b ≤ I.cost b (itemInterval 1 d) := by
  induction d with
  | zero =>
    have : (itemInterval 1 0 : Finset (Fin m)) = ∅ := by
      ext e; simp [itemInterval]
    simp [this, Instance.cost]
  | succ j ih =>
    rw [C6.V_succ I b j (by omega)]
    have h1 := ih (by omega) (by omega)
    have h2 := C6.lt_of_le_lastAbove I hido b (I.w b) ⟨j, by omega⟩ (by simp; omega)
    push_cast
    linarith

theorem lastAbove_le (I : Instance (Fin n) (Fin m)) (a : Fin n) (u : ℝ) :
    lastAbove I a u ≤ m := by
  unfold lastAbove
  apply Finset.sup_le
  intro e _
  omega

/-- `d_b · w_b ≤ ∑_{w_j > w_b} w_j` (capacity). -/
theorem d_mul_le (I : Instance (Fin n) (Fin m)) (hI : IsCanonical I) (b : Fin n) :
    (lastAbove I b (I.w b) : ℝ) * I.w b ≤ I.cost b (itemInterval 1 (lastAbove I b (I.w b))) ∧
    I.cost b (itemInterval 1 (lastAbove I b (I.w b))) ≤
      ∑ j ∈ univ.filter (fun j => I.w b < I.w j), I.w j := by
  have hido := hI.2.2.2.2.2.2.1
  set d := lastAbove I b (I.w b) with hd
  refine ⟨lin_lower I hido b d le_rfl (lastAbove_le I b _), ?_⟩
  rcases Nat.eq_zero_or_pos d with h0 | hpos
  · rw [h0]
    have : (itemInterval 1 0 : Finset (Fin m)) = ∅ := by
      ext e; simp [itemInterval]
    rw [this]
    simp only [Instance.cost, Finset.sum_empty]
    exact Finset.sum_nonneg (fun j _ => (hI.1.1 j).le)
  · have hdm := lastAbove_le I b (I.w b)
    have hlt := C6.lt_of_le_lastAbove I hido b (I.w b) ⟨d - 1, by omega⟩ (by simp; omega)
    have := C6.capacity I hI b ⟨d - 1, by omega⟩ (I.w b) hlt
    have he : d - 1 + 1 = d := by omega
    simp only [he] at this
    exact this

/-- The main invariant: while all items so far are allocated,
`sc^t(N) ≤ ∑_{w_a > u} w_a + t u` for every `u ≥ 0`. -/
theorem invariant (I : Instance (Fin n) (Fin m)) (hI : IsCanonical I)
    (own : Fin m → Option (Fin n)) (hrun : IsAlgorithm1Run I own) (h : ℕ) (hhm : h ≤ m)
    (halloc : ∀ e : Fin m, e.val + 1 < h → own e ≠ none) :
    ∀ t, t + 1 ≤ h → ∀ u : ℝ, 0 ≤ u →
      socialCost I own t univ ≤ ∑ a ∈ univ.filter (fun a => u < I.w a), I.w a + t * u := by
  have hv : I.Valid := hI.1
  have hido := hI.2.2.2.2.2.2.1
  intro t
  induction t using Nat.strong_induction_on with
  | _ t ih =>
  intro ht u hu
  rcases Nat.eq_zero_or_pos t with h0 | htpos
  · subst h0
    rw [sc_items]
    have : (itemInterval 1 0 : Finset (Fin m)) = ∅ := by ext e; simp [itemInterval]
    rw [this, Finset.sum_empty]
    simp only [Nat.cast_zero, zero_mul, add_zero]
    exact Finset.sum_nonneg (fun j _ => (hv.1 j).le)
  -- the item e_t is allocated to an agent alive after round t-1
  set et : Fin m := ⟨t - 1, by omega⟩ with het
  have hown : own et ≠ none := halloc et (by simp [het]; omega)
  obtain ⟨a0, ha0act⟩ : ∃ a0, a0 ∈ activeSet I own et := by
    rcases hrun et with ⟨_, hnone⟩ | ⟨a, ha, _, _, _⟩
    · exact absurd hnone hown
    · exact ⟨a, ha⟩
  set Alive := univ.filter (fun a => I.cost a (bundleAfter own (t - 1) a) < 3 * I.w a)
    with hAlive
  have hAne : Alive.Nonempty := by
    refine ⟨a0, ?_⟩
    simp only [activeSet, mem_filter, mem_univ, true_and] at ha0act
    simp only [hAlive, mem_filter, mem_univ, true_and]
    exact ha0act.1
  obtain ⟨b, hbA, hbmax⟩ := Alive.exists_max_image I.w hAne
  simp only [hAlive, mem_filter, mem_univ, true_and] at hbA
  set H := univ.filter (fun a => I.w b < I.w a) with hH
  set WH := ∑ a ∈ H, I.w a with hWH
  have hWH0 : 0 ≤ WH := Finset.sum_nonneg (fun j _ => (hv.1 j).le)
  have hHexit : ∀ a ∈ H, 3 * I.w a ≤ I.cost a (bundleAfter own (t - 1) a) := by
    intro a ha
    simp only [hH, mem_filter, mem_univ, true_and] at ha
    by_contra hlt
    push Not at hlt
    have := hbmax a (by simp only [hAlive, mem_filter, mem_univ, true_and]; exact hlt)
    linarith
  have hHcost : 3 * WH ≤ socialCost I own (t - 1) H := by
    unfold socialCost
    rw [hWH, Finset.mul_sum]
    exact Finset.sum_le_sum hHexit
  set d := lastAbove I b (I.w b) with hd
  obtain ⟨hdlow, hdcap⟩ := d_mul_le I hI b
  rw [← hd] at hdlow hdcap
  have hwb : 0 < I.w b := hv.1 b
  by_cases hcase : t ≤ d
  · -- impossible: the heavier agents cannot all have exited so early
    exfalso
    have ih1 := ih (t - 1) (by omega) (by omega) (I.w b) hwb.le
    have hsub : socialCost I own (t - 1) H ≤ socialCost I own (t - 1) univ := by
      unfold socialCost
      apply Finset.sum_le_sum_of_subset_of_nonneg (subset_univ H)
      intro a _ _
      unfold Instance.cost
      exact Finset.sum_nonneg (fun x _ => hv.2 a x)
    have hlt : ((t - 1 : ℕ) : ℝ) * I.w b < (d : ℝ) * I.w b := by
      apply mul_lt_mul_of_pos_right _ hwb
      exact_mod_cast (show t - 1 < d by omega)
    linarith
  · push Not at hcase
    have ih1 := ih d (by omega) (by omega) (I.w b) hwb.le
    -- decompose
    have hsc_t := sc_items I own t univ
    have hsc_d := sc_items I own d univ
    have hsplit := items_split (rcS I own univ) d t hcase.le
    have hHt := sc_items I own t H
    have hHsplit := items_split (rcS I own H) d t hcase.le
    -- H's cost after round t is at least 3 W_H
    have hHt3 : 3 * WH ≤ socialCost I own t H := by
      refine le_trans hHcost ?_
      unfold socialCost
      apply Finset.sum_le_sum
      intro a _
      exact cost_mono I hv a (bundle_mono own a (by omega))
    -- the H-part of [1,d] is at most sc^d
    have hHd : ∑ e ∈ (itemInterval 1 d : Finset (Fin m)), rcS I own H e ≤
        ∑ e ∈ (itemInterval 1 d : Finset (Fin m)), rcS I own univ e :=
      Finset.sum_le_sum (fun e _ => rcS_mono I hv own H e)
    -- pointwise bound on (d, t]
    have hpt : ∀ e ∈ (itemInterval (d + 1) t : Finset (Fin m)),
        rcS I own univ e + rcS I own H e ≤ I.v b e := by
      intro e he
      simp only [itemInterval, mem_filter, mem_univ, true_and] at he
      have hbact : b ∈ activeSet I own e := by
        simp only [activeSet, mem_filter, mem_univ, true_and]
        constructor
        · exact lt_of_le_of_lt (cost_mono I hv b (bundle_mono own b (by omega))) hbA
        · exact C6.le_of_gt_lastAbove' I b (I.w b) e (by omega)
      rcases hrun e with ⟨hemp, _⟩ | ⟨a, ha, hoa, hmin, htie⟩
      · rw [hemp] at hbact; simp at hbact
      · rw [rcS_some I own univ e a hoa, rcS_some I own H e a hoa]
        have hle := hmin b hbact
        simp only [mem_univ, if_true]
        by_cases haH : a ∈ H
        · rw [if_pos haH]
          simp only [hH, mem_filter, mem_univ, true_and] at haH
          have hstrict : I.v a e < I.v b e := by
            rcases eq_or_lt_of_le hle with heq | hlt
            · have := htie b hbact heq.symm; linarith
            · exact hlt
          have := two_mul_le I hI a b e hstrict
          linarith
        · rw [if_neg haH]; linarith
    have hsum := Finset.sum_le_sum hpt
    rw [Finset.sum_add_distrib] at hsum
    have hVs := C6.V_split I b d t hcase.le
    have hcostb : I.cost b (itemInterval (d + 1) t) =
        ∑ e ∈ (itemInterval (d + 1) t : Finset (Fin m)), I.v b e := rfl
    have hag := agent_bound I hI b t u hu
    -- assemble
    have key : socialCost I own t univ ≤ I.cost b (itemInterval 1 t) := by
      have hdw : (d : ℝ) * I.w b ≤ WH := le_trans hdlow hdcap
      have ih1' : socialCost I own d univ ≤ WH + d * I.w b := by
        simpa [hWH, hH] using ih1
      nlinarith
    linarith

/-- Claim 5, in the stronger form `sc^{h-1}(N) < 2(W_1 + ⋯ + W_p)` (when `p < k`). -/
theorem claim_5_main (I : Instance (Fin n) (Fin m)) (hI : IsCanonical I)
    (own : Fin m → Option (Fin n)) (hrun : IsAlgorithm1Run I own)
    (h p : ℕ) (hh : IsFirstUnallocated own h) (hp : IsLastGroupBefore I h p) :
    socialCost I own (h - 1) univ < 3 * ∑ s ∈ Icc 1 p, groupTotal I s := by
  have hv : I.Valid := hI.1
  obtain ⟨hh1, hhm, -, halloc⟩ := hh
  obtain ⟨hp1, hpk, -, hlast⟩ := hp
  have hIcc : (Icc 1 p : Finset ℕ) = Ico 1 (p + 1) := by
    ext x; simp only [mem_Icc, mem_Ico]; omega
  have hX := C6.sum_groupTotal_lt I (p + 1)
  rw [hIcc, hX]
  set u := groupWeight I (p + 1) with hu
  have hfil : univ.filter (fun a => u < I.w a) = univ.filter (fun b => groupOf I b < p + 1) := by
    ext a
    simp only [mem_filter, mem_univ, true_and]
    have hga := Grp.groupOf_le I a
    have hwa := Grp.groupWeight_groupOf I a
    by_cases hpk' : p + 1 ≤ numGroups I
    · constructor
      · intro hlt
        by_contra hge
        push Not at hge
        have := C6.groupWeight_anti I (q := p + 1) (q' := groupOf I a) (by omega) hge hga.2
        rw [hwa] at this
        linarith
      · intro hlt
        have := C6.groupWeight_lt I (q := groupOf I a) (q' := p + 1) hga.1 hlt hpk'
        rw [hwa] at this
        exact this
    · have hu0 : u = 0 := by
        rw [hu]; unfold groupWeight; rw [dif_neg (by omega)]
      rw [hu0]
      constructor
      · intro _; omega
      · intro _; exact hv.1 a
  have hu0 : 0 ≤ u := by
    rw [hu]; unfold groupWeight
    split_ifs with hc
    · exact (C6.groupWeight_pos I hv hc.1 hc.2).le |> fun h => by
        have := C6.groupWeight_pos I hv hc.1 hc.2
        unfold groupWeight at this; rw [dif_pos hc] at this; exact this.le
    · exact le_refl 0
  have hinv := invariant I hI own hrun h hhm halloc (h - 1) (by omega) u hu0
  rw [hfil] at hinv
  set X := ∑ b ∈ univ.filter (fun b => groupOf I b < p + 1), I.w b with hXdef
  have hXpos : 0 < X := by
    obtain ⟨b, hb⟩ := C1.exists_groupOf I 1 le_rfl (by omega)
    apply Finset.sum_pos (fun j _ => hv.1 j) ⟨b, by simp [hb]; omega⟩
  by_cases hpk' : p + 1 ≤ numGroups I
  · have hth := hlast (p + 1) (by omega) hpk'
    have hupos : 0 < u := C6.groupWeight_pos I hv (by omega) hpk'
    unfold threshold at hth
    rw [hX, ← hu, lt_div_iff₀ hupos] at hth
    have hcast : ((h - 1 : ℕ) : ℝ) = (h : ℝ) - 1 := by
      rw [Nat.cast_sub hh1]; simp
    rw [hcast] at hinv
    linarith
  · have hu0' : u = 0 := by
      rw [hu]; unfold groupWeight; rw [dif_neg (by omega)]
    rw [hu0'] at hinv
    simp only [mul_zero, add_zero] at hinv
    linarith

end ChoresWMMS.C5

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

noncomputable section

namespace ChoresWMMS.C8

open Finset

variable {n m : ℕ} [NeZero n]

/-- On a canonical instance no run of Algorithm 1 has a first unallocated item: Claim 5 and
Claim 1 contradict each other. -/
theorem no_first_unallocated (I : Instance (Fin n) (Fin m)) (hI : IsCanonical I)
    (own : Fin m → Option (Fin n)) (hrun : IsAlgorithm1Run I own)
    (h p : ℕ) (hfirst : IsFirstUnallocated own h) (hlast : IsLastGroupBefore I h p) : False := by
  have hc5 := C5.claim_5_main I hI own hrun h p hfirst hlast
  obtain ⟨hh1, hhm, hnone', hmin⟩ := hfirst
  obtain ⟨hp1, hpk, hpthr, -⟩ := hlast
  set e0 : Fin m := ⟨h - 1, by omega⟩ with he0def
  have he0 : e0.val + 1 = h := by simp [he0def]; omega
  have hnone : own e0 = none := hnone' e0 he0
  have hact : activeSet I own e0 = ∅ := by
    rcases hrun e0 with ⟨h1, _⟩ | ⟨a, _, hsome, _⟩
    · exact h1
    · rw [hnone] at hsome; exact absurd hsome (by simp)
  have hval : I.Valid := hI.1
  have hexit : ∀ a, groupOf I a ≤ p → 3 * I.w a ≤ I.cost a (bundleAfter own (h - 1) a) := by
    intro a hap
    have hv : I.v a e0 ≤ I.w a := by
      have h1 := C1.claim_1_main I hI a e0 p hp1 hpk (by
        have : ((e0.val + 1 : ℕ) : ℝ) = h := by exact_mod_cast he0
        rw [this]; linarith)
      have h2 : groupWeight I p ≤ I.w a := by
        rw [← Grp.groupWeight_groupOf I a]
        exact C6.groupWeight_anti I (Grp.groupOf_le I a).1 hap hpk
      linarith
    by_contra hlt
    push Not at hlt
    have hmem : a ∈ activeSet I own e0 := by
      simp only [activeSet, mem_filter, mem_univ, true_and]
      have he : e0.val = h - 1 := by omega
      rw [he]; exact ⟨hlt, hv⟩
    rw [hact] at hmem
    simp at hmem
  have hcostnn : ∀ a, 0 ≤ I.cost a (bundleAfter own (h - 1) a) :=
    fun a => Finset.sum_nonneg (fun x _ => hval.2 a x)
  have hlow : 3 * ∑ s ∈ Icc 1 p, groupTotal I s ≤ socialCost I own (h - 1) univ := by
    have hIcc : (Icc 1 p : Finset ℕ) = Ico 1 (p + 1) := by
      ext x; simp only [mem_Icc, mem_Ico]; omega
    rw [hIcc, C6.sum_groupTotal_lt, Finset.mul_sum]
    unfold socialCost
    calc ∑ b ∈ univ.filter (fun b => groupOf I b < p + 1), 3 * I.w b
        ≤ ∑ b ∈ univ.filter (fun b => groupOf I b < p + 1),
            I.cost b (bundleAfter own (h - 1) b) := by
          apply Finset.sum_le_sum
          intro b hb
          simp only [mem_filter, mem_univ, true_and] at hb
          exact hexit b (by omega)
      _ ≤ ∑ b, I.cost b (bundleAfter own (h - 1) b) :=
          Finset.sum_le_sum_of_subset_of_nonneg (filter_subset _ _)
            (fun b _ _ => hcostnn b)
  linarith

end ChoresWMMS.C8

open ChoresWMMS in
theorem solution {n m : ℕ} [NeZero n] (I : Instance (Fin n) (Fin m)) (hI : IsCanonical I)
    (own : Fin m → Option (Fin n)) (hrun : IsAlgorithm1Run I own)
    (del : ℕ → Fin n) (hdel : IsLastToExit I own del)
    (h p : ℕ) (hh : IsFirstUnallocated own h) (hp : IsLastGroupBefore I h p) (i : ℕ)
    (hi2 : 2 ≤ i)
    (hit : i + 1 ≤ (delegatingGroups (lastExpensive I del) (exitOfGroup I own del) p).length)
    (hprev : ∀ i', 1 ≤ i' → i' < i → delegInequality I own del
      (delegatingGroups (lastExpensive I del) (exitOfGroup I own del) p) i') :
    delegInequality I own del
      (delegatingGroups (lastExpensive I del) (exitOfGroup I own del) p) i :=
  (ChoresWMMS.C8.no_first_unallocated I hI own hrun h p hh hp).elim
