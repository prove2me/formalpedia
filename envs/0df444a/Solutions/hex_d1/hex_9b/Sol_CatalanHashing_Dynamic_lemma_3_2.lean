-- Prove2me | solution 1 for CatalanHashing.Dynamic.lemma_3_2
-- status  : ACCEPTED   (prove)
-- author  : @ajhconway
-- created : 2026-12-03T06:12:18.409348+00:00
-- url     : https://prove2.me/submissions/bdd249e6-9753-403b-a5c1-083b55f91400

import Definitions.hex_fe.hex_9b.Def_CatalanHashing_Dynamic_Static

open CatalanHashing.Dynamic MeasureTheory
open scoped ENNReal Classical

private theorem distance_lt {m : ℕ} (a b : Fin m) : cdist a b < m :=
  Nat.mod_lt _ (Nat.zero_lt_of_lt a.isLt)

private theorem distance_shift {m : ℕ} (a : Fin m) (j : ℕ) (hj : j < m) :
    cdist a (shift a j) = j := by
  change (((a.val + j) % m) + m - a.val) % m = j
  by_cases h : a.val + j < m
  · rw [Nat.mod_eq_of_lt h]
    have hsum : a.val + j + m - a.val = j + m := by omega
    rw [hsum, Nat.add_mod_right, Nat.mod_eq_of_lt hj]
  · have hmod : (a.val + j) % m = a.val + j - m := by
      rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by have := a.isLt; omega)]
    rw [hmod]
    have hsum : a.val + j - m + m - a.val = j := by omega
    rw [hsum, Nat.mod_eq_of_lt hj]

private theorem shift_distance {m : ℕ} (a b : Fin m) : shift a (cdist a b) = b := by
  apply Fin.ext
  change (a.val + ((b.val + m - a.val) % m)) % m = b.val
  have ha := a.isLt
  have hb := b.isLt
  by_cases h : a.val ≤ b.val
  · have hmod : (b.val + m - a.val) % m = b.val - a.val := by
      rw [Nat.mod_eq_sub_mod (by omega)]
      have hsub : b.val + m - a.val - m = b.val - a.val := by omega
      rw [hsub, Nat.mod_eq_of_lt (by omega)]
    rw [hmod, show a.val + (b.val - a.val) = b.val by omega, Nat.mod_eq_of_lt hb]
  · rw [Nat.mod_eq_of_lt (by omega : b.val + m - a.val < m)]
    rw [show a.val + (b.val + m - a.val) = b.val + m by omega]
    rw [Nat.add_mod_right, Nat.mod_eq_of_lt hb]

private theorem shift_shift {m : ℕ} (t : Fin m) (i j : ℕ) :
    shift (shift t i) j = shift t (i + j) := by
  apply Fin.ext
  change (((t.val + i) % m) + j) % m = (t.val + (i + j)) % m
  rw [Nat.mod_add_mod, Nat.add_assoc]

/-- Express a cyclic distance in the coordinates of a cut at `t`. -/
private theorem distance_from_cut {m : ℕ} (t a b : Fin m) :
    cdist a b =
      if cdist t a ≤ cdist t b then cdist t b - cdist t a
      else m + cdist t b - cdist t a := by
  let i := cdist t a
  let j := cdist t b
  have hi : i < m := distance_lt _ _
  have hj : j < m := distance_lt _ _
  change cdist a b = if i ≤ j then j - i else m + j - i
  by_cases h : i ≤ j
  · simp only [if_pos h]
    have he : shift a (j - i) = b := by
      calc
        shift a (j - i) = shift (shift t i) (j - i) := by rw [show shift t i = a from shift_distance _ _]
        _ = shift t j := by rw [shift_shift, show i + (j - i) = j by omega]
        _ = b := shift_distance _ _
    rw [← he, distance_shift _ _ (by omega)]
  · simp only [if_neg h]
    have he : shift a (m + j - i) = b := by
      calc
        shift a (m + j - i) = shift (shift t i) (m + j - i) := by
          rw [show shift t i = a from shift_distance _ _]
        _ = shift t (j + m) := by rw [shift_shift, show i + (m + j - i) = j + m by omega]
        _ = shift t j := by
          apply Fin.ext
          change (t.val + (j + m)) % m = (t.val + j) % m
          rw [← Nat.add_assoc, Nat.add_mod_right]
        _ = b := shift_distance _ _
    rw [← he, distance_shift _ _ (by omega)]

/-- In a scan from the item's home cell, every word precedes or equals its final word. -/
private theorem before_end {m : ℕ} {ι : Type*} {len : ι → ℕ} (hlen : ∀ x, 1 ≤ len x)
    {c : ι → Fin m} {occ : Occupancy m ι} (h : IsCatalanPlacement len c occ)
    {x : ι} {d e : Fin m} {i : ℕ} (hd : occ d = some (x,i))
    (he : occ e = some (x,len x - 1)) : cdist (c x) d ≤ cdist (c x) e := by
  obtain ⟨a,ha,_⟩ := h.1.2.1 x 0 (hlen x)
  have hi := h.1.1 d x i hd
  by_cases hl : i = len x - 1
  · subst i
    rw [(h.1.2.1 x _ hi).unique hd he]
  · have hde := h.1.2.2 x i _ a d e ha hd he (by omega)
    have hae := (h.2.2 x a e ha he).1
    rw [distance_from_cut (c x) a e, if_pos hae, distance_from_cut (c x) a d] at hde
    have := distance_lt (c x) e
    split at hde <;> omega

/-- A negative query from a home cell has the same stopping tests as the positive query
for the item with farthest last word among those sharing that home. -/
private theorem home_cost {m : ℕ} {ι : Type*} [Fintype ι] {len : ι → ℕ}
    (hlen : ∀ x, 1 ≤ len x) {c : ι → Fin m} {occ : Occupancy m ι}
    (h : IsCatalanPlacement len c occ) (j : Fin m) (hh : homeBit c j) :
    ∃ x, c x = j ∧ queryCost len c occ none j = queryCost len c occ (some x) j := by
  classical
  have endExists (x : ι) := h.1.2.1 x (len x - 1) (by have := hlen x; omega)
  let e := fun x => (endExists x).choose
  have he (x : ι) : occ (e x) = some (x,len x - 1) := (endExists x).choose_spec.1
  let group := Finset.univ.filter (fun x => c x = j)
  have mem_group (x : ι) : x ∈ group ↔ c x = j := by simp [group]
  obtain ⟨x,hx,hm⟩ := group.exists_max_image (fun y => cdist j (e y))
      (by obtain ⟨z,hz⟩ := hh; exact ⟨z,(mem_group z).mpr hz⟩)
  have hxj := (mem_group x).mp hx
  have hstop : stopBit c occ (e x) := by
    refine ⟨x,_,he x,?_⟩
    intro y hy d i hd
    have hle := before_end hlen h hd (he y)
    rw [hy,hxj] at hle
    rw [hxj]
    exact hle.trans (hm y ((mem_group y).mpr (hy.trans hxj)))
  have equiv (d : Fin m) : queryStopsAt len c occ none j d ↔ queryStopsAt len c occ (some x) j d := by
    constructor
    · rintro (hempty | ⟨_,heq,_⟩ | ⟨y,_,hy,hl,hs⟩)
      · exact Or.inl hempty
      · cases heq
      · by_cases heq : x = y
        · subst y
          exact Or.inr (Or.inl ⟨x,rfl,hl⟩)
        · exact Or.inr (Or.inr ⟨y,fun eq => heq (Option.some.inj eq),hy,hl,hs⟩)
    · rintro (hempty | ⟨y,heq,hl⟩ | ⟨y,_,hy,hl,hs⟩)
      · exact Or.inl hempty
      · obtain rfl := Option.some.inj heq
        have hlast : d = e x := (endExists x).choose_spec.2 d hl
        exact Or.inr (Or.inr ⟨x,by simp,hxj,hl,hlast ▸ hstop⟩)
      · exact Or.inr (Or.inr ⟨y,by simp,hy,hl,hs⟩)
  exact ⟨x,hxj, by simp only [queryCost, equiv]⟩

private theorem sum_costs {m : ℕ} {ι : Type*} [Fintype ι] {len : ι → ℕ}
    (hlen : ∀ x, 1 ≤ len x) {c : ι → Fin m} {occ : Occupancy m ι}
    (h : IsCatalanPlacement len c occ) :
    ∑ j, queryCost len c occ none j ≤ m + ∑ x, queryCost len c occ (some x) (c x) := by
  classical
  let L := fun x => queryCost len c occ (some x) (c x)
  have pointwise (j : Fin m) : queryCost len c occ none j ≤
      1 + ∑ x, (if c x = j then L x else 0) := by
    by_cases hh : homeBit c j
    · obtain ⟨x,hx,heq⟩ := home_cost hlen h j hh
      have hb := Finset.single_le_sum (f := fun z => if c z = j then L z else 0)
        (fun z _ => Nat.zero_le _) (Finset.mem_univ x)
      rw [if_pos hx] at hb
      rw [heq, show queryCost len c occ (some x) j = L x by simp [L,hx]]
      exact le_trans hb (Nat.le_add_left _ _)
    · simp [queryCost,hh]
  calc
    _ ≤ ∑ j, (1 + ∑ x, if c x = j then L x else 0) := Finset.sum_le_sum (fun j _ => pointwise j)
    _ = _ := by
      rw [Finset.sum_add_distrib, Finset.sum_comm (s := Finset.univ) (t := Finset.univ)
        (f := fun j x => if c x = j then L x else 0)]
      simp [L]

private theorem volume_le {m : ℕ} {ι : Type*} [Fintype ι] {len : ι → ℕ}
    {occ : Occupancy m ι} (h : IsPlacement len occ) : ∑ x, len x ≤ m := by
  classical
  let dst (p : Σ x, Fin (len x)) := (h.2.1 p.1 p.2.val p.2.isLt).choose
  have val (p : Σ x, Fin (len x)) : occ (dst p) = some (p.1,p.2.val) :=
    (h.2.1 p.1 _ p.2.isLt).choose_spec.1
  have inj : Function.Injective dst := by
    rintro ⟨x,i⟩ ⟨y,j⟩ eq
    have heq := Option.some.inj ((val _).symm.trans ((congrArg occ eq).trans (val _)))
    obtain ⟨rfl, hij⟩ := Prod.mk.inj heq
    exact congrArg (Sigma.mk x) (Fin.ext hij)
  simpa using Fintype.card_le_of_injective dst inj

/-- Every statistic of the placement and its home cells is measurable, since the joint
table description has countable range and measurable fibres. -/
private theorem measurable_table {m : ℕ} {ι Ω : Type*} [Fintype ι] [MeasurableSpace Ω]
    (c : Ω → ι → Fin m) (o : Ω → Occupancy m ι)
    (hc : ∀ v : ι → Fin m, MeasurableSet {ω | c ω = v})
    (ho : ∀ b : Occupancy m ι, MeasurableSet {ω | o ω = b})
    (f : (ι → Fin m) → Occupancy m ι → ℝ≥0∞) :
    Measurable fun ω => f (c ω) (o ω) := by
  let T := (ι → Fin m) × Occupancy m ι
  let : MeasurableSpace T := ⊤
  let encode : Ω → T := fun ω => (c ω, o ω)
  have henc : Measurable encode := by
    apply measurable_to_countable'
    rintro ⟨v,b⟩
    convert (hc v).inter (ho b) using 1
    ext ω
    change (c ω, o ω) = (v, b) ↔ c ω = v ∧ o ω = b
    exact ⟨Prod.mk.inj, fun ⟨hv, hb⟩ => hv ▸ hb ▸ rfl⟩
  exact (measurable_from_top (f := fun p : T => f p.1 p.2)).comp henc

/-- Lemma 3.2 (negative queries versus positive queries). In a static Catalan table whose
(random) placement follows an arbitrary rule, if every stored item `x` has expected positive
query scan cost at most `C |x|`, then a negative query for a key whose canonical cell is
uniform and independent of the table has expected scan cost at most `1 + C`. -/
theorem solution {m : ℕ} [NeZero m] {ι : Type*} [Fintype ι] (len : ι → ℕ)
    (hlen : ∀ x, 1 ≤ len x) {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    [IsProbabilityMeasure P] (cS : Ω → ι → Fin m) (occ : Ω → Occupancy m ι)
    (hcS : ∀ v : ι → Fin m, MeasurableSet {ω | cS ω = v})
    (hocc : ∀ o : Occupancy m ι, MeasurableSet {ω | occ ω = o})
    (hcat : ∀ ω, IsCatalanPlacement len (cS ω) (occ ω)) (C : ℝ) (hC : 0 ≤ C)
    (hpos : ∀ x, ∫⁻ ω, (queryCost len (cS ω) (occ ω) (some x) (cS ω x) : ℝ≥0∞) ∂P ≤
      ENNReal.ofReal (C * len x)) :
    ∫⁻ p : Ω × Fin m, (queryCost len (cS p.1) (occ p.1) none p.2 : ℝ≥0∞)
        ∂(P.prod (PMF.uniformOfFintype (Fin m)).toMeasure) ≤ ENNReal.ofReal (1 + C) := by
  classical
  let L := fun x ω => (queryCost len (cS ω) (occ ω) (some x) (cS ω x) : ℝ≥0∞)
  let D := fun ω j => (queryCost len (cS ω) (occ ω) none j : ℝ≥0∞)
  let U := (PMF.uniformOfFintype (Fin m)).toMeasure
  let r : ℝ≥0∞ := (m : ℝ≥0∞)⁻¹
  have hL (x : ι) : Measurable (L x) :=
    measurable_table cS occ hcS hocc (fun c o => (queryCost len c o (some x) (c x) : ℝ≥0∞))
  have hD : Measurable fun p : Ω × Fin m => D p.1 p.2 :=
    measurable_from_prod_countable_left (fun j =>
      measurable_table cS occ hcS hocc (fun c o => (queryCost len c o none j : ℝ≥0∞)))
  have cancel : (m : ℝ≥0∞) * r = 1 :=
    ENNReal.mul_inv_cancel (by exact_mod_cast NeZero.ne m) (by simp)
  have atom (j : Fin m) : U {j} = r := by
    simp [U,r,PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton _),PMF.uniformOfFintype_apply]
  have conditional (ω : Ω) : ∫⁻ j, D ω j ∂U ≤ 1 + (∑ x, L x ω) * r := by
    have hb : ∑ j, D ω j ≤ (m : ℝ≥0∞) + ∑ x, L x ω := by
      dsimp [D,L]
      exact_mod_cast sum_costs hlen (hcat ω)
    rw [lintegral_fintype]
    simp only [atom, ← Finset.sum_mul]
    calc
      _ ≤ ((m : ℝ≥0∞) + ∑ x, L x ω) * r := mul_le_mul_left hb r
      _ = _ := by rw [add_mul,cancel]
  have havg : (∫⁻ p : Ω × Fin m, D p.1 p.2 ∂(P.prod U)) ≤
      1 + (∑ x, ∫⁻ ω, L x ω ∂P) * r := by
    rw [lintegral_prod _ hD.aemeasurable]
    calc
      _ ≤ ∫⁻ ω, 1 + (∑ x, L x ω) * r ∂P := lintegral_mono conditional
      _ = _ := by
        rw [lintegral_add_left measurable_const, lintegral_mul_const r (Finset.measurable_sum _ (fun x _ => hL x)),
          lintegral_finsetSum _ (fun x _ => hL x)]
        simp
  obtain ⟨ω₀⟩ := nonempty_of_isProbabilityMeasure P
  have capacity : (∑ x, (len x : ℝ≥0∞)) ≤ m := by
    exact_mod_cast volume_le (hcat ω₀).1
  have total : (∑ x, ∫⁻ ω, L x ω ∂P) ≤ ENNReal.ofReal C * m := by
    calc
      _ ≤ ∑ x, ENNReal.ofReal (C * len x) := Finset.sum_le_sum (fun x _ => hpos x)
      _ = ENNReal.ofReal C * ∑ x, (len x : ℝ≥0∞) := by simp [ENNReal.ofReal_mul hC,Finset.mul_sum]
      _ ≤ _ := mul_le_mul_right capacity _
  calc
    _ ≤ 1 + (∑ x, ∫⁻ ω, L x ω ∂P) * r := havg
    _ ≤ 1 + (ENNReal.ofReal C * m) * r := add_le_add_right (mul_le_mul_left total r) 1
    _ = _ := by rw [mul_assoc,cancel,mul_one,ENNReal.ofReal_add (by norm_num) hC]; simp
