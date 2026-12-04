-- Prove2me | solution 1 for CatalanHashing.Dynamic.ps_tagged_arrival
-- status  : ACCEPTED   (prove)
-- author  : @ajhconway
-- created : 2026-12-03T18:09:38.533956+00:00
-- url     : https://prove2.me/submissions/ffacec5c-a330-44d1-a6dc-57330056be2c

import Theorems.hex_6e.hex_70.Thm_CatalanHashing_Dynamic_lemma_3_3
import Theorems.hex_75.hex_07.Thm_CatalanHashing_Dynamic_fsch_clock_correct
import Theorems.hex_5c.hex_56.Thm_CatalanHashing_Dynamic_ps_line_reversal

open CatalanHashing.Dynamic MeasureTheory
open scoped ENNReal Classical
namespace FSCHDeadline
universe u
theorem distance_lt {m : ℕ} (a b : Fin m) : cdist a b < m :=
  Nat.mod_lt _ (Nat.zero_lt_of_lt a.isLt)

theorem distance_shift {m : ℕ} (a : Fin m) (j : ℕ) (hj : j < m) :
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

theorem shift_distance {m : ℕ} (a b : Fin m) : shift a (cdist a b) = b := by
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

theorem shift_shift {m : ℕ} (t : Fin m) (i j : ℕ) :
    shift (shift t i) j = shift t (i + j) := by
  apply Fin.ext
  change (((t.val + i) % m) + j) % m = (t.val + (i + j)) % m
  rw [Nat.mod_add_mod, Nat.add_assoc]

/-- Express a cyclic distance in the coordinates of a cut at `t`. -/
theorem distance_from_cut {m : ℕ} (t a b : Fin m) :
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

theorem distance_self {m : ℕ} (t : Fin m) : cdist t t = 0 := by
  have ht := t.isLt
  simp [cdist, show t.val + m - t.val = m by omega]

theorem distance_eq_zero {m : ℕ} {t d : Fin m} (h : cdist t d = 0) : d = t := by
  rw [← shift_distance t d, h]
  apply Fin.ext
  simp [shift, Nat.mod_eq_of_lt t.isLt]

theorem mem_scan {m : ℕ} (t d : Fin m) : d ∈ scanFrom t := by
  exact List.mem_map.mpr ⟨cdist t d, List.mem_range.mpr (distance_lt _ _), shift_distance _ _⟩

theorem sorted_scan {m : ℕ} (t : Fin m) :
    (scanFrom t).Pairwise (fun a b => cdist t a < cdist t b) := by
  rw [scanFrom, List.pairwise_map]
  apply List.Pairwise.imp_of_mem (S := fun i j => cdist t (shift t i) < cdist t (shift t j))
      _ List.pairwise_lt_range
  intro i j hi hj hij
  rwa [distance_shift _ _ (List.mem_range.mp hi), distance_shift _ _ (List.mem_range.mp hj)]

noncomputable def freeScan {m : ℕ} {ι : Type u}
    (occ : Occupancy m ι) (t : Fin m) : List (Fin m) :=
  (scanFrom t).filter (fun d => decide (occ d = none))

theorem mem_freeScan {m : ℕ} {ι : Type u} (occ : Occupancy m ι) (t d : Fin m) :
    d ∈ freeScan occ t ↔ occ d = none := by
  simp [freeScan, mem_scan]

theorem sorted_freeScan {m : ℕ} {ι : Type u} (occ : Occupancy m ι) (t : Fin m) :
    (freeScan occ t).Pairwise (fun a b => cdist t a < cdist t b) :=
  (sorted_scan t).filter _

theorem mem_take_of_distance_le {m : ℕ} {ι : Type u} {occ : Occupancy m ι}
    {t d e : Fin m} {n : ℕ} (he : e ∈ (freeScan occ t).take n)
    (hd : occ d = none) (hle : cdist t d ≤ cdist t e) :
    d ∈ (freeScan occ t).take n := by
  let cells := freeScan occ t
  by_contra h
  have hmem : d ∈ cells.take n ++ cells.drop n := by
    rw [List.take_append_drop]
    exact (mem_freeScan ..).mpr hd
  have hdrop : d ∈ cells.drop n := (List.mem_append.mp hmem).resolve_left h
  have hs : (cells.take n ++ cells.drop n).Pairwise (fun a b => cdist t a < cdist t b) := by
    rw [List.take_append_drop]
    exact sorted_freeScan occ t
  exact (not_lt_of_ge hle) ((List.pairwise_append.mp hs).2.2 e he d hdrop)


theorem home_prefix {m : ℕ} {ι : Type u} (len : ι → ℕ) (c : ι → Fin m)
    (order : List ι) (hnd : order.Nodup) :
    (∀ d x j, bottomUp len c order d = some (x,j) → x ∈ order) ∧
    ∀ x a e, bottomUp len c order a = some (x,0) → bottomUp len c order e = some (x,len x - 1) →
      cdist (c x) a ≤ cdist (c x) e ∧
      ∀ k ≤ cdist (c x) e, bottomUp len c order (shift (c x) k) ≠ none := by
  induction order using List.reverseRecOn with
  | nil => simp [bottomUp]
  | append_singleton order y ih =>
    have nd := List.nodup_append.mp hnd
    obtain ⟨oldMem, oldPrefix⟩ := ih nd.1
    let old := bottomUp len c order
    let cells := (freeScan old (c y)).take (len y)
    let new := placeItem len c old y
    have cell (d : Fin m) : new d = if d ∈ cells then some (y,cells.idxOf d) else old d := rfl
    have fresh : y ∉ order := fun hy => nd.2.2 _ hy _ (List.mem_singleton_self _) rfl
    have prev (d : Fin m) (hd : old d ≠ none) : new d ≠ none := by
      rw [cell]; split_ifs <;> simp_all
    have inserted (d : Fin m) (j : ℕ) (h : new d = some (y,j)) :
        d ∈ cells ∧ cells.idxOf d = j := by
      rw [cell] at h
      split_ifs at h with hd
      · exact ⟨hd, (Prod.mk.inj (Option.some.inj h)).2⟩
      · exact (fresh (oldMem d y j h)).elim
    have other (d : Fin m) (x : ι) (j : ℕ) (hxy : x ≠ y) (h : new d = some (x,j)) :
        old d = some (x,j) := by
      rw [cell] at h
      split_ifs at h with hd
      · exact (hxy (Prod.mk.inj (Option.some.inj h)).1.symm).elim
      · exact h
    have same : bottomUp len c (order ++ [y]) = new := by simp [new,old,bottomUp]
    rw [same]
    constructor
    · intro d x j hx
      by_cases hxy : x = y
      · simp [hxy]
      · exact List.mem_append_left _ (oldMem d x j (other d x j hxy hx))
    · intro x a e ha he
      by_cases hxy : x = y
      · subst x
        obtain ⟨ha, hi⟩ := inserted a 0 ha
        obtain ⟨he, hj⟩ := inserted e _ he
        have hs : cells.Pairwise (fun d b => cdist (c y) d < cdist (c y) b) :=
          (sorted_freeScan old (c y)).take
        constructor
        · by_cases hae : a = e
          · simp [hae]
          · have ia := List.idxOf_lt_length_of_mem ha
            have ie := List.idxOf_lt_length_of_mem he
            have hlt : cells.idxOf a < cells.idxOf e := by
              by_contra! hn
              have eq : cells.idxOf a = cells.idxOf e := by omega
              exact hae ((List.getElem_idxOf ia).symm.trans (by simpa only [eq] using List.getElem_idxOf ie))
            have hp := List.pairwise_iff_getElem.mp hs _ _ ia ie hlt
            simpa only [List.getElem_idxOf] using hp.le
        · intro k hk
          let d := shift (c y) k
          change new d ≠ none
          by_cases hd : old d = none
          · have hdist : cdist (c y) d = k := distance_shift _ _ (lt_of_le_of_lt hk (distance_lt _ _))
            have hmem : d ∈ cells := mem_take_of_distance_le he hd (hdist ▸ hk)
            simp [cell d, hmem]
          · exact prev d hd
      · obtain ⟨h1,h2⟩ := oldPrefix x a e (other a x _ hxy ha) (other e x _ hxy he)
        exact ⟨h1,fun k hk => prev _ (h2 k hk)⟩

theorem before_end {m : ℕ} {ι : Type*} {len : ι → ℕ} (hlen : ∀ x, 1 ≤ len x)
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


variable {m : ℕ} {ι : Type u} [Fintype ι]

noncomputable def mass (len : ι → ℕ) (p : ι → Prop) : ℕ :=
  ∑ x ∈ Finset.univ.filter p, len x

noncomputable def words (len : ι → ℕ) (p : ι → Prop) : Finset (Σ _ : ι, ℕ) :=
  (Finset.univ.filter p).sigma fun x => Finset.range (len x)

@[simp] theorem word_mem {len : ι → ℕ} {p : ι → Prop} (x : ι) (j : ℕ) :
    Sigma.mk x j ∈ words len p ↔ p x ∧ j < len x := by simp [words]

theorem words_card (len : ι → ℕ) (p : ι → Prop) : (words len p).card = mass len p := by
  simp [words,mass,Finset.card_sigma]

/-- If all words of the selected items lie in a cell set, that set can hold their total length. -/
theorem mass_le_cells {len : ι → ℕ} {occ : Occupancy m ι} (hp : IsPlacement len occ)
    (p : ι → Prop) (s : Finset (Fin m))
    (inc : ∀ x j d, p x → occ d = some (x,j) → d ∈ s) : mass len p ≤ s.card := by
  rw [← words_card]
  let W := words len p
  have mem (w : ↥W) : p w.val.1 ∧ w.val.2 < len w.val.1 := (word_mem ..).mp w.property
  let loc (w : ↥W) := (hp.2.1 w.val.1 w.val.2 (mem w).2).choose
  have spec (w : ↥W) : occ (loc w) = some (w.val.1,w.val.2) := (hp.2.1 _ _ (mem w).2).choose_spec.1
  let f (w : ↥W) : ↥s := ⟨loc w, inc _ _ _ (mem w).1 (spec w)⟩
  have hinj : Function.Injective f := by
    intro w v hv
    have he : loc w = loc v := congrArg Subtype.val hv
    have hh := spec w
    rw [he,spec v] at hh
    obtain ⟨h1,h2⟩ := Prod.mk.inj (Option.some.inj hh)
    exact Subtype.ext (Sigma.ext h1.symm (heq_of_eq h2.symm))
  simpa [W] using Fintype.card_le_of_injective f hinj

/-- Count in the opposite direction by taking the unique word stored at each selected cell. -/
theorem cells_le_mass {len : ι → ℕ} {occ : Occupancy m ι} (hp : IsPlacement len occ)
    (p : ι → Prop) (s : Finset (Fin m))
    (inc : ∀ d ∈ s, ∃ x j, occ d = some (x,j) ∧ p x) : s.card ≤ mass len p := by
  rw [← words_card]
  let word (d : ↥s) : Σ _ : ι, ℕ := ⟨(inc d.val d.property).choose, (inc d.val d.property).choose_spec.choose⟩
  have spec (d : ↥s) : occ d.val = some ((word d).1, (word d).2) ∧ p (word d).1 :=
    (inc d.val d.property).choose_spec.choose_spec
  let f (d : ↥s) : ↥(words len p) := ⟨word d, (word_mem ..).mpr ⟨(spec d).2,hp.1 _ _ _ (spec d).1⟩⟩
  have hinj : Function.Injective f := by
    intro d e he
    have h1 := (spec d).1
    have h2 := (spec e).1
    have hw : word d = word e := congrArg Subtype.val he
    rw [← hw] at h2
    exact Subtype.ext ((hp.2.1 _ _ (hp.1 _ _ _ h1)).unique h1 h2)
  simpa using Fintype.card_le_of_injective f hinj

noncomputable def arc (q : Fin m) (n : ℕ) := (Finset.range n).image (shift q)

theorem arc_card (q : Fin m) {n : ℕ} (hn : n ≤ m) : (arc q n).card = n := by
  rw [arc, Finset.card_image_of_injOn, Finset.card_range]
  intro i hi j hj eq
  have a := distance_shift q i (lt_of_lt_of_le (Finset.mem_range.mp hi) hn)
  have b := distance_shift q j (lt_of_lt_of_le (Finset.mem_range.mp hj) hn)
  rw [eq,b] at a
  exact a.symm

theorem arc_mem (q d : Fin m) {n : ℕ} (hn : n ≤ m) : d ∈ arc q n ↔ cdist q d < n := by
  constructor
  · rintro hd
    obtain ⟨k,hk,rfl⟩ := Finset.mem_image.mp hd
    have h := Finset.mem_range.mp hk
    simpa [distance_shift q k (h.trans_le hn)] using h
  · intro h
    exact Finset.mem_image.mpr ⟨_,Finset.mem_range.mpr h,shift_distance q d⟩

theorem global_gap {len : ι → ℕ} {occ : Occupancy m ι} (hp : IsPlacement len occ)
    (room : ∑ x, len x < m) : ∃ z, occ z = none := by
  by_contra! h
  have b := cells_le_mass hp (fun _ => True) Finset.univ (by
    intro d _
    obtain ⟨⟨x,j⟩,hd⟩ := Option.ne_none_iff_exists'.mp (h d)
    exact ⟨x,j,hd,trivial⟩)
  simp [mass] at b
  omega

theorem word_path {len : ι → ℕ} (hlen : ∀ x, 1 ≤ len x) {c : ι → Fin m} {occ : Occupancy m ι}
    (hp : IsCatalanPlacement len c occ) {x : ι} {d : Fin m} {j : ℕ} (hd : occ d = some (x,j)) :
    ∀ s, cdist (c x) s ≤ cdist (c x) d → occ s ≠ none := by
  obtain ⟨e,he,_⟩ := hp.1.2.1 x (len x - 1) (by have := hlen x; omega)
  obtain ⟨a,ha,_⟩ := hp.1.2.1 x 0 (hlen x)
  intro s hs
  simpa [shift_distance] using (hp.2.2 x a e ha he).2 (cdist (c x) s) (hs.trans (before_end hlen hp hd he))

theorem cut_word {len : ι → ℕ} (hlen : ∀ x, 1 ≤ len x) {c : ι → Fin m} {occ : Occupancy m ι}
    (hp : IsCatalanPlacement len c occ) {z d : Fin m} (hz : occ z = none) {x : ι} {j : ℕ}
    (hd : occ d = some (x,j)) : 0 < cdist z (c x) ∧ cdist z (c x) ≤ cdist z d := by
  have hn : ¬ cdist (c x) z ≤ cdist (c x) d := fun h => word_path hlen hp hd z h hz
  rw [distance_from_cut z (c x) z, distance_self, distance_from_cut z (c x) d] at hn
  split at hn <;> split at hn <;> omega

theorem mass_filter (len : ι → ℕ) (p : ι → Prop) [DecidablePred p] :
    mass len p = ∑ x ∈ Finset.univ.filter p, len x := by
  unfold mass
  congr 1
  ext x
  simp

omit [Fintype ι] in
theorem previous_gap {occ : Occupancy m ι} (gap : ∃ z, occ z = none) (d : Fin m) :
    ∃ z, occ z = none ∧ ∀ s, 0 < cdist z s → cdist z s ≤ cdist z d → occ s ≠ none := by
  let G := Finset.univ.filter (fun z => occ z = none)
  obtain ⟨z,hz,hmin⟩ := G.exists_min_image (fun z => cdist z d) (by
    obtain ⟨z,hz⟩ := gap; exact ⟨z,by simp [G,hz]⟩)
  refine ⟨z,(Finset.mem_filter.mp hz).2,?_⟩
  intro s hs hsd hem
  have h := hmin s (by simp [G,hem])
  rw [distance_from_cut z s d, if_pos hsd] at h
  omega

/-- A gap bounds the demand in every backward window. Conversely, the cells since the last gap witness excess demand at an occupied cell. -/
theorem load_iff {len : ι → ℕ} (hlen : ∀ x, 1 ≤ len x) {c : ι → Fin m} {occ : Occupancy m ι}
    (hp : IsCatalanPlacement len c occ) (room : ∑ x, len x < m) (d : Fin m) :
    loadOccupied len c d ↔ occ d ≠ none := by
  constructor
  · rintro ⟨j,hj,hjlt⟩ hem
    let s := (arc d (m-j))ᶜ
    have hcard : s.card = j := by simp [s,Finset.card_compl,arc_card d (Nat.sub_le m j)]; omega
    have bound := mass_le_cells hp.1 (fun x => cdist (c x) d ≤ j) s (by
      intro x i e hx he
      obtain ⟨hpos,hle⟩ := cut_word hlen hp hem he
      rw [distance_from_cut d (c x) d,distance_self,if_neg (by omega)] at hx
      change e ∈ (arc d (m-j))ᶜ
      rw [Finset.mem_compl,arc_mem d e (Nat.sub_le m j)]
      omega)
    rw [hcard] at bound
    apply Nat.not_lt_of_ge bound
    rwa [mass_filter]
  · intro hd
    obtain ⟨z,hz,fill⟩ := previous_gap (global_gap hp.1 room) d
    let k := cdist z d
    have hk : k < m := distance_lt .. 
    have hpos : 0 < k := Nat.pos_of_ne_zero (fun e => hd ((distance_eq_zero e) ▸ hz))
    let s := (arc z (k+1)).erase z
    have hzmem := (arc_mem z z (n := k+1) (by omega)).mpr (by rw [distance_self]; omega)
    have hcard : s.card = k := by
      rw [Finset.card_erase_of_mem hzmem,arc_card z (by omega)]; omega
    have bound := cells_le_mass hp.1 (fun x => cdist (c x) d ≤ k-1) s (by
      intro e he
      obtain ⟨hne,hm⟩ := Finset.mem_erase.mp he
      have hle := (arc_mem z e (by omega)).mp hm
      have hep : 0 < cdist z e := Nat.pos_of_ne_zero (fun eq => hne (distance_eq_zero eq))
      obtain ⟨⟨x,j⟩,ho⟩ := Option.ne_none_iff_exists'.mp (fill e hep (by omega))
      obtain ⟨cxpos,cxle⟩ := cut_word hlen hp hz ho
      refine ⟨x,j,ho,?_⟩
      rw [distance_from_cut z (c x) d, if_pos (show cdist z (c x) ≤ cdist z d by change _ ≤ k; omega)]
      change k - _ ≤ k-1
      omega)
    rw [hcard] at bound
    refine ⟨k-1,by omega,?_⟩
    have hless : k-1 < k := by omega
    rw [mass_filter] at bound
    exact hless.trans_le bound
end FSCHDeadline
open MeasureTheory CatalanHashing.Dynamic CatalanHashing.Dynamic.FairSojourn
open scoped ENNReal Classical
universe u

private theorem measurable_canonical (m : ℕ) [NeZero m] : Measurable (canonical m) := by
  apply measurable_to_countable'
  intro j
  have hf : Measurable fun u : unitInterval => min ⌊(m : ℝ) * (u : ℝ)⌋₊ (m-1) := by fun_prop
  convert hf (measurableSet_singleton j.val) using 1
  ext u
  exact Fin.ext_iff

section Schedule
open FairSojourn
variable {Ω ι β : Type*} [MeasurableSpace Ω] [MeasurableSpace β]
private abbrev MR (Ω : Type*) [MeasurableSpace Ω] := {f : Ω → ℝ // Measurable f}
private def evalTags (xs : List (ι × MR Ω)) (w : Ω) : List (ι × ℝ) :=
  xs.map fun p => (p.1, p.2.val w)

private theorem mif {p : Ω → Prop} [DecidablePred p] {f g : Ω → β}
    (hf : Measurable f) (hs : MeasurableSet {w | p w}) (hg : Measurable g) :
    Measurable fun w => if p w then f w else g w := hf.ite hs hg

private theorem advance_m (fs : List (MR Ω)) (v d : MR Ω) :
    Measurable fun w => advance (v.val w) (d.val w) (fs.map fun f => f.val w) := by
  classical
  induction fs generalizing v d with
  | nil => exact v.property
  | cons f fs ih =>
    let k : ℝ := fs.length + 1
    let t : MR Ω := ⟨fun w => k * (f.val w - v.val w), measurable_const.mul (f.2.sub v.2)⟩
    have h := (mif (v.2.add (d.2.div_const k)) (measurableSet_le d.2 t.2)
      (ih f ⟨fun w => d.val w - t.val w, d.2.sub t.2⟩))
    simpa [advance, k, t] using mif (ih v d) (measurableSet_le f.2 v.2) h

private theorem insert_m (x : ι) (f : MR Ω) (xs : List (ι × MR Ω))
    (G : Ω → List (ι × ℝ) → β)
    (hg : ∀ ys : List (ι × MR Ω), Measurable fun w => G w (evalTags ys w)) :
    Measurable fun w => G w ((evalTags xs w).orderedInsert
      (fun a b : ι × ℝ => a.2 ≤ b.2) (x, f.val w)) := by
  classical
  induction xs generalizing G with
  | nil => exact hg [(x,f)]
  | cons p ps ih =>
    have htail := ih (fun w l => G w ((p.1,p.2.val w)::l))
      (fun ys => hg (p::ys))
    have both := mif (hg ((x,f)::p::ps)) (measurableSet_le f.2 p.2.property) htail
    convert both using 1
    funext w
    simp only [evalTags, List.map_cons, List.orderedInsert]
    split_ifs <;> rfl

private theorem fold_tags_m (len : ι → ℕ) (arr : ι → MR Ω) (order : List ι)
    (time v : MR Ω) (tags : List (ι × MR Ω)) (G : Ω → List (ι × ℝ) → β)
    (hg : ∀ l : List (ι × MR Ω), Measurable fun w => G w (evalTags l w)) :
    Measurable fun w => G w ((order.foldl (admitJob len (fun x => (arr x).val w))
      (⟨time.val w, v.val w, evalTags tags w⟩ : Clock ι)).finishes) := by
  induction order generalizing time v tags with
  | nil => exact hg tags
  | cons x xs ih =>
    let d : MR Ω := ⟨fun w => (arr x).val w - time.val w, (arr x).2.sub time.2⟩
    let fs := tags.map Prod.snd
    let nv : MR Ω := ⟨_, advance_m fs v d⟩
    let f : MR Ω := ⟨fun w => nv.val w + len x, nv.2.add measurable_const⟩
    have step := insert_m x f tags (fun w l => G w ((xs.foldl
      (admitJob len (fun y => (arr y).val w))
      (⟨(arr x).val w,nv.val w,l⟩ : Clock ι)).finishes))
      (fun ys => ih (arr x) nv ys)
    simpa [admitJob, evalTags, fs, f, nv, d, List.map_map, Function.comp_def] using step

end Schedule
set_option maxHeartbeats 1600000 in
private theorem tags_observe {ι : Type*} [Fintype ι] (m : ℕ) [NeZero m] (len : ι → ℕ)
    {β : Type*} [MeasurableSpace β] (f : List (ι × ℝ) → β) (hf : ∀ l : List (ι × MR (ι → unitInterval)), Measurable fun h => f (evalTags l h)) :
    Measurable fun h : ι → unitInterval => f (finishTags m len h) := by
  let C := ι → Fin m
  let B := ι → ι → Bool
  let homes (h : ι → unitInterval) : C := fun z => canonical m (h z)
  have hc : Measurable homes := measurable_pi_lambda _ (fun z =>
    (measurable_canonical m).comp (measurable_pi_apply z))
  let arr (x : ι) (h : ι → unitInterval) :=
    FairSojourn.arrival (FairSojourn.lapStart m len (homes h)) (h x)
  have ha (x : ι) : Measurable (arr x) :=
    ((measurable_of_finite (fun c : C => (cdist (FairSojourn.lapStart m len c) (c x) : ℝ))).comp hc).add
      ((measurable_const.mul (measurable_subtype_coe.comp (measurable_pi_apply x))).fract)
  let cmp (h : ι → unitInterval) : B := fun x y => decide (arr x h ≤ arr y h)
  have hb : Measurable cmp := by
    apply measurable_pi_lambda
    intro x
    apply measurable_pi_lambda
    intro y
    have e (p : Prop) [Decidable p] : (if p then true else false) = decide p := by by_cases hp : p <;> simp [hp]
    simpa only [cmp, e] using (measurable_const (a := true)).ite
      (measurableSet_le (ha x) (ha y)) (measurable_const (a := false))
  let run (p : (ι → unitInterval) × B) :=
    let order := (Finset.univ : Finset ι).toList.mergeSort p.2
    let tags := (order.foldl (FairSojourn.admitJob len (fun y => arr y p.1))
      (⟨0,0,[]⟩ : FairSojourn.Clock ι)).finishes
    f tags
  have branch (cmp' : B) : Measurable (fun h : ι → unitInterval => run (h,cmp')) := by
    dsimp only [run]
    exact fold_tags_m len (fun x => ⟨arr x, ha x⟩) ((Finset.univ : Finset ι).toList.mergeSort cmp') ⟨fun _ => 0,measurable_const⟩ ⟨fun _ => 0,measurable_const⟩ []
      (fun _ l => f l) hf
  have hr : Measurable run := measurable_from_prod_countable_left branch
  change Measurable fun h : ι → unitInterval => run (h,cmp h)
  exact hr.comp (measurable_id.prodMk hb)

private theorem active_meas {Ω ι : Type*} [MeasurableSpace Ω] (len : ι → ℕ) (tags : List (ι × MR Ω))
    (level : MR Ω) : Measurable fun w => activeCount len (evalTags tags w) (level.val w) := by
  induction tags with
  | nil => exact measurable_const
  | cons p ps ih =>
    have hs := (measurableSet_le (p.2.2.sub_const (len p.1 : ℝ)) level.2).inter (measurableSet_lt level.2 p.2.2)
    have hh := mif (p := fun w => p.2.val w - len p.1 ≤ level.val w ∧ level.val w < p.2.val w) (ih.add_const 1) hs ih
    simpa [evalTags,activeCount,List.filter_cons,apply_ite List.length] using hh

private theorem service_meas {Ω ι : Type*} [MeasurableSpace Ω] (len : ι → ℕ) (tags : List (ι × MR Ω))
    (x : ι) (k : ℕ) : Measurable fun w => serviceTail len (evalTags tags w) x k := by
  have key (xs : List (ι × MR Ω)) : Measurable fun w => ((evalTags xs w).lookup x).getD 0 := by
    induction xs with
    | nil => exact measurable_const
    | cons p ps ih =>
      by_cases he : x = p.1
      · simpa [evalTags,List.lookup_cons,he] using p.2.2
      · have hb := beq_eq_false_iff_ne.mpr he
        simpa [evalTags,List.lookup_cons,hb] using ih
  let lift (p : ι × MR Ω) : ι × MR (Ω × unitInterval) := (p.1,⟨_,p.2.2.comp measurable_fst⟩)
  let t : MR (Ω × unitInterval) := ⟨fun p => ((evalTags tags p.1).lookup x).getD 0 - len x + p.2.val * len x,
    (((key tags).comp measurable_fst).sub_const _).add ((measurable_subtype_coe.comp measurable_snd).mul_const _)⟩
  have hm := active_meas len (tags.map lift) t
  have hs := measurableSet_lt (measurable_const (a := k)) hm
  have ind := mif (measurable_const (a := (1:ℝ≥0∞))) hs (measurable_const (a := 0))
  convert ind.lintegral_prod_right' (ν := (volume : Measure unitInterval)) using 1
  funext w
  apply lintegral_congr
  intro u
  dsimp only [serviceTail,t,lift,evalTags,List.map_map,Function.comp_def]
  simp only [List.map_map,Function.comp_def, Function.comp_apply]
  split <;> rename_i h1 <;> first | exact if_pos h1 | exact if_neg h1 | simp only [h1,if_true,if_false]



open MeasureTheory Set Filter
open scoped Classical ENNReal
namespace PSVolume
private theorem glue_involution {Ω J : Type*} [MeasurableSpace Ω] [Countable J] [MeasurableSpace J]
    [MeasurableSingletonClass J] (μ : Measure Ω) (C : Set Ω) (hC : MeasurableSet C)
    (f : Ω → Ω) (hm : Measurable f) (part : Ω → J) (hp : Measurable part)
    (charts : J → Ω → Ω) (mp : ∀ j, MeasurePreserving (charts j) μ μ)
    (agree : ∀ v ∈ C, charts (part v) v = f v)
    (rev : ∀ᵐ v ∂μ, v ∈ C → f v ∈ C ∧ f (f v) = v) :
    MeasurePreserving f (μ.restrict C) (μ.restrict C) := by
  let ν := μ.restrict C
  have dom : ν.map f ≤ ν := by
    apply Measure.le_iff.mpr
    intro B hB
    rw [Measure.map_apply hm hB]
    change μ.restrict C (f ⁻¹' B) ≤ μ.restrict C B
    rw [Measure.restrict_apply (hm hB),Measure.restrict_apply hB]
    let X (j : J) := ((f ⁻¹' B) ∩ C) ∩ part ⁻¹' {j}
    let Y (j : J) := (B ∩ C) ∩ (part ∘ f) ⁻¹' {j}
    have hcover : (⋃ j, X j) = (f ⁻¹' B) ∩ C := by ext v; simp [X]
    have Ymeas (j : J) : MeasurableSet (Y j) := (hB.inter hC).inter ((hp.comp hm) (measurableSet_singleton _))
    have bound (j : J) : μ (X j) ≤ μ (Y j) := by
      rw [← (mp j).measure_preimage (Ymeas j).nullMeasurableSet]
      apply measure_mono_ae
      filter_upwards [rev] with v hrev hv
      obtain ⟨⟨hBv,hCv⟩,hj⟩ := hv
      have h := hrev hCv
      have eq : part v = j := hj
      change charts j v ∈ Y j
      rw [← eq,agree v hCv]
      exact ⟨⟨hBv,h.1⟩,by change part (f (f v)) = part v; rw [h.2]⟩
    have dis : Pairwise (Function.onFun Disjoint Y) := by
      intro i j hn
      apply Set.disjoint_left.mpr
      exact fun v hi hj => hn (hi.2.symm.trans hj.2)
    calc
      _ = μ (⋃ j, X j) := congrArg μ hcover.symm
      _ ≤ ∑' j, μ (X j) := measure_iUnion_le _
      _ ≤ ∑' j, μ (Y j) := ENNReal.tsum_le_tsum bound
      _ = μ (⋃ j, Y j) := (measure_iUnion dis Ymeas).symm
      _ ≤ _ := measure_mono (iUnion_subset fun _ => inter_subset_left)
  have d : (ν.map f).map f = ν := by
    rw [Measure.map_map hm hm]
    conv_rhs => rw [← Measure.map_id (μ := ν)]
    apply Measure.map_congr
    filter_upwards [ae_restrict_of_ae (s := C) rev,ae_restrict_mem hC] with v hr hc
    exact (hr hc).2
  exact ⟨hm,dom.antisymm (by simpa only [d] using Measure.map_mono dom hm)⟩
end PSVolume

open MeasureTheory Set Filter Topology
open scoped Classical ENNReal Interval
namespace CatalanHashing.Dynamic.PSService
variable {ι : Type*} [Fintype ι]
private theorem rate_m (a d : ι → ℝ) : Measurable (rate a d) := by
  let b (t : ℝ) (i : ι) := decide (a i ≤ t ∧ t < d i)
  have hb : Measurable b := measurable_pi_lambda _ (fun i => by
    have eq (p : Prop) [Decidable p] : (if p then true else false) = decide p := by by_cases h : p <;> simp [h]
    have hp : MeasurableSet {t : ℝ | a i ≤ t ∧ t < d i} :=
      (measurableSet_le (measurable_const (a := a i)) measurable_id).inter (measurableSet_lt measurable_id (measurable_const (a := d i)))
    simpa only [b,eq] using (measurable_const (a := true)).ite
      hp (measurable_const (a := false)))
  let read (v : ι → Bool) : ℝ := ((Finset.univ.filter (fun i => v i)).card : ℝ)⁻¹
  convert (measurable_of_finite read).comp hb using 1
  funext t
  simp [rate,active,read,b,Function.comp_def]

private theorem rate_nn (a d : ι → ℝ) (t : ℝ) : 0 ≤ rate a d t := by unfold rate; positivity
private theorem rate_le (a d : ι → ℝ) (t : ℝ) : rate a d t ≤ 1 := by
  by_cases h : (active a d t).card = 0
  · simp [rate,h]
  · apply inv_le_one_of_one_le₀
    exact_mod_cast Nat.one_le_iff_ne_zero.mpr h

private theorem rate_int (a d : ι → ℝ) (l r : ℝ) : IntervalIntegrable (rate a d) volume l r := by
  apply (intervalIntegrable_const (μ := volume) (a := l) (b := r) (c := (1:ℝ))).mono_fun
    (rate_m a d).aestronglyMeasurable
  exact Filter.Eventually.of_forall (fun t => by simpa [Real.norm_eq_abs,abs_of_nonneg (rate_nn a d t)] using rate_le a d t)

private theorem recv_add (a d : ι → ℝ) (l t r : ℝ) :
    received a d l t + received a d t r = received a d l r :=
  intervalIntegral.integral_add_adjacent_intervals (rate_int ..) (rate_int ..)

private theorem recv_pos (a d : ι → ℝ) {x : ι} {l r : ℝ} (hx : a x ≤ l) (hl : l < r)
    (he : r ≤ d x) : 0 < received a d l r := by
  have lower (t : ℝ) (ht : t ∈ Ioo l r) : (Fintype.card ι : ℝ)⁻¹ ≤ rate a d t := by
    have hm : x ∈ active a d t := Finset.mem_filter.mpr ⟨Finset.mem_univ _,hx.trans ht.1.le,ht.2.trans_le he⟩
    have pos : 0 < (active a d t).card := Finset.card_pos.mpr ⟨x,hm⟩
    exact inv_anti₀ (by exact_mod_cast pos) (by exact_mod_cast Finset.card_le_univ (active a d t))
  have h := intervalIntegral.integral_mono_on_of_le_Ioo (μ := volume) hl.le intervalIntegrable_const
    (rate_int a d l r) lower
  have hcard : 0 < (Fintype.card ι : ℝ) := by letI : Nonempty ι := ⟨x⟩; exact_mod_cast Fintype.card_pos
  exact lt_of_lt_of_le (by rw [intervalIntegral.integral_const]; simp; exact mul_pos (sub_pos.mpr hl) (inv_pos.mpr hcard)) h

private theorem recv_congr_before (a d e : ι → ℝ) {l t : ℝ} (hlt : l ≤ t)
    (agree : ∀ i, d i = e i ∨ t ≤ min (d i) (e i)) :
    received a d l t = received a e l t := by
  have eq (u : ℝ) (hu : u ∈ Ioo l t) : rate a d u = rate a e u := by
    have same : active a d u = active a e u := by
      ext i
      rcases agree i with h | h
      · simp [active,h]
      · simp [active,hu.2.trans_le (h.trans (min_le_left ..)),hu.2.trans_le (h.trans (min_le_right ..))]
    rw [rate,rate,same]
  exact le_antisymm
    (intervalIntegral.integral_mono_on_of_le_Ioo hlt (rate_int ..) (rate_int ..) (fun u hu => (eq u hu).le))
    (intervalIntegral.integral_mono_on_of_le_Ioo hlt (rate_int ..) (rate_int ..) (fun u hu => (eq u hu).ge))

private theorem unique (size a d e : ι → ℝ) (hd : Valid size a d) (he : Valid size a e) : d = e := by
  by_contra hn
  let S := Finset.univ.filter (fun i => d i ≠ e i)
  have hex : ∃ i, d i ≠ e i := Function.ne_iff.mp hn
  obtain ⟨x,hx,hmin⟩ := S.exists_min_image (fun i => min (d i) (e i)) (by
    obtain ⟨i,hi⟩ := hex; exact ⟨i,Finset.mem_filter.mpr ⟨Finset.mem_univ _,hi⟩⟩)
  let t := min (d x) (e x)
  have agree (i : ι) : d i = e i ∨ t ≤ min (d i) (e i) := by
    by_cases h : d i = e i
    · exact Or.inl h
    · exact Or.inr (hmin i (Finset.mem_filter.mpr ⟨Finset.mem_univ _,h⟩))
  have h := recv_congr_before a d e (le_min (hd x).1.le (he x).1.le) agree
  rcases lt_or_gt_of_ne (Finset.mem_filter.mp hx).2 with lt | gt
  · rw [min_eq_left lt.le,(hd x).2] at h
    have extra := recv_pos a e (x := x) (hd x).1.le lt le_rfl
    linarith [recv_add a e (a x) (d x) (e x),(he x).2]
  · rw [min_eq_right gt.le,(he x).2] at h
    have extra := recv_pos a d (x := x) (he x).1.le gt le_rfl
    linarith [recv_add a d (a x) (e x) (d x),(hd x).2]
end CatalanHashing.Dynamic.PSService
open MeasureTheory Matrix
open scoped Classical ENNReal
namespace CatalanHashing.Dynamic.ProcessorSharingLine
variable {ι : Type*} [Fintype ι] [DecidableEq ι]

private theorem up_pos (k : ℕ) : 0 < up k := by
  unfold up; split_ifs with h
  · norm_num
  · have hk : (0:ℝ) < k := by exact_mod_cast Nat.pos_of_ne_zero h
    positivity

private theorem chosen {s : Finset ι} {v : ι → ℝ} {j : ι} (h : chooseEvent s v = some j) :
    j ∈ s ∧ ∀ i ∈ s, v j ≤ v i := by
  exact ⟨Finset.mem_toList.mp (List.mem_of_find?_eq_some h),by simpa using List.find?_some h⟩

private theorem exists_chosen {s : Finset ι} {v : ι → ℝ} (hs : s.Nonempty) :
    ∃ j, chooseEvent s v = some j := by
  obtain ⟨j,hj,hmin⟩ := s.exists_min_image v hs
  cases h : chooseEvent s v with
  | some i => exact ⟨i,rfl⟩
  | none => exact False.elim ((List.find?_eq_none.mp h j (Finset.mem_toList.mpr hj)) (by simpa using hmin))

private def admissible (size : ι → ℝ) : List ι → Finset ι → Finset ι → (ι → ℝ) → Prop
  | [],s,p,_ => s = ∅ ∧ p = ∅
  | j::js,s,p,v => j ∈ s ∪ p ∧ (∀ i ∈ s ∪ p, v j ≤ v i) ∧
    admissible size js (toggle s j) (p.erase j) (transition size s j v)

private theorem toggle_disjoint {s p : Finset ι} (hd : Disjoint s p) (j : ι) :
    Disjoint (toggle s j) (p.erase j) := by
  rw [Finset.disjoint_left] at hd ⊢
  intro i hi hp
  obtain ⟨hne,hm⟩ := Finset.mem_erase.mp hp
  by_cases hj : j ∈ s
  · exact hd (Finset.mem_of_mem_erase (by simpa [toggle,hj] using hi)) hm
  · have his : i ∈ s := by simpa [toggle,hj,hne] using hi
    exact hd his hm

private theorem trace_ok (size : ι → ℝ) (n : ℕ) (s p : Finset ι) (v : ι → ℝ)
    (hd : Disjoint s p) (hn : s.card + 2*p.card ≤ n) :
    admissible size (trace size n s p v) s p v := by
  induction n generalizing s p v with
  | zero =>
    have es : s = ∅ := Finset.card_eq_zero.mp (by omega)
    have ep : p = ∅ := Finset.card_eq_zero.mp (by omega)
    exact ⟨es,ep⟩
  | succ n ih =>
    rw [trace]
    split
    next he =>
      have hem : ¬ (s∪p).Nonempty := by
        intro h
        obtain ⟨i,hi⟩ := exists_chosen (v := v) h
        simp [hi] at he
      simpa [admissible] using Finset.not_nonempty_iff_eq_empty.mp hem
    next j he =>
      obtain ⟨hmem,hmin⟩ := chosen he
      refine ⟨hmem,hmin,ih _ _ _ (toggle_disjoint hd _) ?_⟩
      by_cases h : j ∈ s
      · have hnot := Finset.disjoint_left.mp hd h
        simp only [toggle,if_pos h,Finset.erase_eq_of_notMem hnot,Finset.card_erase_of_mem h]
        have := Finset.card_pos.mpr (show s.Nonempty from ⟨j,h⟩)
        omega
      · have hp := (Finset.mem_union.mp hmem).resolve_left h
        simp [toggle,h,Finset.card_erase_of_mem hp,Finset.card_insert_of_notMem h]
        have hnz := Finset.card_pos.mpr (show p.Nonempty from ⟨j,hp⟩)
        omega

private def futureR (s p : Finset ι) : Finset ι := (s ∪ p)ᶜ

private inductive Walk (size : ι → ℝ) : Finset ι → Finset ι → (ι → ℝ) → List ι →
    Finset ι → Finset ι → (ι → ℝ) → Prop
  | nil (s p v) : Walk size s p v [] s p v
  | cons {s p v j js s' p' v'} (mem : j ∈ s ∪ p)
      (least : ∀ i ∈ s ∪ p, v j ≤ v i)
      (rest : Walk size (toggle s j) (p.erase j) (transition size s j v) js s' p' v') :
      Walk size s p v (j::js) s' p' v'

private def Bounds (size : ι → ℝ) (s p : Finset ι) (v : ι → ℝ) (t : ℝ) :=
  (∀ i ∈ s ∪ p, t ≤ v i) ∧ (∀ i ∈ futureR s p, v i ≤ t) ∧
  ∀ i ∈ s, v i ≤ t + (s.card:ℝ) * size i

private theorem forward_bounds {size : ι → ℝ} (hpos : ∀ i, 0 < size i) {s p : Finset ι}
    {v : ι → ℝ} {t : ℝ} {j : ι} (hd : Disjoint s p) (ht : Bounds size s p v t)
    (mem : j ∈ s ∪ p) (least : ∀ i ∈ s ∪ p, v j ≤ v i) :
    Bounds size (toggle s j) (p.erase j) (transition size s j v) (v j) := by
  have htime := ht.1 j mem
  have upper {i : ι} (hi : i ∈ s) : v i - v j ≤ (s.card:ℝ)*size i := by
    linarith [ht.2.2 i hi]
  by_cases hj : j ∈ s
  · have hnot := Finset.disjoint_left.mp hd hj
    let S := s.erase j
    have hc : s.card = S.card+1 := (Finset.card_erase_add_one hj).symm
    have coeff : 0 < (up S.card)⁻¹ := inv_pos.mpr (up_pos _)
    rw [toggle,if_pos hj,Finset.erase_eq_of_notMem hnot,transition,if_pos hj]
    change Bounds size S p (event S j (up S.card)⁻¹ 0 v) (v j)
    constructor
    · intro i hi
      have he : i ≠ j := by
        rcases Finset.mem_union.mp hi with h | h
        · exact (Finset.mem_erase.mp h).1
        · exact fun e => hnot (e ▸ h)
      by_cases h : i ∈ S
      · have hv := least i (Finset.mem_union_left _ (Finset.mem_of_mem_erase h))
        simp only [event,if_neg he,if_pos h]; linarith [mul_nonneg coeff.le (sub_nonneg.mpr hv)]
      · have hp := (Finset.mem_union.mp hi).resolve_left h
        simpa [event,he,h] using least i (Finset.mem_union_right _ hp)
    constructor
    · intro i hi
      by_cases he : i = j
      · subst i; simp [event]
      · have h' : i ∉ S ∧ i ∉ p := by simpa [futureR] using hi
        have old : i ∈ futureR s p := by simp [futureR]; exact ⟨fun h => h'.1 (Finset.mem_erase.mpr ⟨he,h⟩),h'.2⟩
        simpa [event,he,h'.1] using (ht.2.1 i old).trans htime
    · intro i hi
      have hi' := Finset.mem_erase.mp hi
      have hn : S.card ≠ 0 := Finset.card_ne_zero.mpr ⟨_,hi⟩
      have hv := mul_le_mul_of_nonneg_left (upper hi'.2) coeff.le
      have cancel : (up S.card)⁻¹ * s.card = (S.card:ℝ) := by
        rw [hc,up,if_neg hn]; push_cast; field_simp
      simp only [event,if_neg hi'.1,if_pos hi]
      rw [←mul_assoc,cancel] at hv
      linarith
  · have hjp := (Finset.mem_union.mp mem).resolve_left hj
    have hc := Finset.card_insert_of_notMem hj
    have coeff := up_pos s.card
    rw [toggle,if_neg hj,transition,if_neg hj]
    constructor
    · intro i hi
      by_cases he : i = j
      · subst i; simp [event]; exact mul_nonneg (by positivity) (hpos _).le
      · by_cases his : i ∈ s
        · have hv := least i (Finset.mem_union_left _ his)
          simp only [event,if_neg he,if_pos his]
          linarith [mul_nonneg coeff.le (sub_nonneg.mpr hv)]
        · have hp : i ∈ p := by simpa [he,his] using hi
          simpa [event,he,his] using least i (Finset.mem_union_right _ hp)
    constructor
    · intro i hi
      have h' : i ≠ j ∧ i ∉ s ∧ i ∉ p := by simp [futureR] at hi; tauto
      have old : i ∈ futureR s p := by simp [futureR,h'.2.1,h'.2.2]
      simpa [event,h'.1,h'.2.1] using (ht.2.1 i old).trans htime
    · intro i hi
      rcases Finset.mem_insert.mp hi with rfl | his
      · simp [event,hc]
      · have he : i ≠ j := fun e => hj (e ▸ his)
        have hn : s.card ≠ 0 := Finset.card_ne_zero.mpr ⟨_,his⟩
        have hv := mul_le_mul_of_nonneg_left (upper his) coeff.le
        have cancel : up s.card * s.card = (s.card:ℝ)+1 := by rw [up,if_neg hn]; field_simp
        rw [←mul_assoc,cancel] at hv
        simp only [event,if_neg he,if_pos his,hc,Nat.cast_add,Nat.cast_one]
        linarith

private theorem walk_of_admissible {size : ι → ℝ} {s p v js} (h : admissible size js s p v) :
    Walk size s p v js ∅ ∅ (runPath size js s v) := by
  induction js generalizing s p v with
  | nil => obtain ⟨rfl,rfl⟩ := h; exact .nil ..
  | cons j js ih => exact .cons h.1 h.2.1 (ih h.2.2)

private theorem full_walk (size v : ι → ℝ) :
    Walk size ∅ Finset.univ v (lineOrder size v) ∅ ∅ (lineDepartures size v) :=
  walk_of_admissible (trace_ok size _ _ _ _ (by simp) (by simp))
open CatalanHashing.Dynamic.PSService
open Set
open scoped Interval

private theorem Walk.fixed {size : ι → ℝ} {s p v js se pe ve} (h : Walk size s p v js se pe ve)
    (i : ι) (hs : i ∉ s) (hp : i ∉ p) : ve i = v i := by
  induction h with
  | nil => rfl
  | @cons s p v j js se pe ve mem least rest ih =>
    have he : i ≠ j := fun eq => by subst i; rcases Finset.mem_union.mp mem with hj|hj; exact hs hj; exact hp hj
    have hh : i ∉ toggle s j := by by_cases h : j ∈ s <;> simp [toggle,h,he,hs]
    rw [ih hh (fun hi => hp (Finset.mem_of_mem_erase hi))]
    unfold transition; split_ifs <;> simp [event,he,hs]

private theorem Walk.future_lower {size : ι → ℝ} (hpos : ∀ i, 0 < size i)
    {s p v js se pe ve} (h : Walk size s p v js se pe ve)
    (hd : Disjoint s p) {t : ℝ} (ht : Bounds size s p v t) (i : ι) (hi : i ∈ s ∪ p) : t ≤ ve i := by
  induction h generalizing t with
  | nil => exact ht.1 i hi
  | @cons s p v j js se pe ve mem least rest ih =>
    have hb := forward_bounds hpos hd ht mem least
    by_cases still : i ∈ toggle s j ∪ p.erase j
    · exact (ht.1 _ mem).trans (ih (toggle_disjoint hd _) hb still)
    · have he : i = j := by
        by_contra hn
        by_cases hj : j ∈ s <;> simp [toggle,hj,hn] at still
        all_goals simp_all
      subst i
      have hj : j ∈ s := by by_contra hn; simp [toggle,hn] at still
      rw [rest.fixed j (by simp [toggle,hj]) (Finset.notMem_erase _ _)]
      simpa [transition,hj,event] using ht.1 _ mem

private theorem residual_scale {s : Finset ι} {j i : ι} (size : ι → ℝ) (v : ι → ℝ)
    (hi : i ∈ s) (he : i ≠ j) :
    (transition size s j v i - v j) / (toggle s j).card = (v i-v j)/s.card := by
  by_cases hj : j ∈ s
  · let S := s.erase j
    have hi' : i ∈ S := Finset.mem_erase.mpr ⟨he,hi⟩
    have hn : S.card ≠ 0 := Finset.card_ne_zero.mpr ⟨_,hi'⟩
    have hc : s.card = S.card+1 := (Finset.card_erase_add_one hj).symm
    simp only [transition,if_pos hj,toggle,event,if_neg he,if_pos (show i ∈ s.erase j from hi'),add_sub_cancel_left]
    change (up S.card)⁻¹ * _ / _ = _
    rw [up,if_neg hn,hc]
    push_cast
    have hn' : (S.card:ℝ) ≠ 0 := by exact_mod_cast hn
    change (((S.card : ℝ) + 1) / (S.card : ℝ))⁻¹ * (v i - v j) / ↑S.card = (v i-v j)/(↑S.card+1)
    field_simp
  · have hn := Finset.card_ne_zero.mpr (show s.Nonempty from ⟨i,hi⟩)
    simp only [transition,toggle,if_neg hj,event,if_neg he,if_pos hi,add_sub_cancel_left,
      Finset.card_insert_of_notMem hj,Nat.cast_add,Nat.cast_one,up,if_neg hn]
    field_simp

private structure Progress (size a d : ι → ℝ) (s p : Finset ι) (v : ι → ℝ) (t : ℝ) : Prop where
  future : ∀ i ∈ p, v i = a i
  arrived : ∀ i ∈ s, a i ≤ t
  service : ∀ i ∈ s, received a d (a i) t + (v i-t)/s.card = size i
  past : ∀ i ∈ futureR s p, a i ≤ d i ∧ received a d (a i) (d i) = size i

private theorem walk_service {size a d : ι → ℝ} (hpos : ∀ i, 0 < size i)
    {s p v js se pe} (walk : Walk size s p v js se pe d) (hd : Disjoint s p)
    {t : ℝ} (ht : Bounds size s p v t) (hp : Progress size a d s p v t) (hse : se = ∅) (hpe : pe = ∅) : Valid size a d := by
  induction walk generalizing t with
  | nil =>
    subst_vars
    intro i
    obtain ⟨hlo,he⟩ := hp.past i (by simp [futureR])
    refine ⟨lt_of_le_of_ne hlo (fun eq => ?_),he⟩
    rw [eq] at he
    simp [received] at he
    linarith [hpos i]
  | @cons s p v j js se pe ve mem least rest ih =>
    have htime := ht.1 _ mem
    let u := v j
    let S := toggle s j
    let P := p.erase j
    let w := transition size s j v
    have hb := forward_bounds hpos hd ht mem least
    have same (q : ℝ) (hq : q ∈ Ioo t u) : active a ve q = s := by
      ext i
      by_cases hi : i ∈ s
      · have hlower : u ≤ ve i := by
          by_cases h1 : i ∈ S ∪ P
          · exact rest.future_lower hpos (toggle_disjoint hd j) hb i h1
          · have he : i = j := by by_contra hh; by_cases hj : j ∈ s <;> simp [S,P,toggle,hj,hh,hi] at h1
            subst i
            rw [rest.fixed j (by simp [toggle,hi]) (Finset.notMem_erase _ _)]
            simp [u,transition,hi,event]
        simp [active,hi,(hp.arrived i hi).trans hq.1.le,hq.2.trans_le hlower]
      · by_cases hpend : i ∈ p
        · have ha := (hp.future i hpend) ▸ least i (Finset.mem_union_right _ hpend)
          have hn : ¬ a i ≤ q := not_le.mpr (hq.2.trans_le ha)
          simp [active,hi,hn]
        · have old := (Walk.cons mem least rest).fixed i hi hpend
          have hb' := ht.2.1 i (by simp [futureR,hi,hpend])
          simp [active,hi,old,not_lt.mpr (hb'.trans hq.1.le)]
    have slice : received a ve t u = (u-t)/s.card := by
      unfold received
      rw [intervalIntegral.integral_congr_Ioo_of_le (g := fun _ => ((s.card:ℝ)⁻¹)) htime (fun q hq => by simp [rate,same q hq]),intervalIntegral.integral_const]
      simp [div_eq_mul_inv,u]
    have upto (i : ι) (hi : i ∈ s) :
        received a ve (a i) u + (v i-u)/s.card = size i := by
      have rateadd := recv_add a ve (a i) t u
      rw [slice] at rateadd
      have hsum := hp.service i hi
      linarith [show (u-t)/(s.card:ℝ)+(v i-u)/s.card=(v i-t)/s.card by ring]
    apply ih (toggle_disjoint hd j) hb ?_ hse hpe
    constructor
    · intro i hp'
      obtain ⟨he,hpend⟩ := Finset.mem_erase.mp hp'
      have hnot := Finset.disjoint_right.mp hd hpend
      have old := hp.future i hpend
      unfold transition; split_ifs <;> simp [event,he,hnot,old]
    · intro i hi
      by_cases he : i = j
      · subst i
        have hn : j ∉ s := by intro hj; simp [toggle,hj] at hi
        exact (hp.future _ ((Finset.mem_union.mp mem).resolve_left hn)).ge
      · have old : i ∈ s := by by_cases hj : j ∈ s <;> simpa [toggle,hj,he] using hi
        exact (hp.arrived i old).trans htime
    · intro i hi
      by_cases he : i = j
      · subst i
        have hn : j ∉ s := by intro hj; simp [toggle,hj] at hi
        have ea := hp.future _ ((Finset.mem_union.mp mem).resolve_left hn)
        simp [transition,hn,toggle,event,Finset.card_insert_of_notMem hn,← ea,received]
        field_simp
      · have old : i ∈ s := by by_cases hj : j ∈ s <;> simpa [toggle,hj,he] using hi
        rw [residual_scale size v old he]
        exact upto i old
    · intro i hi
      by_cases old : i ∈ futureR s p
      · exact hp.past i old
      · have gone : i ∈ s ∧ i = j := by
          by_cases hj : j ∈ s <;> by_cases he : i = j <;> simp_all [futureR,toggle]
        obtain ⟨hj,rfl⟩ := gone
        have ed := rest.fixed i (by simp [toggle,hj]) (Finset.notMem_erase _ _)
        have ee : ve i = v i := by simpa [transition,hj,event] using ed
        rw [ee]
        exact ⟨(hp.arrived i hj).trans htime,by simpa [u] using upto i hj⟩


private theorem line_valid (size a : ι → ℝ) (hs : ∀ i, 0 < size i) :
    Valid size a (lineDepartures size a) := by
  let t := (-∑ i, |a i| : ℝ)
  have ht : Bounds size ∅ Finset.univ a t := by
    refine ⟨fun i _ => ?_,by simp [futureR],by simp⟩
    have hb := Finset.single_le_sum (f := fun j => |a j|) (fun j _ => abs_nonneg _) (Finset.mem_univ i)
    dsimp [t]; linarith [neg_abs_le (a i)]
  apply walk_service hs (full_walk size a) (by simp) ht _ rfl rfl
  constructor <;> simp [futureR]

end CatalanHashing.Dynamic.ProcessorSharingLine
namespace CatalanHashing.Dynamic.PSService
variable {ι : Type*} [Fintype ι]
open FairSojourn
private theorem clock_sub (a d : ι → ℝ) (l r : ℝ) :
    wallClock a d r - wallClock a d l = received a d l r := by
  unfold wallClock; linarith [recv_add a d 0 l r]

private theorem clock_mono (a d : ι → ℝ) : Monotone (wallClock a d) := by
  intro u v h
  apply sub_nonneg.mp
  rw [clock_sub]
  exact intervalIntegral.integral_nonneg h (fun t _ => rate_nn a d t)

open FairSojourn
private theorem unit_affine (g : ℝ → ℝ≥0∞) (s b : ℝ) (hb : 0 < b) :
    ENNReal.ofReal b * (∫⁻ u : unitInterval, g (s + u.val*b)) = ∫⁻ v in Icc s (s+b), g v := by
  let f (u : ℝ) := s + u*b
  have rng : f '' Icc 0 1 = Icc s (s+b) := by
    ext t
    constructor
    · rintro ⟨u,⟨lo,hi⟩,rfl⟩
      dsimp [f]; constructor <;> nlinarith
    · rintro ⟨lo,hi⟩
      refine ⟨(t-s)/b,⟨div_nonneg (by linarith) hb.le,(div_le_one hb).mpr (by linarith)⟩,?_⟩
      dsimp [f]; field_simp; ring
  have hm : Monotone f := fun p q h => add_le_add_right (mul_le_mul_of_nonneg_right h hb.le) _
  have deriv (t : ℝ) : HasDerivAt f b t := by
    simpa [f] using (((hasDerivAt_id' t).mul_const b).const_add s)
  have eq := lintegral_image_eq_lintegral_deriv_mul_of_monotoneOn measurableSet_Icc
    (fun t (_ : t ∈ Icc (0:ℝ) 1) => (deriv t).hasDerivWithinAt) (hm.monotoneOn _) g
  rw [rng,lintegral_const_mul' _ _ ENNReal.ofReal_ne_top] at eq
  have lift := unitInterval.measurableEmbedding_coe.lintegral_map (μ := (volume : Measure unitInterval)) (fun u => g (f u))
  rw [unitInterval.measurePreserving_coe.map_eq] at lift
  exact (congrArg (fun q => ENNReal.ofReal b*q) lift.symm).trans eq.symm

private theorem tag_population (len : ι → ℕ) (tags : List (ι × ℝ)) (a d : ι → ℝ)
    (hv : Valid (fun i => (len i : ℝ)) a d)
    (perm : (tags.map Prod.fst).Perm (Finset.univ : Finset ι).toList)
    (tagok : ∀ p ∈ tags, p.2 = wallClock a d (d p.1))
    (t : ℝ) (i : ι) (ht : t ∈ Ioo (a i) (d i)) :
    activeCount len tags (wallClock a d t) = (active a d t).card := by
  let V := wallClock a d
  have mono := clock_mono a d
  have strict_before (q : ℝ) (hq : q < t) : V q < V t := by
    let b := max q (a i)
    have lt : b < t := max_lt hq ht.1
    have pos := recv_pos a d (x := i) (le_max_right q (a i)) lt ht.2.le
    have eq := clock_sub a d b t
    exact (mono (le_max_left q (a i))).trans_lt (sub_pos.mp (eq.trans_gt pos))
  have strict_after (q : ℝ) (hq : t < q) : V t < V q := by
    let b := min q (d i)
    have lt : t < b := lt_min hq ht.2
    have pos := recv_pos a d (x := i) ht.1.le lt (min_le_right q (d i))
    have eq := clock_sub a d t b
    exact (sub_pos.mp (eq.trans_gt pos)).trans_le (mono (min_le_left q (d i)))
  let P := fun j => a j ≤ t ∧ t < d j
  have eq (p : ι × ℝ) (hp : p ∈ tags) : (p.2 - len p.1 ≤ V t ∧ V t < p.2) ↔ P p.1 := by
    have finish := tagok p hp
    have start : p.2 - len p.1 = V (a p.1) := by
      have work := (clock_sub a d (a p.1) (d p.1)).trans (hv p.1).2
      dsimp only [V]; linarith
    rw [start,finish]
    constructor
    · rintro ⟨lo,hi⟩
      exact ⟨le_of_not_gt (fun hn => lo.not_gt (strict_after _ hn)),
        lt_of_not_ge (fun hn => hi.not_ge (mono hn))⟩
    · rintro ⟨lo,hi⟩
      exact ⟨mono lo,strict_after _ hi⟩
  have nd := perm.nodup_iff.mpr (Finset.nodup_toList _)
  have all : (tags.map Prod.fst).toFinset = Finset.univ := by
    ext j; simp only [List.mem_toFinset,perm.mem_iff,Finset.mem_toList]
  unfold activeCount
  rw [← List.countP_eq_length_filter]
  have count := nd.card_eq_countP (P := P)
  rw [all] at count
  change _ = (Finset.univ.filter P).card
  rw [count,List.countP_map]
  apply List.countP_congr
  intro p hp
  simpa [Function.comp_def,V] using eq p hp
private theorem lookup_mem (tags : List (ι × ℝ)) (nd : (tags.map Prod.fst).Nodup)
    (p : ι × ℝ) (hp : p ∈ tags) : tags.lookup p.1 = some p.2 := by
  induction tags with
  | nil => simp at hp
  | cons q qs ih =>
    obtain ⟨qk,qv⟩ := q
    simp only [List.map_cons,List.nodup_cons] at nd
    rcases List.mem_cons.mp hp with rfl | hp
    · simp [List.lookup_cons]
    · have hn : p.1 ≠ qk := fun he => nd.1 (he ▸ List.mem_map_of_mem (f := Prod.fst) hp)
      have hb : (p.1 == qk) = false := beq_eq_false_iff_ne.mpr hn
      simpa only [List.lookup_cons,hb] using ih nd.2 hp

private theorem label_finish (tags : List (ι × ℝ)) (perm : (tags.map Prod.fst).Perm (Finset.univ : Finset ι).toList)
    (F : ι → ℝ) (tags_ok : ∀ p ∈ tags, p.2 = F p.1) (i : ι) :
    (tags.lookup i).getD 0 = F i := by
  obtain ⟨p,hp,rfl⟩ := List.mem_map.mp (perm.mem_iff.mpr (show i ∈ (Finset.univ : Finset ι).toList by simp))
  rw [lookup_mem tags (perm.nodup_iff.mpr (Finset.nodup_toList _)) p hp]
  exact tags_ok p hp

open Filter
private theorem reverse_valid (a d size : ι → ℝ) (hv : Valid size a d) :
    Valid size (-d) (-a) := by
  have good (v : ι → ℝ) : ∀ᵐ t : ℝ, ∀ i, t ≠ -v i :=
    ae_all_iff.mpr (fun i => volume.ae_ne (-v i))
  have eq : ∀ᵐ t : ℝ, rate (-d) (-a) t = rate a d (-t) := by
    filter_upwards [good a, good d] with t ha hd
    have sets : active (-d) (-a) t = active a d (-t) := by
      ext i
      simp only [active,Finset.mem_filter,Finset.mem_univ,true_and,Pi.neg_apply]
      have h₁ := ha i; have h₂ := hd i
      constructor <;> rintro ⟨h,h'⟩ <;> constructor <;> grind
    simp [rate,sets]
  intro i
  refine ⟨neg_lt_neg (hv i).1,?_⟩
  unfold received
  rw [intervalIntegral.integral_congr_ae (g := fun t => rate a d (-t)) (eq.mono (fun t ht _ => ht)),
    intervalIntegral.integral_comp_neg]
  simpa [received] using (hv i).2

private noncomputable def share (a d : ι → ℝ) (i : ι) :=
  (Ioc (a i) (d i)).indicator (rate a d)

private theorem share_nn (a d : ι → ℝ) (i : ι) (t : ℝ) : 0 ≤ share a d i t :=
  Set.indicator_nonneg (fun _ _ => rate_nn ..) _

private theorem share_int (a d : ι → ℝ) (i : ι) : Integrable (share a d i) := by
  apply (integrable_indicator_iff measurableSet_Ioc).2
  exact (rate_int a d (a i) (d i)).1

private theorem share_total (a d size : ι → ℝ) (hv : Valid size a d) (i : ι) :
    ∫ t, share a d i t = size i := by
  rw [share,integral_indicator measurableSet_Ioc,← intervalIntegral.integral_of_le (hv i).1.le]
  exact (hv i).2

/-- A job extending to a boundary gives a busy suffix whose arriving jobs
have supplied at least as much work as its entire elapsed wall time. -/
private theorem busy_witness (a d size : ι → ℝ) (hv : Valid size a d) (T : ℝ)
    (x : ι) (hx : a x < T) (hdx : T ≤ d x) :
    ∃ j, a j < T ∧ T-a j ≤ ∑ i ∈ Finset.univ.filter (fun i => a j ≤ a i ∧ a i < T), size i := by
  let busy (l : ℝ) := ∀ u ∈ Ico l T, (active a d u).Nonempty
  let S := Finset.univ.filter fun i => a i < T ∧ busy (a i)
  have xs : x ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_univ _,hx,
    fun u hu => ⟨x,Finset.mem_filter.mpr ⟨Finset.mem_univ _,hu.1,hu.2.trans_le hdx⟩⟩⟩
  obtain ⟨j,hj,hm⟩ := S.exists_min_image a ⟨_,xs⟩
  obtain ⟨hjt,hbusy⟩ := (Finset.mem_filter.mp hj).2
  let s := Finset.univ.filter (fun i => a j ≤ a i ∧ a i < T)
  have older (i : ι) (ha : a i < a j) : d i < a j ∨ d i = a j := by
    apply le_iff_lt_or_eq.mp
    by_contra! crossed
    have hi : i ∈ S := by
      refine Finset.mem_filter.mpr ⟨Finset.mem_univ _,ha.trans hjt, fun u hu => ?_⟩
      rcases lt_or_ge u (a j) with h | h
      · exact ⟨i,Finset.mem_filter.mpr ⟨Finset.mem_univ _,hu.1,h.trans crossed⟩⟩
      · exact hbusy u ⟨h,hu.2⟩
    exact ha.not_ge (hm i hi)
  have good (v : ι → ℝ) : ∀ᵐ t : ℝ, ∀ i, t ≠ v i := ae_all_iff.mpr (fun i => volume.ae_ne _)
  have eq : ∀ᵐ u : ℝ, u ∈ Ι (a j) T → (∑ i ∈ s, share a d i u) = 1 := by
    filter_upwards [good a,good d,volume.ae_ne T] with u ha hd ht hu
    rw [uIoc_of_le hjt.le] at hu
    have huT := lt_of_le_of_ne hu.2 ht
    have sub : active a d u ⊆ s := by
      intro i hi
      obtain ⟨_,ai,di⟩ := Finset.mem_filter.mp hi
      refine Finset.mem_filter.mpr ⟨Finset.mem_univ _,?_,ai.trans_lt huT⟩
      by_contra! bad
      have := le_iff_lt_or_eq.mpr (older i bad)
      linarith [hu.1]
    have point (i : ι) : share a d i u = if i ∈ active a d u then rate a d u else 0 := by
      by_cases h : i ∈ active a d u
      · obtain ⟨_,ai,di⟩ := Finset.mem_filter.mp h
        simp [share, h,show u ∈ Ioc (a i) (d i) from ⟨lt_of_le_of_ne ai (Ne.symm (ha i)),di.le⟩]
      · have no : u ∉ Ioc (a i) (d i) := by
          rintro ⟨ai,di⟩
          exact h (Finset.mem_filter.mpr ⟨Finset.mem_univ _,ai.le,lt_of_le_of_ne di (hd i)⟩)
        simp [share,h,no]
    have sf : s.filter (· ∈ active a d u) = active a d u := by ext i; simp [and_iff_right_of_imp (fun hi => sub hi)]
    have hc : ((active a d u).card:ℝ) ≠ 0 := by exact_mod_cast Finset.card_ne_zero.mpr (hbusy u ⟨hu.1.le,huT⟩)
    simp_rw [point]; rw [← Finset.sum_filter,sf,Finset.sum_const,nsmul_eq_mul,rate,mul_inv_cancel₀ hc]
  refine ⟨j,hjt,?_⟩
  calc T-a j = ∫ _ : ℝ in a j..T, (1:ℝ) := by simp
       _ = ∫ u in a j..T, ∑ i ∈ s, share a d i u := (intervalIntegral.integral_congr_ae eq).symm
       _ = ∑ i ∈ s, ∫ u in a j..T, share a d i u :=
          intervalIntegral.integral_finsetSum (fun i _ => (share_int a d i).intervalIntegrable)
       _ ≤ _ := by
          apply Finset.sum_le_sum
          intro i _
          rw [intervalIntegral.integral_of_le hjt.le,← share_total a d size hv i]
          exact setIntegral_le_integral (share_int a d i) (Eventually.of_forall (share_nn a d i))
open FairSojourn
private theorem drains_gap {m : ℕ} [NeZero m] (base gap : Fin m)
    (c : ι → Fin m) (a d size : ι → ℝ) (len : ι → ℕ)
    (hv : Valid size a d) (domin : ∀ i, size i ≤ len i)
    (floors : ∀ i, (cdist base (c i) : ℝ) ≤ a i ∧ a i < cdist base (c i) + 1)
    (gap_free : ¬ loadOccupied len c gap) :
    let T : ℝ := cdist base gap + 1
    ∀ i, a i < T → d i < T := by
  intro T x ha
  by_contra! ge_end
  obtain ⟨j,hj,hwork⟩ := busy_witness a d size hv T x ha ge_end
  let r := fun i => cdist base (c i)
  let b := cdist base gap
  let k := b - r j
  have index (i : ι) (hi : a i < T) : r i ≤ b := by
    by_contra! hn
    have H : ((b+1 : ℕ) : ℝ) ≤ r i := by exact_mod_cast hn
    dsimp [T,b,r] at *
    push_cast at H
    linarith [(floors i).1]
  have bj := index j hj
  let S := Finset.univ.filter (fun i => a j ≤ a i ∧ a i < T)
  let W := Finset.univ.filter (fun i => cdist (c i) gap ≤ k)
  have sub : S ⊆ W := by
    intro i hi
    obtain ⟨_,low,high⟩ := Finset.mem_filter.mp hi
    have bi := index i high
    have ri : r j ≤ r i := by
      by_contra! hn
      have H : ((r i+1 : ℕ) : ℝ) ≤ r j := by exact_mod_cast hn
      push_cast at H
      dsimp only [r] at H
      linarith [(floors i).2,(floors j).1]
    apply Finset.mem_filter.mpr
    refine ⟨Finset.mem_univ _,?_⟩
    rw [FSCHDeadline.distance_from_cut base (c i) gap,if_pos bi]
    change b - r i ≤ b - r j
    omega
  have kb : k < m := lt_of_le_of_lt (Nat.sub_le ..) (FSCHDeadline.distance_lt base gap)
  have cap : ∑ i ∈ W, len i ≤ k := by
    by_contra! excess
    exact gap_free ⟨k,kb,excess⟩
  have tot : (∑ i ∈ S, size i) ≤ (k:ℝ) := calc
    _ ≤ ∑ i ∈ S, (len i:ℝ) := Finset.sum_le_sum (fun i _ => domin i)
    _ ≤ ∑ i ∈ W, (len i:ℝ) := Finset.sum_le_sum_of_subset_of_nonneg sub (fun _ _ _ => Nat.cast_nonneg _)
    _ ≤ _ := by exact_mod_cast cap
  have late := (floors j).2
  have keq : (k:ℝ) = (b:ℝ) - r j := by exact Nat.cast_sub bj
  change T - a j ≤ ∑ i ∈ S, size i at hwork
  change a j < (r j:ℝ) + 1 at late
  change (b:ℝ) + 1 - a j ≤ _ at hwork
  linarith

private theorem canonical_gap {m : ℕ} [NeZero m] (len : ι → ℕ) (hlen : ∀ i, 1 ≤ len i)
    (room : (∑ i, len i) < m) (c : ι → Fin m) :
    ∃ gap, ¬ loadOccupied len c gap ∧ lapStart m len c = shift gap 1 := by
  let order := (Finset.univ : Finset ι).toList
  let tab := bottomUp len c order
  have place := lemma_3_3 len hlen c order (Finset.nodup_toList _) (by simp [order]) room
  have hp : IsCatalanPlacement len c tab := ⟨place.1,place.2,(FSCHDeadline.home_prefix len c order (Finset.nodup_toList _)).2⟩
  obtain ⟨g,hg⟩ := FSCHDeadline.global_gap hp.1 room
  have gh : ¬loadOccupied len c g := fun h => ((FSCHDeadline.load_iff hlen hp room g).mp h) hg
  unfold lapStart
  generalize eq : (List.finRange m).find? _ = opt
  cases opt with
  | none =>
    have := List.find?_eq_none.mp eq g (by simp)
    simp [gh] at this
  | some g => exact ⟨g,by simpa using (List.find?_some (p := fun j => decide (¬loadOccupied len c j)) eq),rfl⟩

private theorem cut_completes {m : ℕ} [NeZero m] (len : ι → ℕ) (hlen : ∀ i, 1 ≤ len i)
    (room : (∑ i, len i) < m) (c : ι → Fin m) (a d size : ι → ℝ)
    (hv : Valid size a d) (domin : ∀ i, size i ≤ len i)
    (floors : ∀ i, (cdist (lapStart m len c) (c i) : ℝ) ≤ a i ∧ a i < cdist (lapStart m len c) (c i) + 1) :
    ∀ i, d i < m := by
  obtain ⟨g,hg,cut⟩ := canonical_gap len hlen room c
  let C := lapStart m len c
  have last : cdist C g = m-1 := by
    have mid : shift C (m-1) = g := by
      rw [show C = shift g 1 from cut,FSCHDeadline.shift_shift,show 1+(m-1)=m by have := g.isLt; omega]
      apply Fin.ext
      simp [shift,Nat.mod_eq_of_lt g.isLt]
    rw [← mid,FSCHDeadline.distance_shift C (m-1) (by have := g.isLt; omega)]
  have endeq : (cdist C g : ℝ)+1 = m := by
    rw [last,Nat.cast_sub (by have := g.isLt; omega : 1 ≤ m)]; push_cast; ring
  intro i
  apply (drains_gap C g c a d size len hv domin floors hg i _).trans_eq endeq
  have bound := FSCHDeadline.distance_lt C (c i)
  have v : ((cdist C (c i) + 1 : ℕ) : ℝ) ≤ m := by exact_mod_cast bound
  push_cast at v
  rw [endeq]
  exact (floors i).2.trans_le v
/-- A schedule may be unwrapped at any point at which no service interval crosses the cut. -/
private theorem rotate_valid (a d size : ι → ℝ) (hv : Valid size a d) (M b : ℝ)
    (range : ∀ i, 0 ≤ a i ∧ d i ≤ M) (clear : ∀ i, a i < b → d i ≤ b) :
    let shift := fun i => if a i < b then M-b else -b
    Valid size (fun i => a i + shift i) (fun i => d i + shift i) := by
  intro s i
  refine ⟨add_lt_add_left (hv i).1 _,?_⟩
  unfold received
  rw [← intervalIntegral.integral_comp_add_right (rate (fun j => a j + s j) (fun j => d j + s j)) (s i)]
  refine (intervalIntegral.integral_congr_Ioo_of_le (g := rate a d) (hv i).1.le ?_).trans (hv i).2
  intro t ht
  have eq : active (fun j => a j + s j) (fun j => d j + s j) (t + s i) = active a d t := by
    ext j
    simp only [active,Finset.mem_filter,Finset.mem_univ,true_and]
    have h₁ := range i; have h₂ := range j
    have h₃ := clear i; have h₄ := clear j
    dsimp only [s]
    split_ifs <;> constructor <;> rintro ⟨lo,hi⟩ <;> constructor <;> grind [Set.mem_Ioo]
  simp only [rate,eq]

private theorem translate_valid (a d size : ι → ℝ) (hv : Valid size a d) (c : ℝ) :
    Valid size (fun i => a i + c) (fun i => d i + c) := by
  intro i
  refine ⟨add_lt_add_left (hv i).1 _,?_⟩
  unfold received
  rw [← intervalIntegral.integral_comp_add_right (rate (fun j => a j + c) (fun j => d j + c)) c]
  refine (intervalIntegral.integral_congr_Ioo_of_le (g := rate a d) (hv i).1.le ?_).trans (hv i).2
  intro t ht
  have eq : active (fun j => a j + c) (fun j => d j + c) (t+c) = active a d t := by ext j; simp [active]
  simp only [rate,eq]
/-- A change in one service requirement first changes that job's departure. -/
private theorem truncate (a d e large small : ι → ℝ) (x : ι)
    (hd : Valid large a d) (he : Valid small a e)
    (shrink : small x < large x) (same : ∀ j ≠ x, small j = large j) :
    e x < d x ∧ (∀ j, d j = e j ∨ e x ≤ min (d j) (e j)) ∧
    received a d (a x) (e x) = small x := by
  have neq : d ≠ e := by
    rintro rfl
    linarith [(hd x).2, (he x).2]
  let S := Finset.univ.filter (fun i => d i ≠ e i)
  obtain ⟨j,hj,hmin⟩ := S.exists_min_image (fun i => min (d i) (e i)) (by
    obtain ⟨i,hi⟩ := Function.ne_iff.mp neq
    exact ⟨i,Finset.mem_filter.mpr ⟨Finset.mem_univ _,hi⟩⟩)
  have agree (i : ι) : d i = e i ∨ min (d j) (e j) ≤ min (d i) (e i) := by
    by_cases h : d i = e i
    · exact Or.inl h
    · exact Or.inr (hmin i (Finset.mem_filter.mpr ⟨Finset.mem_univ _,h⟩))
  have eq := recv_congr_before a d e (le_min (hd j).1.le (he j).1.le) agree
  have le (i : ι) : small i ≤ large i := by
    by_cases hi : i = x
    · simpa [hi] using shrink.le
    · exact (same i hi).le
  rcases lt_or_gt_of_ne (Finset.mem_filter.mp hj).2 with lt | gt
  · rw [min_eq_left lt.le,(hd j).2] at eq
    have extra := recv_pos a e (x := j) (hd j).1.le lt le_rfl
    linarith [recv_add a e (a j) (d j) (e j),(he j).2,le j]
  · rw [min_eq_right gt.le,(he j).2] at eq
    have ident : j = x := by
      by_contra h
      have extra := recv_pos a d (x := j) (he j).1.le gt le_rfl
      linarith [recv_add a d (a j) (e j) (d j),(hd j).2,same j h]
    subst j
    exact ⟨gt,by simpa only [min_eq_right gt.le] using agree,eq⟩

/-- Up to the arrival of x, the schedule on the other labels agrees with their
standalone schedule. The inclusive bound also controls the population just
before that arrival. -/
private theorem delete_before (a d size : ι → ℝ) (x : ι) (e : {i : ι // i ≠ x} → ℝ)
    (hd : Valid size a d) (he : Valid (fun i => size i.1) (fun i => a i.1) e) :
    ∀ i : {i : ι // i ≠ x}, d i.1 = e i ∨ a x < min (d i.1) (e i) := by
  let S := Finset.univ.filter (fun i : {i : ι // i ≠ x} => d i.1 ≠ e i)
  by_cases hx : S.Nonempty
  · obtain ⟨j,hj,hmin⟩ := S.exists_min_image (fun i => min (d i.1) (e i)) hx
    let t := min (d j.1) (e j)
    have agree (i : {i : ι // i ≠ x}) : d i.1 = e i ∨ t ≤ min (d i.1) (e i) := by
      by_cases h : d i.1 = e i
      · exact Or.inl h
      · exact Or.inr (hmin i (Finset.mem_filter.mpr ⟨Finset.mem_univ _,h⟩))
    suffices bound : a x < t by
      intro i
      exact (agree i).imp_right bound.trans_le
    by_contra hn
    have lt : t ≤ a x := le_of_not_gt hn
    have rates (u : ℝ) (hu : u < t) : rate a d u = rate (fun i : {i : ι // i ≠ x} => a i.1) e u := by
      have sets : (active (fun i : {i : ι // i ≠ x} => a i.1) e u).map (Function.Embedding.subtype _) = active a d u := by
        ext i
        constructor
        · intro hi
          obtain ⟨⟨j,hj⟩,hm,rfl⟩ := Finset.mem_map.mp hi
          obtain ⟨_,ha,he⟩ := Finset.mem_filter.mp hm
          apply Finset.mem_filter.mpr; refine ⟨Finset.mem_univ _,ha,?_⟩
          rcases agree ⟨j,hj⟩ with eq | ht
          · exact he.trans_le eq.ge
          · exact hu.trans_le (ht.trans (min_le_left ..))
        · intro hi
          obtain ⟨_,ha,hd⟩ := Finset.mem_filter.mp hi
          have hn : i ≠ x := by rintro rfl; linarith
          refine Finset.mem_map.mpr ⟨⟨i,hn⟩,Finset.mem_filter.mpr ⟨Finset.mem_univ _,ha,?_⟩,rfl⟩
          rcases agree ⟨i,hn⟩ with eq | ht
          · exact hd.trans_le eq.le
          · exact hu.trans_le (ht.trans (min_le_right ..))
      simp only [rate,← sets,Finset.card_map]
    have eq : received a d (a j.1) t = received (fun i => a i.1) e (a j.1) t :=
      intervalIntegral.integral_congr_Ioo_of_le (le_min (hd j.1).1.le (he j).1.le) (fun u hu => rates u hu.2)
    dsimp only [t] at eq
    rcases lt_or_gt_of_ne (Finset.mem_filter.mp hj).2 with lt | gt
    · rw [min_eq_left lt.le,(hd j.1).2] at eq
      have extra := recv_pos (fun i => a i.1) e (x := j) (hd j.1).1.le lt le_rfl
      linarith [recv_add (fun i => a i.1) e (a j.1) (d j.1) (e j),(he j).2]
    · rw [min_eq_right gt.le,(he j).2] at eq
      have extra := recv_pos a d (x := j.1) (he j).1.le gt le_rfl
      linarith [recv_add a d (a j.1) (e j) (d j.1),(hd j.1).2]
  · intro i
    left
    by_contra hn
    exact hx ⟨i,Finset.mem_filter.mpr ⟨Finset.mem_univ _,hn⟩⟩
open AddCommGroup FairSojourn
namespace Circle
variable {m : ℕ} [NeZero m]
private theorem mp0 (m : ℕ) [NeZero m] : 0 < (m:ℝ) := by exact_mod_cast NeZero.pos m
private noncomputable def wrap (m : ℕ) (t : ℝ) := (m:ℝ)*Int.fract (t/m)
private theorem wrap_mem (t : ℝ) : wrap m t ∈ Ico (0:ℝ) m := by
  constructor
  · exact mul_nonneg (mp0 m).le (Int.fract_nonneg _)
  · simpa [wrap] using mul_lt_mul_of_pos_left (Int.fract_lt_one (t/m)) (mp0 m)
private theorem wrap_mod (t : ℝ) : wrap m t ≡ t [PMOD (m:ℝ)] := by
  apply modEq_iff_zsmul'.mpr
  refine ⟨⌊t/(m:ℝ)⌋,?_⟩
  rw [wrap,Int.fract,zsmul_eq_mul]
  rw [mul_sub, mul_comm (m:ℝ) (t/m),div_mul_cancel₀ _ (mp0 m).ne']; ring
private theorem rep_unique {p q : ℝ} (hp : p ∈ Ico (0:ℝ) m) (hq : q ∈ Ico (0:ℝ) m)
    (eq : p ≡ q [PMOD (m:ℝ)]) : p = q := by
  have eq' := eq.toIcoMod_eq_toIcoMod (mp0 m) (c := 0)
  rw [(toIcoMod_eq_self _).mpr (by simpa using hp),(toIcoMod_eq_self _).mpr (by simpa using hq)] at eq'
  exact eq'
private noncomputable def cell (m : ℕ) [NeZero m] (t : ℝ) : Fin m :=
  ⟨min ⌊t⌋₊ (m-1),lt_of_le_of_lt (min_le_right ..) (by have := NeZero.pos m; omega)⟩
private theorem coord_val {t : ℝ} (ht : t ∈ Ico (0:ℝ) m) :
    ((cell m t).val:ℝ) + Int.fract t = t := by
  have h : ⌊t⌋₊ < m := (Nat.floor_lt ht.1).2 ht.2
  have he : (⌊t⌋₊:ℤ) = ⌊t⌋ := Int.natCast_floor_eq_floor ht.1
  change ((min ⌊t⌋₊ (m-1):ℕ):ℝ) + _ = _
  rw [min_eq_left (by omega),← Int.floor_add_fract t]
  simp only [Int.floor_add_fract]
  exact (congrArg (fun z : ℤ => (z:ℝ)+Int.fract t) he).trans (Int.floor_add_fract t)
private theorem cdist_mod (b c : Fin m) : (cdist b c:ℝ) ≡ (c.val:ℝ)-b.val [PMOD (m:ℝ)] := by
  let n := c.val + m - b.val
  have h₁ : n + b.val = c.val + m := by dsimp [n]; have := b.isLt; omega
  have h₂ : n % m + m*(n/m) = n := Nat.mod_add_div .. 
  have eq1 : (n:ℝ) + b.val = c.val + (m:ℝ) := by exact_mod_cast h₁
  have eq2 : ((n%m:ℕ):ℝ) + m*((n/m:ℕ):ℝ) = n := by exact_mod_cast h₂
  apply modEq_iff_zsmul'.mpr
  refine ⟨((n/m:ℕ):ℤ)-1,?_⟩
  change (c.val:ℝ)-b.val-((n%m:ℕ):ℝ) = _
  rw [zsmul_eq_mul,Int.cast_sub,Int.cast_natCast,Int.cast_one]; nlinarith
private noncomputable def arr (b : Fin m) (t : ℝ) := (cdist b (cell m t):ℝ) + Int.fract t
private theorem arr_mod (b : Fin m) {t : ℝ} (ht : t ∈ Ico (0:ℝ) m) :
    arr b t ≡ t-b.val [PMOD (m:ℝ)] := by
  have he := (cdist_mod b (cell m t)).add (modEq_refl (p := (m:ℝ)) (Int.fract t))
  change (cdist b (cell m t):ℝ) + Int.fract t ≡ _ [PMOD (m:ℝ)]
  rw [show t - (b.val:ℝ) = ((cell m t).val:ℝ) - b.val + Int.fract t by linarith [coord_val ht] ]
  exact he
private theorem arr_floor (b : Fin m) (t : ℝ) : (cdist b (cell m t):ℝ) ≤ arr b t ∧
    arr b t < cdist b (cell m t)+1 := ⟨le_add_of_nonneg_right (Int.fract_nonneg _),add_lt_add_right (Int.fract_lt_one _) _⟩
private theorem arr_box (b : Fin m) (t : ℝ) : arr b t ∈ Ico (0:ℝ) m := by
  have ht := arr_floor b t
  have le : ((cdist b (cell m t):ℝ)+1) ≤ m := by exact_mod_cast FSCHDeadline.distance_lt b (cell m t)
  exact ⟨(Nat.cast_nonneg _).trans ht.1,ht.2.trans_le le⟩
private theorem card_mod : (m:ℝ) ≡ 0 [PMOD (m:ℝ)] := modEq_iff_zsmul'.mpr ⟨-1,by simp⟩
private theorem wrap_m (m : ℕ) : Measurable (wrap m) := by unfold wrap; fun_prop
private theorem cell_m (m : ℕ) [NeZero m] : Measurable (cell m) := by
  let q (u : ℕ) : Fin m := ⟨min u (m-1),lt_of_le_of_lt (min_le_right ..) (by have := NeZero.pos m; omega)⟩
  exact (measurable_of_countable q).comp (show Measurable (fun t : ℝ => ⌊t⌋₊) by fun_prop)
private theorem arr_m (b : Fin m) : Measurable (arr b) := by
  exact ((measurable_of_finite fun c => (cdist b c : ℝ)).comp (cell_m m)).add measurable_fract
end Circle
open AddCommGroup FairSojourn ProcessorSharingLine
namespace Circle
variable {m : ℕ} [NeZero m]
private noncomputable def base (m : ℕ) [NeZero m] (len : ι → ℕ) (p : ι → ℝ) :=
  lapStart m len (fun i => cell m (p i))
private noncomputable def A (m : ℕ) [NeZero m] (len : ι → ℕ) (p : ι → ℝ) :=
  fun i => arr (base m len p) (p i)
private noncomputable def D (m : ℕ) [NeZero m] (len : ι → ℕ) (size p : ι → ℝ) :=
  lineDepartures size (A m len p)
private noncomputable def R (m : ℕ) [NeZero m] (len : ι → ℕ) (size p : ι → ℝ) :=
  fun i => wrap m (-((base m len p).val : ℝ) - D m len size p i)
private def Cube (m : ℕ) : Set (ι → ℝ) := Set.pi univ (fun _ => Ico 0 m)
private theorem cube_iff (p : ι → ℝ) : p ∈ Cube m ↔ ∀ i, p i ∈ Ico (0:ℝ) m := by simp [Cube,Set.mem_pi]
private theorem cube_set : MeasurableSet (Cube m : Set (ι → ℝ)) := MeasurableSet.pi Set.countable_univ (fun _ _ => measurableSet_Ico)
private theorem shift_mod (g : Fin m) : ((shift g 1).val:ℝ) ≡ (g.val:ℝ)+1 [PMOD (m:ℝ)] := by
  have eq := Nat.mod_add_div (g.val+1) m
  apply modEq_iff_zsmul'.mpr
  refine ⟨((g.val+1)/m:ℕ),?_⟩
  change (g.val:ℝ)+1-(((g.val+1)%m:ℕ):ℝ) = _
  rw [zsmul_eq_mul,Int.cast_natCast]
  have t : (((g.val+1)%m:ℕ):ℝ) + (m:ℝ)*(((g.val+1)/m:ℕ):ℝ) = (g.val:ℝ)+1 := by exact_mod_cast eq
  linarith [mul_comm (m:ℝ) (((g.val+1)/m:ℕ):ℝ)]

private theorem fit (m : ℕ) [NeZero m] (len : ι → ℕ) (size : ι → ℝ)
    (pos : ∀ i, 1 ≤ len i) (room : (∑ i, len i) < m) (small : ∀ i, size i ≤ len i)
    (p : ι → ℝ) (b : Fin m) (a d : ι → ℝ) (hv : Valid size a d)
    (pbox : ∀ i, p i ∈ Ico (0:ℝ) m)
    (abox : ∀ i, a i ∈ Ico (0:ℝ) m) (dbox : ∀ i, d i ≤ m)
    (loc : ∀ i, a i ≡ p i - (b.val:ℝ) [PMOD (m:ℝ)]) :
    ∃ e, Valid size (A m len p) e ∧ ∀ i, e i - A m len p i = d i-a i := by
  let c := fun i => cell m (p i)
  let C := base m len p
  obtain ⟨g,gap,cut⟩ := canonical_gap len pos room c
  let T : ℝ := cdist b g + 1
  have ht : 0 ≤ T ∧ T ≤ m := ⟨by dsimp [T]; positivity,by dsimp [T]; exact_mod_cast FSCHDeadline.distance_lt b g⟩
  have aa (i : ι) : a i = arr b (p i) := rep_unique (abox i) (arr_box ..) ((loc i).trans (arr_mod b (pbox i)).symm)
  have clear (i : ι) (hi : a i < T) : d i ≤ T := by
    apply le_of_lt
    exact drains_gap b g c a d size len hv small (fun i => aa i ▸ arr_floor b (p i)) gap i hi
  let s (i : ι) := if a i < T then (m:ℝ)-T else -T
  have rot := rotate_valid a d size hv m T (fun i => ⟨(abox i).1,dbox i⟩) clear
  have tt : T ≡ (C.val:ℝ) - b.val [PMOD (m:ℝ)] := by
    have cg : (C.val:ℝ) ≡ (g.val:ℝ)+1 [PMOD (m:ℝ)] := by rw [show C = shift g 1 from cut]; exact shift_mod g
    have v := (cdist_mod b g).add (modEq_refl (p := (m:ℝ)) (1:ℝ))
    have w := cg.symm.sub (modEq_refl (p := (m:ℝ)) (b.val:ℝ))
    rw [show (g.val:ℝ) - b.val + 1 = (g.val:ℝ)+1-b.val by ring] at v
    exact v.trans w
  have delta (i : ι) : s i ≡ -T [PMOD (m:ℝ)] := by
    dsimp [s]; split_ifs
    · simpa using (card_mod (m := m)).sub (modEq_refl (p := (m:ℝ)) T)
    · rfl
  have ea : (fun i => a i+s i) = A m len p := by
    funext i
    have hb := abox i
    have h1 : a i + s i ∈ Ico (0:ℝ) m := by
      dsimp [s]; split_ifs <;> constructor <;> linarith [hb.1,hb.2,ht.1,ht.2]
    apply rep_unique h1 (arr_box _ _)
    apply ModEq.trans _ (arr_mod C (pbox i)).symm
    have v := (loc i).add ((delta i).trans tt.neg)
    convert v using 1 <;> ring
  refine ⟨fun i => d i+s i,ea ▸ rot,fun i => ?_⟩
  rw [← ea]; dsimp; ring

private theorem Dbox (len : ι → ℕ) (size p : ι → ℝ) (pos : ∀ i, 1 ≤ len i) (room : (∑ i, len i) < m)
    (small : ∀ i, size i ≤ len i) (hv : Valid size (A m len p) (D m len size p)) :
    ∀ i, D m len size p i < m := cut_completes len pos room _ _ _ _ hv small (fun i => arr_floor ..)

private theorem base_m (m : ℕ) [NeZero m] (len : ι → ℕ) : Measurable (base m len) :=
  (measurable_of_finite (lapStart m len)).comp (measurable_pi_lambda _ (fun i => (cell_m m).comp (measurable_pi_apply i)))
private theorem A_m (m : ℕ) [NeZero m] (len : ι → ℕ) : Measurable (A m len) := by
  apply measurable_pi_lambda; intro i
  let g (z : Fin m × Fin m) : ℝ := cdist z.1 z.2
  have hm := (measurable_of_finite g).comp ((base_m m len).prodMk ((cell_m m).comp (measurable_pi_apply i)))
  exact hm.add (measurable_fract.comp (measurable_pi_apply i))
end Circle
open AddCommGroup FairSojourn ProcessorSharingLine
namespace Circle
variable {m : ℕ} [NeZero m]

private theorem rev_mod (len : ι → ℕ) (size p : ι → ℝ) (box : ∀ i, p i ∈ Ico (0:ℝ) m) (i : ι) :
    R m len size p i ≡ -(p i + (D m len size p i - A m len p i)) [PMOD (m:ℝ)] := by
  let C := base m len p
  have u := (arr_mod C (box i)).symm
  change p i-(C.val:ℝ) ≡ A m len p i [PMOD (m:ℝ)] at u
  have z := (wrap_mod (m := m) (-(C.val:ℝ)-D m len size p i))
  apply z.trans
  have e := (modEq_refl (p := (m:ℝ)) (-p i-D m len size p i)).add u
  convert e using 1 <;> ring

private theorem reverse_durations (m : ℕ) [NeZero m] (len : ι → ℕ) (size : ι → ℝ)
    (pos : ∀ i, 1 ≤ len i) (room : (∑ i, len i) < m) (small : ∀ i, size i ≤ len i)
    (physical : ∀ a, Valid size a (lineDepartures size a)) (p : ι → ℝ) :
    let r := R m len size p
    ∀ i, D m len size r i - A m len r i = D m len size p i - A m len p i := by
  intro r
  let a := A m len p
  let d := D m len size p
  let C := base m len p
  let b : Fin m := ⟨cdist C 0,FSCHDeadline.distance_lt ..⟩
  have hc : (b.val:ℝ) ≡ -(C.val:ℝ) [PMOD (m:ℝ)] := by simpa [b] using cdist_mod C 0
  have hv : Valid size a d := physical a
  have endtime := Dbox len size p pos room small hv
  let ar := fun i => -d i+(m:ℝ)
  let dr := fun i => -a i+(m:ℝ)
  have rot : Valid size ar dr := translate_valid (-d) (-a) size (reverse_valid a d size hv) (m:ℝ)
  have loc (i : ι) : ar i ≡ r i - (b.val:ℝ) [PMOD (m:ℝ)] := by
    have e := (wrap_mod (m := m) (-(C.val:ℝ)-d i)).sub hc
    have v := (modEq_refl (p := (m:ℝ)) (-d i)).add (card_mod (m := m))
    rw [add_zero] at v
    rw [show -(C.val:ℝ)-d i- -(C.val:ℝ) = -d i by ring] at e
    exact v.trans e.symm
  have abox (i : ι) : ar i ∈ Ico (0:ℝ) m := by
    have lo := (arr_box C (p i)).1
    have hi := (hv i).1
    have de := endtime i
    change 0 ≤ -d i + m ∧ -d i + m < m
    change 0 ≤ a i at lo; change d i < m at de; constructor <;> linarith
  have drbox (i : ι) : dr i ≤ m := by have lo : 0 ≤ a i := (arr_box C (p i)).1; dsimp [dr]; linarith
  obtain ⟨e,he,dur⟩ := fit m len size pos room small r b ar dr rot (fun _ => wrap_mem _) abox drbox loc
  have same : D m len size r = e := unique size (A m len r) _ _ (physical _) he
  intro i
  rw [same,dur]
  dsimp [ar,dr,a,d]; ring

private theorem square (m : ℕ) [NeZero m] (len : ι → ℕ) (size : ι → ℝ)
    (pos : ∀ i, 1 ≤ len i) (room : (∑ i, len i) < m) (small : ∀ i, size i ≤ len i)
    (physical : ∀ a, Valid size a (lineDepartures size a)) (p : ι → ℝ) (box : p ∈ Cube m) :
    R m len size (R m len size p) = p := by
  let r := R m len size p
  have dur := reverse_durations m len size pos room small physical p
  funext i
  apply rep_unique (wrap_mem _) ((cube_iff p).mp box i)
  have e := rev_mod len size r (fun _ => wrap_mem _) i
  have d : D m len size r i - A m len r i = D m len size p i - A m len p i := dur i
  rw [d] at e
  have g := ((rev_mod len size p ((cube_iff p).mp box) i).add
    (modEq_refl (p := (m:ℝ)) (D m len size p i-A m len p i))).neg
  rw [show -(-(p i + (D m len size p i - A m len p i)) + (D m len size p i - A m len p i)) = p i by ring] at g
  exact e.trans g
end Circle
open AddCommGroup FairSojourn ProcessorSharingLine
namespace Circle
variable {m : ℕ} [NeZero m]
private theorem D_m (m : ℕ) [NeZero m] (len : ι → ℕ) (size : ι → ℝ) (hs : ∀ i, 0 < size i) :
    Measurable (D m len size) := by
  have q : Measurable (fun p : ι → ℝ => -(-(lineDepartures size p))) := (ps_line_reversal size hs).measurable.neg
  have hD : Measurable (lineDepartures size) := by simpa only [neg_neg] using q
  exact hD.comp (A_m m len)
private theorem R_m (m : ℕ) [NeZero m] (len : ι → ℕ) (size : ι → ℝ) (hs : ∀ i, 0 < size i) :
    Measurable (R m len size) := by
  apply measurable_pi_lambda; intro i
  have C := (measurable_of_finite (fun b : Fin m => (b.val:ℝ))).comp (base_m m len)
  exact (wrap_m m).comp (C.neg.sub ((measurable_pi_apply i).comp (D_m m len size hs)))

private theorem integer_shift {X Y : ℝ} (j : ℤ) (q : X ≡ Y+(j:ℝ) [PMOD (m:ℝ)]) :
    (⌊X-Y⌋:ℝ) = X-Y := by
  obtain ⟨k,e⟩ := modEq_iff_zsmul'.mp q
  have ee : X-Y = ((j-k*(m:ℤ):ℤ):ℝ) := by push_cast; rw [zsmul_eq_mul] at e; linarith
  rw [ee,Int.floor_intCast]
private theorem circular_preserves (m : ℕ) [NeZero m] (len : ι → ℕ) (size : ι → ℝ)
    (pos : ∀ i, 1 ≤ len i) (room : (∑ i, len i) < m) (small : ∀ i, size i ≤ len i)
    (hs : ∀ i, 0 < size i) (physical : ∀ a, Valid size a (lineDepartures size a)) :
    MeasurePreserving (R m len size) (volume.restrict (Cube m)) (volume.restrict (Cube m)) := by
  let aa := A m len
  let dd := D m len size
  let rr := R m len size
  let J := (ι → ℤ) × (ι → ℤ)
  let part (v : ι → ℝ) : J := (fun i => ⌊aa v i-v i⌋,fun i => ⌊rr v i-(-dd v i)⌋)
  let ch (j : J) (v : ι → ℝ) := lineReverse size (v + (fun i => (j.1 i:ℝ))) + (fun i => (j.2 i:ℝ))
  have hm := R_m m len size hs
  have chmp (j : J) : MeasurePreserving (ch j) volume volume :=
    (measurePreserving_add_right volume (fun i => (j.2 i:ℝ))).comp
      ((ps_line_reversal size hs).comp (measurePreserving_add_right volume (fun i => (j.1 i:ℝ))))
  have pm : Measurable part :=
    (measurable_pi_lambda _ (fun i => (((measurable_pi_apply i).comp (A_m m len)).sub (measurable_pi_apply i)).floor)).prodMk
      (measurable_pi_lambda _ (fun i => (((measurable_pi_apply i).comp hm).sub ((measurable_pi_apply i).comp (D_m m len size hs)).neg).floor))
  apply PSVolume.glue_involution volume (Cube m) cube_set rr hm part pm ch chmp
  · intro v hv
    have C := base m len v
    let j : ℤ := -((base m len v).val:ℤ)
    have j_eq : (j:ℝ) = -((base m len v).val:ℝ) := by simp [j]
    have q1 (i : ι) : (⌊aa v i-v i⌋:ℝ) = aa v i-v i := by
      apply integer_shift (m := m) j
      rw [j_eq,← sub_eq_add_neg]
      exact arr_mod _ ((cube_iff v).mp hv i)
    have q2 (i : ι) : (⌊rr v i-(-dd v i)⌋:ℝ) = rr v i-(-dd v i) := by
      apply integer_shift (m := m) j
      rw [j_eq,show -dd v i + -((base m len v).val:ℝ) = -((base m len v).val:ℝ)-dd v i by ring]
      exact wrap_mod _
    have sub : (v+(fun i => ((part v).1 i:ℝ))) = aa v := by funext i; change v i + (⌊aa v i-v i⌋:ℝ) = aa v i; rw [q1]; ring
    dsimp only [ch]; rw [sub]
    funext i
    change -dd v i + (⌊rr v i-(-dd v i)⌋:ℝ) = rr v i
    rw [q2]; ring
  · exact Filter.Eventually.of_forall fun v hv => ⟨(cube_iff _).mpr (fun i => wrap_mem _),square m len size pos room small physical v hv⟩
end Circle
open AddCommGroup FairSojourn ProcessorSharingLine
namespace Circle
variable {m : ℕ} [NeZero m]
private noncomputable def raw (m : ℕ) (u : unitInterval) : ℝ := (m:ℝ)*u.val
private noncomputable def law (m : ℕ) := Measure.map (raw m) (volume : Measure unitInterval)
private theorem raw_m (m : ℕ) : Measurable (raw m) := measurable_const.mul measurable_subtype_coe
private instance (m : ℕ) : IsProbabilityMeasure (law m) := Measure.isProbabilityMeasure_map (raw_m m).aemeasurable
private theorem raw_law (m : ℕ) : MeasurePreserving (raw m) volume (law m) := ⟨raw_m m,rfl⟩
private theorem prod_raw (m : ℕ) : MeasurePreserving (fun h : ι → unitInterval => fun i => raw m (h i))
    (Measure.pi fun _ => volume) (Measure.pi fun _ => law m) :=
  measurePreserving_pi _ _ (fun _ => raw_law m)
private theorem law_eq (m : ℕ) [NeZero m] : law m = (ENNReal.ofReal (m:ℝ))⁻¹ •
    (volume.restrict (Ico 0 (m:ℝ))) := by
  let c := ENNReal.ofReal (m:ℝ)
  have hn : c ≠ 0 := ENNReal.ofReal_ne_zero_iff.mpr (mp0 m)
  ext B hB
  change Measure.map (raw m) volume B = _
  rw [Measure.map_apply (raw_m m) hB,Measure.smul_apply,Measure.restrict_apply hB,smul_eq_mul]
  have eq := unit_affine (B.indicator (fun _ => (1:ℝ≥0∞))) 0 (m:ℝ) (mp0 m)
  simp only [zero_add] at eq
  have ii := lintegral_indicator_one (μ := volume.restrict (Icc 0 (m:ℝ))) hB
  rw [Measure.restrict_apply hB] at ii
  have pp := lintegral_indicator_one (μ := (volume : Measure unitInterval)) ((raw_m m) hB)
  have lhs : (∫⁻ u : unitInterval, B.indicator (fun _ => (1:ℝ≥0∞)) (u.val*m)) = volume (raw m ⁻¹' B) := by
    rw [← pp]; apply lintegral_congr; intro u; simp [Set.indicator,raw,mul_comm]
  have boxes : volume (B ∩ Icc (0:ℝ) m) = volume (B ∩ Ico (0:ℝ) m) := by
    apply measure_congr; filter_upwards [volume.ae_ne (m:ℝ)] with t ht
    apply propext; change (_ ∧ _ ≤ t ∧ t ≤ _) ↔ (_ ∧ _ ≤ t ∧ t < _); simp [lt_iff_le_and_ne,ht]
  change c * _ = _ at eq
  rw [lhs] at eq
  change (∫⁻ v in Icc 0 (m:ℝ), B.indicator (fun _ => 1) v) = _ at ii
  rw [ii,boxes] at eq
  rw [← eq,← mul_assoc,ENNReal.inv_mul_cancel hn ENNReal.ofReal_ne_top,one_mul]

private theorem prod_law_eq (m : ℕ) [NeZero m] : (Measure.pi (fun _ : ι => law m)) =
    ((ENNReal.ofReal (m:ℝ))⁻¹ ^ Fintype.card ι) • volume.restrict (Cube m) := by
  apply Measure.pi_eq
  intro s hs
  change _ = ∏ i, law m (s i)
  rw [Measure.smul_apply,smul_eq_mul,Measure.restrict_apply (MeasurableSet.univ_pi hs)]
  change _ * volume (Set.pi univ s ∩ Set.pi univ (fun _ => Ico 0 (m:ℝ))) = _
  rw [← Set.pi_inter_distrib,volume_pi_pi]
  simp only [law_eq m,Measure.smul_apply,smul_eq_mul,Measure.restrict_apply (hs _),
    Finset.prod_mul_distrib,Finset.prod_const,Finset.card_univ]
private theorem Rlaw (m : ℕ) [NeZero m] (len : ι → ℕ) (size : ι → ℝ)
    (pos : ∀ i, 1 ≤ len i) (room : (∑ i, len i) < m) (small : ∀ i, size i ≤ len i)
    (hs : ∀ i, 0 < size i) (physical : ∀ a, Valid size a (lineDepartures size a)) :
    MeasurePreserving (R m len size) (Measure.pi fun _ => law m) (Measure.pi fun _ => law m) := by
  have h := circular_preserves m len size pos room small hs physical
  refine ⟨h.measurable,?_⟩
  rw [prod_law_eq,Measure.map_smul,h.map_eq]

private theorem rot_law (b : Fin m) : MeasurePreserving (arr b) (law m) (law m) := by
  let C := Ico (0:ℝ) m
  let μ := (volume : Measure ℝ).restrict C
  let refl (c t : ℝ) := wrap m (c-t)
  have mp (c : ℝ) : MeasurePreserving (refl c) μ μ := by
    have hm : Measurable (refl c) := (wrap_m m).comp (measurable_const.sub measurable_id)
    let part (v : ℝ) := ⌊refl c v-(c-v)⌋
    let ch (j : ℤ) (v : ℝ) := (c-v)+(j:ℝ)
    have mp (j : ℤ) : MeasurePreserving (ch j) volume volume :=
      (measurePreserving_add_right volume (j:ℝ)).comp (volume.measurePreserving_sub_left c)
    apply PSVolume.glue_involution volume C measurableSet_Ico (refl c) hm part
      ((hm.sub (measurable_const.sub measurable_id)).floor) ch mp
    · intro v _
      have he : (⌊refl c v - (c-v)⌋:ℝ) = refl c v - (c-v) :=
        integer_shift (m := m) 0 (by simpa [refl] using wrap_mod (m := m) (c-v))
      change c-v + (⌊refl c v-(c-v)⌋:ℝ) = refl c v; rw [he]; ring
    · apply Filter.Eventually.of_forall; intro v hv
      refine ⟨wrap_mem _,rep_unique (wrap_mem _) hv ((wrap_mod _).trans ?_)⟩
      have h := (modEq_refl (p := (m:ℝ)) c).sub (wrap_mod (m := m) (c-v))
      simpa [refl] using h
  have comp := (mp (-(b.val:ℝ))).comp (mp 0)
  have agree : (refl (-(b.val:ℝ))) ∘ (refl 0) =ᵐ[μ] arr b := by
    filter_upwards [ae_restrict_mem (μ := (volume : Measure ℝ)) (s := C) measurableSet_Ico] with t ht
    apply rep_unique (wrap_mem _) (arr_box b t)
    apply (wrap_mod _).trans
    have q := (modEq_refl (p := (m:ℝ)) (-(b.val:ℝ))).sub (wrap_mod (m := m) (0-t))
    rw [show -(b.val:ℝ) - (0-t) = t-b.val by ring] at q
    exact q.trans (arr_mod b ht).symm
  refine ⟨arr_m b,?_⟩
  rw [law_eq,Measure.map_smul]
  exact congrArg _ ((Measure.map_congr agree).symm.trans comp.map_eq)
end Circle
open AddCommGroup FairSojourn ProcessorSharingLine
namespace Circle
variable {m : ℕ} [NeZero m]
private theorem elapsed_eq {a t : ℝ} (ha : a ∈ Ico (0:ℝ) m) (ht : t ∈ Ico (0:ℝ) m) :
    wrap m (t-a) = if a ≤ t then t-a else t-a+m := by
  apply rep_unique (wrap_mem _)
  · split_ifs <;> constructor <;> linarith [ha.1,ha.2,ht.1,ht.2]
  apply (wrap_mod _).trans
  split_ifs
  · rfl
  · simpa using ((modEq_refl (p := (m:ℝ)) (t-a)).add (card_mod (m := m))).symm

private theorem arc_test {a d t : ℝ} (ha : a ∈ Ico (0:ℝ) m) (hd : d ≤ m) (ht : t ∈ Ico (0:ℝ) m) :
    (a ≤ t ∧ t < d) ↔ wrap m (t-a) < d-a := by
  rw [elapsed_eq ha ht]; split_ifs <;> constructor <;> grind [Set.mem_Ico]

private theorem resident_iff {a d t a' d' t' : ℝ}
    (ha : a ∈ Ico (0:ℝ) m) (hd : d ≤ m) (ht : t ∈ Ico (0:ℝ) m)
    (ha' : a' ∈ Ico (0:ℝ) m) (hd' : d' ≤ m) (ht' : t' ∈ Ico (0:ℝ) m)
    (phase : t-a ≡ t'-a' [PMOD (m:ℝ)]) (dur : d-a = d'-a') :
    (a ≤ t ∧ t < d) ↔ a' ≤ t' ∧ t' < d' := by
  rw [arc_test ha hd ht,arc_test ha' hd' ht',dur]
  have ew := rep_unique (wrap_mem (m := m) (t-a)) (wrap_mem (m := m) (t'-a'))
    ((wrap_mod _).trans (phase.trans (wrap_mod _).symm))
  rw [ew]

private theorem gap_delete (len : ι → ℕ) (x : ι) (c : ι → Fin m) (g : Fin m)
    (h : ¬loadOccupied len c g) : ¬loadOccupied (fun j : {i : ι // i ≠ x} => len j.1) (fun j => c j.1) g := by
  rintro ⟨k,hk,overfull⟩
  apply h ⟨k,hk,lt_of_lt_of_le overfull ?_⟩
  simp only [Finset.sum_filter]
  rw [← Finset.subtype_univ (fun i : ι => i ≠ x),Finset.sum_subtype_eq_sum_filter
    (fun i => if cdist (c i) g ≤ k then len i else 0)]
  exact Finset.sum_le_sum_of_subset (Finset.filter_subset ..)

private theorem deleted_room (len : ι → ℕ) (x : ι) (room : (∑ i, len i) < m) :
    (∑ j : {i : ι // i ≠ x}, len j.1) < m := by
  apply lt_of_le_of_lt _ room
  rw [← Finset.subtype_univ (fun i : ι => i ≠ x),Finset.sum_subtype_eq_sum_filter len]
  exact Finset.sum_le_sum_of_subset (Finset.filter_subset ..)

private theorem sub_gap_box (m : ℕ) [NeZero m] (len : ι → ℕ) (pos : ∀ i, 1 ≤ len i) (room : (∑ i, len i) < m)
    (p : ι → ℝ) (x : ι) (e : {i : ι // i ≠ x} → ℝ)
    (hv : Valid (fun j => (len j.1:ℝ)) (fun j => A m len p j.1) e) : ∀ j, e j ≤ m := by
  let b := base m len p
  let c := fun i => cell m (p i)
  obtain ⟨g,gap,cut⟩ := canonical_gap len pos room c
  have last : cdist b g = m-1 := by
    have v : shift b (m-1) = g := by
      rw [show b = shift g 1 from cut,FSCHDeadline.shift_shift,show 1+(m-1)=m by have := g.isLt; omega]
      apply Fin.ext; simp [shift,Nat.mod_eq_of_lt g.isLt]
    rw [← v,FSCHDeadline.distance_shift b (m-1) (by have := g.isLt; omega)]
  have bound : (cdist b g:ℝ)+1 = m := by
    rw [last,Nat.cast_sub (by have := g.isLt; omega : 1 ≤ m)]; push_cast; ring
  have drained := drains_gap b g (fun j : {i : ι // i ≠ x} => c j.1) (fun j => A m len p j.1) e _
    (fun j => len j.1) hv (fun _ => le_rfl) (fun j => arr_floor b (p j.1)) (gap_delete len x c g gap)
  intro j
  exact (drained j (by rw [bound]; exact (arr_box b (p j.1)).2)).le.trans_eq bound

private noncomputable def obs (m : ℕ) [NeZero m] (len : ι → ℕ) (x : ι) (k : ℕ) (p : ι → ℝ) : ℝ≥0∞ :=
  let q := fun i : {j : ι // j ≠ x} => p i.1
  let L := fun i : {j : ι // j ≠ x} => len i.1
  if k < (active (A m L q) (D m L (fun j => (L j:ℝ)) q) (arr (base m L q) (p x))).card then 1 else 0

private theorem removed_resident (m : ℕ) [NeZero m] (len : ι → ℕ) (pos : ∀ i, 1 ≤ len i)
    (room : (∑ i, len i) < m) (x : ι) (p : ι → ℝ) (box : ∀ i, p i ∈ Ico (0:ℝ) m)
    (size : ι → ℝ) (small : ∀ j : {i : ι // i ≠ x}, size j.1 = len j.1)
    (d : ι → ℝ) (hv : Valid size (A m len p) d) (dsub : {i : ι // i ≠ x} → ℝ)
    (hs : Valid (fun j => (len j.1:ℝ)) (A m (fun j => len j.1) (fun j => p j.1)) dsub)
    (e : {i : ι // i ≠ x} → ℝ) (he : Valid (fun j => (len j.1:ℝ)) (fun j => A m len p j.1) e) :
    let q := fun j : {i : ι // i ≠ x} => p j.1
    let L := fun j : {i : ι // i ≠ x} => len j.1
    ∀ j : {i : ι // i ≠ x}, (A m len p j.1 ≤ A m len p x ∧ A m len p x < d j.1) ↔
      A m L q j ≤ arr (base m L q) (p x) ∧ arr (base m L q) (p x) < dsub j := by
  intro q L
  let af := A m len p
  let t := af x
  let a := fun j : {i : ι // i ≠ x} => af j.1
  let b := base m len p
  have se : (fun j : {i : ι // i ≠ x} => size j.1) = (fun j => (L j:ℝ)) := funext small
  have caus := delete_before af d size x e hv (se ▸ he)
  have clear := sub_gap_box m len pos room p x e he
  obtain ⟨e',he',dur⟩ := fit m L (fun j => (L j:ℝ)) (fun j => pos j.1) (deleted_room len x room)
    (fun _ => le_rfl) q b a e he (fun j => box j.1) (fun j => arr_box ..) clear (fun j => arr_mod b (box j.1))
  have same := unique _ _ e' dsub he' hs
  subst e'
  intro j
  have h : (t < d j.1) ↔ t < e j := by
    rcases caus j with eq | lt
    · rw [eq]
    · exact iff_of_true (lt.trans_le (min_le_left ..)) (lt.trans_le (min_le_right ..))
  change (a j ≤ t ∧ t < d j.1) ↔ _
  rw [h]
  apply resident_iff (arr_box b _) (clear j) (arr_box b _) (arr_box _ _) _ (arr_box _ _) _ (dur j).symm
  · have de := cut_completes L (fun j => pos j.1) (deleted_room len x room) (fun j => cell m (q j))
      (A m L q) dsub (fun j => (L j:ℝ)) hs (fun j => le_rfl) (fun j => arr_floor ..)
    exact (de j).le
  · have h1 := (arr_mod b (box x)).sub (arr_mod b (box j.1))
    have h2 := (arr_mod (base m L q) (box x)).sub (arr_mod (base m L q) (box j.1))
    exact h1.trans (by convert h2.symm using 1 <;> ring)
end Circle
namespace Circle
open FairSojourn ProcessorSharingLine AddCommGroup
private noncomputable def shrink (len : ι → ℕ) (x : ι) (u : unitInterval) (i : ι) : ℝ :=
  if i = x then (u:ℝ)*len x else len i
private theorem shrink_pos (len : ι → ℕ) (pos : ∀ i, 1 ≤ len i) (x : ι) {u : unitInterval} (hu : 0 < u.val) :
    ∀ i, 0 < shrink len x u i := by
  intro i; unfold shrink; split_ifs <;> positivity [pos x, pos i]
private theorem shrink_small (len : ι → ℕ) (x : ι) (u : unitInterval) : ∀ i, shrink len x u i ≤ len i := by
  intro i; unfold shrink; split_ifs with h
  · subst i; exact mul_le_of_le_one_left (Nat.cast_nonneg _) u.2.2
  · rfl
private noncomputable def level (len : ι → ℕ) (tags : List (ι × ℝ)) (x : ι) (u : unitInterval) :=
  (tags.lookup x).getD 0 - len x + u.val*len x
private def RegularSample (len : ι → ℕ) (tags : List (ι × ℝ)) (x : ι) (u : unitInterval) : Prop :=
  0 < u.val ∧ u.val < 1 ∧ ∀ p ∈ tags, level len tags x u ≠ p.2 ∧ level len tags x u ≠ p.2-len p.1

private theorem tagged_point (m : ℕ) [NeZero m] (len : ι → ℕ) (pos : ∀ i, 1 ≤ len i) (room : (∑ i, len i) < m)
    (h : ι → unitInterval) (x : ι) (u : unitInterval) (k : ℕ)
    (box : ∀ i, raw m (h i) ∈ Ico (0:ℝ) m) (good : RegularSample len (finishTags m len h) x u) :
    (if k+1 < activeCount len (finishTags m len h) (level len (finishTags m len h) x u)
      then (1:ℝ≥0∞) else 0) = obs m len x k (R m len (shrink len x u) (fun i => raw m (h i))) := by
  let p := fun i => raw m (h i)
  let a := A m len p
  let d := D m len (fun i => (len i:ℝ)) p
  let V := wallClock a d
  let tags := finishTags m len h
  have hC := fsch_clock_correct m len pos h
  change Valid (fun i => (len i:ℝ)) a d ∧ _ ∧ ∀ z ∈ tags, z.2 = V (d z.1) at hC
  obtain ⟨hv,perm,tagok⟩ := hC
  let size := shrink len x u
  have hs := shrink_pos len pos x good.1
  have small := shrink_small len x u
  let e := D m len size p
  have he : Valid size a e := ProcessorSharingLine.line_valid _ _ hs
  have crop : size x < len x := by simpa [size,shrink] using mul_lt_of_lt_one_left (show (0:ℝ) < len x by exact_mod_cast pos x) good.2.1
  obtain ⟨short,unchanged,recv⟩ := truncate a d e (fun i => (len i:ℝ)) size x hv he crop
    (fun j hj => by simp [size,shrink,hj])
  let t := e x
  have interior : t ∈ Ioo (a x) (d x) := ⟨(he x).1,short⟩
  have vt : level len tags x u = V t := by
    have h1 := label_finish tags perm (fun i => V (d i)) tagok x
    have h2 := (clock_sub a d (a x) (d x)).trans (hv x).2
    have h3 := (clock_sub a d (a x) t).trans recv
    change V (d x) - V (a x) = _ at h2
    change V t - V (a x) = _ at h3
    simp [size,shrink] at h3
    unfold level; rw [h1]; linarith
  have no (j : ι) : t ≠ a j ∧ t ≠ d j := by
    obtain ⟨z,hz,eq⟩ := List.mem_map.mp (perm.mem_iff.mpr (show j ∈ (Finset.univ : Finset ι).toList by simp))
    subst j
    have ends := tagok z hz
    have begins := (clock_sub a d (a z.1) (d z.1)).trans (hv z.1).2
    change V (d z.1)-V (a z.1) = _ at begins
    obtain ⟨ng,ng'⟩ := good.2.2 z hz
    change level len tags x u ≠ _ at ng ng'
    rw [vt] at ng ng'
    constructor
    · intro eq; rw [eq] at ng'; exact ng' (by linarith)
    · intro eq; rw [eq] at ng; exact ng ends.symm
  let r := R m len size p
  let ar := A m len r
  let dr := D m len size r
  let q := fun j : {i : ι // i ≠ x} => r j.1
  let L := fun j : {i : ι // i ≠ x} => len j.1
  let aq := A m L q
  let dq := D m L (fun j => (L j:ℝ)) q
  let tq := arr (base m L q) (r x)
  have rbox (i : ι) : r i ∈ Ico (0:ℝ) m := wrap_mem _
  have drvalid : Valid size ar dr := ProcessorSharingLine.line_valid _ _ hs
  have hsub (j : {i : ι // i ≠ x}) : 0 < (L j:ℝ) := by exact_mod_cast pos j.1
  let de := lineDepartures (fun j => (L j:ℝ)) (fun j : {i : ι // i ≠ x} => ar j.1)
  have red := removed_resident m len pos room x r rbox size (fun j => by simp [size,shrink,j.2]) dr drvalid
    dq (@ProcessorSharingLine.line_valid _ _ (fun i j => Classical.propDecidable (i=j)) _ _ hsub) de (ProcessorSharingLine.line_valid _ _ hsub)
  have dur := reverse_durations m len size pos room small (fun aa => ProcessorSharingLine.line_valid _ aa hs) p
  have dend := Dbox len size p pos room small he
  have rend := Dbox len size r pos room small drvalid
  have mirror (i : ι) : (m:ℝ)-e i ∈ Ico (0:ℝ) m := by
    have start : 0 ≤ a i := (arr_box _ _).1
    have hi := (he i).1; have endi := dend i; change e i < m at endi
    constructor <;> linarith
  have resident (j : {i : ι // i ≠ x}) :
      j.1 ∈ active a d t ↔ j ∈ active aq dq tq := by
    have ended : t < d j.1 ↔ t ≤ e j.1 := by
      rcases unchanged j.1 with eq | min_bound
      · rw [← eq]; exact lt_iff_le_and_ne.trans (and_iff_left (no j.1).2)
      · exact iff_of_true (lt_of_le_of_ne (min_bound.trans (min_le_left ..)) (no j.1).2) (min_bound.trans (min_le_right ..))
    have same_phase : ((m:ℝ)-e x) - (m-e j.1) ≡ ar x - ar j.1 [PMOD (m:ℝ)] := by
      have rdiff := (wrap_mod (m := m) (-((base m len p).val:ℝ)-e x)).sub
        (wrap_mod (m := m) (-((base m len p).val:ℝ)-e j.1))
      have adiff := (arr_mod (base m len r) (rbox x)).sub (arr_mod (base m len r) (rbox j.1))
      change r x-r j.1 ≡ _ [PMOD (m:ℝ)] at rdiff
      change ar x-ar j.1 ≡ _ [PMOD (m:ℝ)] at adiff
      rw [show r x-(↑(base m len r).val:ℝ) - (r j.1-(↑(base m len r).val:ℝ)) = r x-r j.1 by ring] at adiff
      have eq : (m:ℝ)-e x-(m-e j.1) = (-((base m len p).val:ℝ)-e x)-(-((base m len p).val:ℝ)-e j.1) := by ring
      rw [eq]; exact rdiff.symm.trans adiff.symm
    have bounded : (m:ℝ)-a j.1 ≤ m := by linarith [show 0 ≤ a j.1 from (arr_box _ _).1]
    have len_eq : (m:ℝ)-a j.1-(m-e j.1) = dr j.1-ar j.1 := by rw [dur]; change _ = e j.1-a j.1; ring
    have flipped := resident_iff (mirror j.1) bounded (mirror x) (arr_box _ _) (rend j.1).le (arr_box _ _) same_phase len_eq
    simp only [active,Finset.mem_filter,Finset.mem_univ,true_and]
    apply Iff.trans _ (flipped.trans (red j))
    rw [ended]; have ne := (no j.1).1; change (a j.1 ≤ t ∧ t ≤ e j.1) ↔ m-e j.1 ≤ m-t ∧ m-t < m-a j.1
    constructor <;> rintro ⟨_,_⟩ <;> constructor <;> grind
  have hx : x ∈ active a d t := Finset.mem_filter.mpr ⟨Finset.mem_univ _,interior.1.le,interior.2⟩
  have mapped : (active aq dq tq).map (Function.Embedding.subtype _) = (active a d t).erase x := by
    ext i; constructor
    · rintro hi
      obtain ⟨j,hj,rfl⟩ := Finset.mem_map.mp hi
      exact Finset.mem_erase.mpr ⟨j.2,(resident j).mpr hj⟩
    · rintro hi; obtain ⟨ne,h⟩ := Finset.mem_erase.mp hi
      exact Finset.mem_map.mpr ⟨⟨i,ne⟩,(resident ⟨i,ne⟩).mp h,rfl⟩
  have num := congrArg Finset.card mapped
  rw [Finset.card_map,Finset.card_erase_of_mem hx] at num
  have pop := tag_population len tags a d hv perm tagok t x interior
  change (if k+1 < activeCount len tags (level len tags x u) then (1:ℝ≥0∞) else 0) =
    (if k < (active aq dq tq).card then 1 else 0)
  rw [vt,pop]
  have eqp : k+1 < (active a d t).card ↔ k < (active aq dq tq).card := by omega
  by_cases smallK : k+1 < (active a d t).card
  · rw [if_pos smallK,if_pos (eqp.mp smallK)]
  · rw [if_neg smallK,if_neg (fun h => smallK (eqp.mpr h))]
end Circle
namespace Circle
open FairSojourn ProcessorSharingLine

private theorem count_m {Ω : Type*} [MeasurableSpace Ω] (P : Ω → ι → Prop) [DecidableRel P]
    (hp : ∀ i, MeasurableSet {w | P w i}) : Measurable fun w => (Finset.univ.filter (P w)).card := by
  let b (w : Ω) (i : ι) := decide (P w i)
  have bm : Measurable b := measurable_pi_lambda _ fun i => by
    apply measurable_to_countable'
    intro z
    cases z with
    | false =>
      convert (hp i).compl using 1
      ext w; simp [b]
    | true =>
      convert hp i using 1
      ext w; simp [b]
  convert (measurable_of_finite (fun v : ι → Bool => (Finset.univ.filter fun i => v i).card)).comp bm using 1
  funext w; simp [b,Function.comp_def]
private noncomputable def wall (m : ℕ) [NeZero m] (L : ι → ℕ) (k : ℕ) (q : (ι → ℝ) × ℝ) : ℝ≥0∞ :=
  if k < (active (A m L q.1) (D m L (fun i => (L i:ℝ)) q.1) q.2).card then 1 else 0
private theorem wall_m (m : ℕ) [NeZero m] (L : ι → ℕ) (pos : ∀ i, 1 ≤ L i) (k : ℕ) : Measurable (wall m L k) := by
  let size := fun i => (L i:ℝ)
  have hm := D_m m L size (fun i => by change 0 < (L i:ℝ); exact_mod_cast pos i)
  have c := count_m (fun (w : (ι → ℝ) × ℝ) i => A m L w.1 i ≤ w.2 ∧ w.2 < D m L size w.1 i)
    (fun i => (measurableSet_le (((measurable_pi_apply i).comp (A_m m L)).comp measurable_fst) measurable_snd).inter
      (measurableSet_lt measurable_snd (((measurable_pi_apply i).comp hm).comp measurable_fst)))
  exact measurable_const.ite (measurableSet_lt measurable_const c) measurable_const
private theorem joint_arr_m {m : ℕ} [NeZero m] : Measurable (fun p : Fin m × ℝ => arr p.1 p.2) :=
  measurable_from_prod_countable_right (fun b => arr_m b)
private theorem feed_meas {Ω γ : Type*} [MeasurableSpace Ω] [MeasurableSpace γ]
    (f : Ω × ℝ → ℝ≥0∞) (g : γ × ℝ → ℝ) (b : Ω → γ)
    (hf : Measurable f) (hg : Measurable g) (hb : Measurable b) :
    Measurable (fun q : Ω × ℝ => f (q.1,g (b q.1,q.2))) := by
  have h₁ : Measurable (fun q : Ω × ℝ => (b q.1,q.2)) := (hb.comp measurable_fst).prodMk measurable_snd
  have h₂ : Measurable (fun q : Ω × ℝ => g (b q.1,q.2)) := hg.comp h₁
  exact hf.comp (measurable_fst.prodMk h₂)
private noncomputable def wallAt (m : ℕ) [NeZero m] (L : ι → ℕ) (k : ℕ) (q : (ι → ℝ) × ℝ) : ℝ≥0∞ :=
  wall m L k (q.1,arr (base m L q.1) q.2)
private theorem wallAt_m (m : ℕ) [NeZero m] (L : ι → ℕ) (pos : ∀ i, 1 ≤ L i) (k : ℕ) :
    Measurable (wallAt m L k) :=
  feed_meas (wall m L k) (fun z : Fin m × ℝ => arr z.1 z.2) (base m L)
    (wall_m m L pos k) joint_arr_m (base_m m L)
private theorem obs_m (m : ℕ) [NeZero m] (len : ι → ℕ) (pos : ∀ i, 1 ≤ len i) (x : ι) (k : ℕ) :
    Measurable (obs m len x k) := by
  let J := {i : ι // i ≠ x}
  let L : J → ℕ := fun i => len i.1
  change Measurable (fun p : ι → ℝ => wallAt m L k ((fun i : J => p i.1),p x))
  exact (wallAt_m m L (fun i => pos i.1) k).comp
    ((measurable_pi_lambda _ (fun i : J => measurable_pi_apply (X := fun _ : ι => ℝ) i.1)).prodMk (measurable_pi_apply x))

private theorem independent_mark (m : ℕ) (x : ι) :
    MeasurePreserving (fun p : ι → ℝ => ((fun j : {i : ι // i ≠ x} => p j.1),p x))
    (Measure.pi fun _ => law m) ((Measure.pi fun _ => law m).prod (law m)) := by
  let J := {i : ι // i ≠ x}
  let K := {i : ι // ¬i ≠ x}
  letI : Unique K := ⟨⟨⟨x,by simp⟩⟩,fun i => Subtype.ext (not_ne_iff.mp i.2)⟩
  have h1 := measurePreserving_piEquivPiSubtypeProd (fun _ : ι => law m) (fun i => i ≠ x)
  have h2 := (MeasurePreserving.id (Measure.pi fun _ : J => law m)).prod (measurePreserving_piUnique (fun _ : K => law m))
  exact h2.comp h1

private theorem integrate_mark (m : ℕ) [NeZero m] (len : ι → ℕ) (pos : ∀ i, 1 ≤ len i) (x : ι) (k : ℕ) :
    let J := {i : ι // i ≠ x}
    let L : J → ℕ := fun i => len i.1
    (∫⁻ p, obs m len x k p ∂(Measure.pi fun _ => law m)) =
    ∫⁻ h : J → unitInterval, (∫⁻ u : unitInterval, wall m L k ((fun j => raw m (h j)),raw m u)) ∂(Measure.pi fun _ => volume) := by
  intro J L
  let μ := Measure.pi (fun _ : J => law m)
  let ν := law m
  have wp := wall_m m L (fun j => pos j.1) k
  have cp := wallAt_m m L (fun j => pos j.1) k
  have w_int : Measurable fun q : J → ℝ => ∫⁻ t, wall m L k (q,t) ∂ν := wp.lintegral_prod_right'
  calc
    _ = ∫⁻ z, wallAt m L k z ∂(μ.prod ν) := (independent_mark m x).lintegral_comp cp
    _ = ∫⁻ q, ∫⁻ t, wallAt m L k (q,t) ∂ν ∂μ := lintegral_prod _ cp.aemeasurable
    _ = ∫⁻ q, ∫⁻ t, wall m L k (q,t) ∂ν ∂μ := lintegral_congr (fun q =>
      (rot_law (base m L q)).lintegral_comp (wp.comp (measurable_const.prodMk measurable_id)))
    _ = ∫⁻ h : J → unitInterval, (∫⁻ t, wall m L k ((fun j => raw m (h j)),t) ∂ν) ∂(Measure.pi fun _ => volume) :=
      ((prod_raw m).lintegral_comp w_int).symm
    _ = _ := lintegral_congr (fun h => ((raw_law m).lintegral_comp (wp.comp (measurable_const.prodMk measurable_id))).symm)
end Circle
namespace Circle
open FairSojourn
private noncomputable def key (m : ℕ) [NeZero m] (len : ι → ℕ) (h : ι → unitInterval) (i : ι) :=
  ((finishTags m len h).lookup i).getD 0
private theorem key_m (m : ℕ) [NeZero m] (len : ι → ℕ) (i : ι) : Measurable (fun h => key m len h i) := by
  apply tags_observe m len (fun ts => (ts.lookup i).getD 0)
  intro l
  induction l with
  | nil => exact measurable_const
  | cons p ps ih =>
    by_cases he : i = p.1
    · simpa [evalTags,List.lookup_cons,he] using p.2.2
    · have hb := beq_eq_false_iff_ne.mpr he
      simpa [evalTags,List.lookup_cons,hb] using ih
private theorem level_m (m : ℕ) [NeZero m] (len : ι → ℕ) (x : ι) :
    Measurable (fun z : (ι → unitInterval) × unitInterval => level len (finishTags m len z.1) x z.2) :=
  (((key_m m len x).comp measurable_fst).sub_const _).add ((measurable_subtype_coe.comp measurable_snd).mul_const _)
private theorem tags_count (len : ι → ℕ) (tags : List (ι × ℝ)) (v : ℝ)
    (perm : (tags.map Prod.fst).Perm (Finset.univ : Finset ι).toList) :
    activeCount len tags v = (Finset.univ.filter (fun i => (tags.lookup i).getD 0 - len i ≤ v ∧ v < (tags.lookup i).getD 0)).card := by
  let P (i : ι) := (tags.lookup i).getD 0 - len i ≤ v ∧ v < (tags.lookup i).getD 0
  have nd := perm.nodup_iff.mpr (Finset.nodup_toList _)
  have all : (tags.map Prod.fst).toFinset = Finset.univ := by
    ext j; simp only [List.mem_toFinset,perm.mem_iff,Finset.mem_toList]
  have cnt := nd.card_eq_countP (P := P)
  rw [all] at cnt
  change (tags.filter _).length = (Finset.univ.filter P).card
  rw [← List.countP_eq_length_filter,cnt,List.countP_map]
  apply List.countP_congr
  intro p hp; simp [P,Function.comp_def,lookup_mem tags nd p hp]
private noncomputable def probe (m : ℕ) [NeZero m] (len : ι → ℕ) (x : ι) (k : ℕ)
    (w : (ι → unitInterval) × unitInterval) : ℝ≥0∞ :=
  if k+1 < activeCount len (finishTags m len w.1) (level len (finishTags m len w.1) x w.2) then 1 else 0
private theorem probe_m (m : ℕ) [NeZero m] (len : ι → ℕ) (pos : ∀ i, 1 ≤ len i) (x : ι) (k : ℕ) :
    Measurable (probe m len x k) := by
  let v (w : (ι → unitInterval) × unitInterval) := level len (finishTags m len w.1) x w.2
  have vm := level_m m len x
  let P (w : (ι → unitInterval) × unitInterval) (i : ι) := key m len w.1 i - len i ≤ v w ∧ v w < key m len w.1 i
  have pm := count_m P (fun i => (measurableSet_le (((key_m m len i).comp measurable_fst).sub_const _) vm).inter
    (measurableSet_lt vm ((key_m m len i).comp measurable_fst)))
  have eq (w : (ι → unitInterval) × unitInterval) : activeCount len (finishTags m len w.1) (v w) =
      (Finset.univ.filter (P w)).card := tags_count len (finishTags m len w.1) (v w) (fsch_clock_correct m len pos w.1).2.1
  change Measurable fun w => if k+1 < activeCount len (finishTags m len w.1) (v w) then (1:ℝ≥0∞) else 0
  simp_rw [eq]
  exact measurable_const.ite (measurableSet_lt measurable_const pm) measurable_const

private def regular (m : ℕ) [NeZero m] (len : ι → ℕ) (x : ι) (h : ι → unitInterval) (u : unitInterval) :=
  let v := level len (finishTags m len h) x u
  0 < u.val ∧ u.val < 1 ∧ ∀ j, v ≠ key m len h j ∧ v ≠ key m len h j - len j
private theorem regular_set (m : ℕ) [NeZero m] (len : ι → ℕ) (x : ι) :
    MeasurableSet {z : (ι → unitInterval) × unitInterval | regular m len x z.1 z.2} := by
  have v := level_m m len x
  have u : Measurable (fun z : (ι → unitInterval) × unitInterval => z.2.val) := measurable_subtype_coe.comp measurable_snd
  let E (i : ι) := {z : (ι → unitInterval) × unitInterval |
    level len (finishTags m len z.1) x z.2 ≠ key m len z.1 i ∧
    level len (finishTags m len z.1) x z.2 ≠ key m len z.1 i - len i}
  have mE (i : ι) : MeasurableSet (E i) := ((measurableSet_eq_fun v ((key_m m len i).comp measurable_fst)).compl).inter
    (measurableSet_eq_fun v (((key_m m len i).comp measurable_fst).sub_const _)).compl
  have eq : {z : (ι → unitInterval) × unitInterval | regular m len x z.1 z.2} =
      {z | 0 < z.2.val} ∩ ({z | z.2.val < 1} ∩ ⋂ i, E i) := by
    ext z; simp [regular,E]
  rw [eq]
  exact (measurableSet_lt measurable_const u).inter ((measurableSet_lt u measurable_const).inter (MeasurableSet.iInter mE))
private theorem interior_ae : ∀ᵐ u : unitInterval, 0 < u.val ∧ u.val < 1 := by
  filter_upwards [volume.ae_ne (0 : unitInterval),volume.ae_ne (1 : unitInterval)] with u h0 h1
  exact ⟨lt_of_le_of_ne u.2.1 (fun h => h0 (Subtype.ext h.symm)),lt_of_le_of_ne u.2.2 (fun h => h1 (Subtype.ext h))⟩
private theorem regular_ae (m : ℕ) [NeZero m] (len : ι → ℕ) (pos : ∀ i, 1 ≤ len i) (x : ι) :
    ∀ᵐ u : unitInterval, ∀ᵐ h ∂(Measure.pi (fun _ : ι => (volume : Measure unitInterval))), regular m len x h u := by
  apply (Measure.ae_ae_comm (regular_set m len x)).mp
  apply Filter.Eventually.of_forall
  intro h
  let tags := finishTags m len h
  have avoid (z : ℝ) : ∀ᵐ u : unitInterval, level len tags x u ≠ z := by
    apply measure_eq_zero_iff_ae_notMem.mp
    apply Set.Subsingleton.measure_zero
    intro u hu v hv
    apply Subtype.ext
    change level len tags x u = z at hu
    change level len tags x v = z at hv
    have hs : (0:ℝ) < len x := by exact_mod_cast pos x
    have eq : u.val * len x = v.val * len x := by unfold level at hu hv; linarith
    exact (mul_eq_mul_right_iff.mp eq).resolve_right hs.ne'
  filter_upwards [interior_ae,ae_all_iff.mpr (fun i => (avoid (key m len h i)).and (avoid (key m len h i - len i)))] with u hu hg
  exact ⟨hu.1,hu.2,hg⟩

private theorem regular_sample (m : ℕ) [NeZero m] (len : ι → ℕ) (pos : ∀ i, 1 ≤ len i) (x : ι) (h : ι → unitInterval)
    (u : unitInterval) (hr : regular m len x h u) : RegularSample len (finishTags m len h) x u := by
  refine ⟨hr.1,hr.2.1,?_⟩
  intro p hp
  have q := hr.2.2 p.1
  have eq : key m len h p.1 = p.2 := by
    unfold key
    rw [lookup_mem _ ((fsch_clock_correct m len pos h).2.1.nodup_iff.mpr (Finset.nodup_toList _)) p hp]; rfl
  simpa only [eq] using q
end Circle
namespace Circle
open FairSojourn ProcessorSharingLine
private theorem average (m : ℕ) [NeZero m] (len : ι → ℕ) (pos : ∀ i, 1 ≤ len i) (room : (∑ i, len i) < m) (x : ι) (k : ℕ) :
    meanServiceTail m len x (k+1) = ∫⁻ p, obs m len x k p ∂(Measure.pi fun _ => law m) := by
  let μ := Measure.pi (fun _ : ι => (volume : Measure unitInterval))
  let ν := Measure.pi (fun _ : ι => law m)
  let f (h : ι → unitInterval) (u : unitInterval) := probe m len x k (h,u)
  have boxes : ∀ᵐ h ∂μ, ∀ i, raw m (h i) ∈ Ico (0:ℝ) m := by
    apply ae_all_iff.mpr; intro i
    filter_upwards [Measure.ae_eval_ne (fun _ : ι => (volume : Measure unitInterval)) i 1] with h hh
    have hi : (h i).val < 1 := lt_of_le_of_ne (h i).2.2 (fun eq => hh (Subtype.ext eq))
    exact ⟨mul_nonneg (mp0 m).le (h i).2.1,by simpa [raw] using mul_lt_mul_of_pos_left hi (mp0 m)⟩
  have yearly (u : unitInterval) (hu : 0 < u.val) (hr : ∀ᵐ h ∂μ, regular m len x h u) :
      (∫⁻ h, f h u ∂μ) = ∫⁻ p, obs m len x k p ∂ν := by
    let size := shrink len x u
    have hs := shrink_pos len pos x hu
    have hmp := (Rlaw m len size pos room (shrink_small len x u) hs (fun a => ProcessorSharingLine.line_valid _ a hs)).comp
      (prod_raw (ι := ι) m)
    refine (lintegral_congr_ae ?_).trans (hmp.lintegral_comp (obs_m m len pos x k))
    filter_upwards [boxes,hr] with h hb hg
    exact tagged_point m len pos room h x u k hb (regular_sample m len pos x h u hg)
  change (∫⁻ h, ∫⁻ u, f h u ∂volume ∂μ) = _
  rw [lintegral_lintegral_swap (show AEMeasurable (Function.uncurry f) (μ.prod volume) from (probe_m m len pos x k).aemeasurable)]
  calc
    _ = ∫⁻ _ : unitInterval, (∫⁻ p, obs m len x k p ∂ν) := by
      apply lintegral_congr_ae
      filter_upwards [interior_ae,regular_ae m len pos x] with u hu hr
      exact yearly u hu.1 hr
    _ = _ := by simp [ν]
end Circle
end CatalanHashing.Dynamic.PSService

open CatalanHashing.Dynamic PSService

theorem solution (m : ℕ) [NeZero m] {ι : Type*} [Fintype ι]
    (len : ι → ℕ) (pos : ∀ i, 1 ≤ len i) (room : (∑ i, len i) < m) (x : ι) (k : ℕ) :
    let J := {i : ι // i ≠ x}
    let L : J → ℕ := fun i => len i.1
    FairSojourn.meanServiceTail m len x (k+1) =
    ∫⁻ h : J → unitInterval, (let cut := FairSojourn.lapStart m L (fun i => canonical m (h i))
      let a := fun i => FairSojourn.arrival cut (h i)
      let d := ProcessorSharingLine.lineDepartures (fun i => (L i : ℝ)) a
      ∫⁻ u : unitInterval, if k < (PSService.active a d ((u : ℝ) * m)).card then (1 : ℝ≥0∞) else 0) ∂(Measure.pi fun _ => volume) := by
  intro J L
  refine (Circle.average m len pos room x k).trans ?_
  refine (Circle.integrate_mark m len pos x k).trans ?_
  apply lintegral_congr
  intro h
  apply lintegral_congr
  intro u
  let a := fun i : J => arrival (lapStart m L (fun j => canonical m (h j))) (h i)
  have eqA : Circle.A m L (fun j => Circle.raw m (h j)) = a := rfl
  let rawSize : J → ℝ := fun i => L i
  have same (d₁ d₂ : DecidableEq J) :
      @ProcessorSharingLine.lineDepartures J _ d₁ rawSize a = @ProcessorSharingLine.lineDepartures J _ d₂ rawSize a := by
    rw [Subsingleton.elim d₁ d₂]
  apply congrArg (fun n : ℕ => if k < n then (1 : ℝ≥0∞) else 0)
  change (active a (@ProcessorSharingLine.lineDepartures J _ (fun i j => Classical.propDecidable (i=j)) rawSize a)
    ((m:ℝ)*u.val)).card =
    (active a (@ProcessorSharingLine.lineDepartures J _ _ rawSize a) (u.val*m)).card
  rw [mul_comm (u:ℝ) (m:ℝ),same (fun i j => Classical.propDecidable (i=j)) (inferInstance : DecidableEq J)]
