-- Prove2me | solution 1 for CatalanHashing.Dynamic.fsch_rounded_deadline
-- status  : ACCEPTED   (prove)
-- author  : @ajhconway
-- created : 2026-12-03T17:23:22.308496+00:00
-- url     : https://prove2.me/submissions/7dda4e85-f7db-48ab-ad9e-01a28934c264

import Definitions.hex_74.hex_70.Def_CatalanHashing_Dynamic_VirtualIntervals
import Theorems.hex_6e.hex_70.Thm_CatalanHashing_Dynamic_lemma_3_3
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
theorem priority_prefix (len : ι → ℕ) (c : ι → Fin m) (key : ι → ℝ)
    (order : List ι) (hs : order.Pairwise (fun a b => key b ≤ key a)) :
    (∀ d x j, bottomUp len c order d = some (x,j) → x ∈ order) ∧
    ∀ e x j, bottomUp len c order e = some (x,j) → ∀ d, cdist (c x) d ≤ cdist (c x) e →
      ∃ y k, bottomUp len c order d = some (y,k) ∧ key x ≤ key y := by
  induction order using List.reverseRecOn with
  | nil => simp [bottomUp]
  | append_singleton order a ih =>
    obtain ⟨hpair,_,cross⟩ := List.pairwise_append.mp hs
    obtain ⟨hm,hp⟩ := ih hpair
    let old := bottomUp len c order
    let cells := (freeScan old (c a)).take (len a)
    let new := placeItem len c old a
    have cell (d : Fin m) : new d = if d ∈ cells then some (a,cells.idxOf d) else old d := rfl
    have fixed (d : Fin m) {y i} (hd : old d = some (y,i)) : new d = some (y,i) := by
      rw [cell, if_neg (fun h => by
        have hh := (mem_freeScan old (c a) d).mp (List.mem_of_mem_take h)
        simp [hd] at hh),hd]
    have same : bottomUp len c (order ++ [a]) = new := by simp [new,old,bottomUp]
    rw [same]
    constructor
    · intro d x j he
      rw [cell] at he
      split_ifs at he with h
      · obtain ⟨eq,_⟩ := Prod.mk.inj (Option.some.inj he)
        simp [←eq]
      · exact List.mem_append_left _ (hm d x j he)
    · intro e x j he d hde
      rw [cell] at he
      split_ifs at he with hin
      · obtain ⟨rfl,_⟩ := Prod.mk.inj (Option.some.inj he)
        cases hd : old d with
        | none =>
          have hmem : d ∈ cells := mem_take_of_distance_le hin hd hde
          exact ⟨a,cells.idxOf d,by simp [cell,hmem], le_rfl⟩
        | some w =>
          obtain ⟨y,k⟩ := w
          exact ⟨y,k,fixed d hd,cross y (hm d y k hd) a (by simp)⟩
      · obtain ⟨y,k,hy,hl⟩ := hp e x j he d hde
        exact ⟨y,k,fixed d hy,hl⟩

theorem pos_cost {len : ι → ℕ} {c : ι → Fin m} {occ : Occupancy m ι}
    (hp : IsCatalanPlacement len c occ) (hlen : ∀ x, 1 ≤ len x) (x : ι) (e : Fin m)
    (he : occ e = some (x,len x-1)) :
    queryCost len c occ (some x) (c x) = cdist (c x) e + 1 := by
  let k := cdist (c x) e
  have hk : k < m := distance_lt .. 
  have found : (List.range m).find? (fun i => decide (queryStopsAt len c occ (some x) (c x) (shift (c x) i))) = some k := by
    rw [List.find?_range_eq_some]
    simp only [decide_eq_true_eq,List.mem_range]
    refine ⟨?_,hk,?_⟩
    · rw [show shift (c x) k = e from shift_distance ..]
      exact Or.inr (Or.inl ⟨x,rfl,he⟩)
    · intro i hi
      suffices h : ¬queryStopsAt len c occ (some x) (c x) (shift (c x) i) by simp [h]
      intro hstop
      have hd := distance_shift (c x) i (hi.trans hk)
      rcases hstop with hem | ⟨y,eq,hy⟩ | ⟨y,_,hc,hy,z,j,hz,hs⟩
      · exact word_path hlen hp he _ (hd.le.trans hi.le) hem
      · obtain rfl := Option.some.inj eq
        have hlen' : len x-1 < len x := by have := hlen x; omega
        have hh := (hp.1.2.1 _ _ hlen').unique hy he
        rw [hh] at hd
        omega
      · obtain ⟨rfl,_⟩ := Prod.mk.inj (Option.some.inj (hy.symm.trans hz))
        have hl := hs x hc.symm e _ he
        rw [hc,hd] at hl
        omega
  simp only [queryCost, if_neg (show ¬¬homeBit c (c x) from fun hn => hn ⟨x,rfl⟩),found,k]
private theorem busy_suffix {m : ℕ} {ι : Type*} [Fintype ι]
    (len : ι → ℕ) (hlen : ∀ y, 1 ≤ len y) (c : ι → Fin m)
    (occ : Occupancy m ι) (hp : IsCatalanPlacement len c occ)
    (key : ι → ℝ) (pref : ∀ e x j, occ e = some (x,j) → ∀ d, cdist (c x) d ≤ cdist (c x) e →
      ∃ y k, occ d = some (y,k) ∧ key y ≤ key x)
    (z : Fin m) (hz : occ z = none) (x : ι) (e : Fin m) (he : occ e = some (x,len x-1)) :
    ∃ b < cdist z (c x), cdist z e - b ≤
      mass len (fun y => b < cdist z (c y) ∧ key y ≤ key x) := by
  let r := cdist z
  let good (d : Fin m) := ∃ y k, occ d = some (y,k) ∧ key y ≤ key x
  have gz : ¬ good z := by simp [good,hz]
  obtain ⟨homepos,homele⟩ := cut_word hlen hp hz he
  let B := Finset.univ.filter (fun d => r d ≤ r e ∧ ¬good d)
  obtain ⟨bad,hbad,hmax⟩ := B.exists_max_image r ⟨z,by simp [B,r,distance_self,gz]⟩
  obtain ⟨hbe,hng⟩ := (Finset.mem_filter.mp hbad).2
  have inSeg {a d b : Fin m} (hab : r a ≤ r b) (had : r a ≤ r d) (hdb : r d ≤ r b) :
      cdist a d ≤ cdist a b := by
    rw [distance_from_cut z a d,if_pos had,distance_from_cut z a b,if_pos hab]
    dsimp only [r] at *
    omega
  have bh : r bad < r (c x) := by
    by_contra! hn
    exact hng (pref e x _ he bad (inSeg homele hn hbe))
  refine ⟨r bad,bh,?_⟩
  have count : cdist bad e = r e - r bad := by rw [distance_from_cut z bad e,if_pos hbe]
  have hsmall := distance_lt bad e
  let s := (arc bad (cdist bad e + 1)).erase bad
  have hcard : s.card = r e - r bad := by
    have hm := (arc_mem bad bad (n := cdist bad e+1) (by omega)).mpr (by rw [distance_self]; omega)
    dsimp only [s]
    rw [Finset.card_erase_of_mem hm,arc_card bad (show cdist bad e + 1 ≤ m by omega)]
    omega
  rw [← hcard]
  apply cells_le_mass hp.1
  intro d hd
  rcases Finset.mem_erase.mp hd with ⟨hne,hd⟩
  have hloc := (arc_mem bad d (by omega)).mp hd
  have hbd : r bad < r d ∧ r d ≤ r e := by
    have dm := distance_lt z e
    have zbad := distance_lt z bad
    rw [distance_from_cut z bad d, count] at hloc
    have hne' : r bad ≠ r d := fun hh => hne (by simpa only [r,shift_distance] using congrArg (shift z) hh.symm)
    change cdist z bad ≠ cdist z d at hne'
    dsimp only [r] at * 
    split at hloc <;> omega
  have hgood : good d := by
    by_contra hn
    exact (not_le_of_gt hbd.1) (hmax d (Finset.mem_filter.mpr ⟨Finset.mem_univ _,hbd.2,hn⟩))
  obtain ⟨y,j,hy,hkey⟩ := hgood
  refine ⟨y,j,hy,?_,hkey⟩
  by_contra! hn
  have home := (cut_word hlen hp hz hy).2
  obtain ⟨w,k,hw,hk⟩ := pref d y j hy bad (inSeg home hn hbd.1.le)
  exact hng ⟨w,k,hw,hk.trans hkey⟩

end FSCHDeadline
open CatalanHashing.Dynamic FairSojourn
open scoped Classical ENNReal
namespace FSCHDeadline

private def clipped (fs : List ℝ) (u : ℝ) : ℝ := (fs.map (min u)).sum

private theorem clip_unit (fs : List ℝ) {v w : ℝ} (h : v ≤ w) :
    clipped fs w - clipped fs v ≤ fs.length * (w-v) := by
  induction fs with
  | nil => simp [clipped]
  | cons f fs ih =>
    simp only [clipped, List.map_cons, List.sum_cons, List.length_cons, Nat.cast_add,
      Nat.cast_one] at ih ⊢
    have hmin : min w f - min v f ≤ w-v := by grind
    nlinarith

private theorem advance_budget (fs : List ℝ) (v d : ℝ) (hd : 0 ≤ d) :
    v ≤ advance v d fs ∧ clipped fs (advance v d fs) - clipped fs v ≤ d := by
  induction fs generalizing v d with
  | nil => simp [advance,clipped,hd]
  | cons f fs ih =>
    simp only [advance, Nat.cast_add, Nat.cast_one]
    split_ifs with low small
    · obtain ⟨grow,cap⟩ := ih v d hd
      simpa [clipped, min_eq_right low, min_eq_right (low.trans grow)] using And.intro grow cap
    · let k : ℝ := fs.length + 1
      have hk : 0 < k := by dsimp [k]; positivity
      have gr : v ≤ v + d/k := by linarith [div_nonneg hd hk.le]
      refine ⟨gr,?_⟩
      have hc := clip_unit (f::fs) gr
      have he : ((f::fs).length : ℝ) = k := by simp [k]
      rw [he, add_sub_cancel_left, show k * (d / k) = d by field_simp] at hc
      exact hc
    · let k : ℝ := fs.length + 1
      have pos : v ≤ f := by grind
      have hrem : 0 ≤ d-k*(f-v) := by dsimp [k]; push_cast at *; linarith
      obtain ⟨gr,hcap⟩ := ih f (d-k*(f-v)) hrem
      refine ⟨pos.trans gr,?_⟩
      have hfirst := clip_unit (f::fs) pos
      have he : ((f::fs).length : ℝ) = k := by simp [k]
      rw [he] at hfirst
      change clipped (f::fs) (advance f (d-k*(f-v)) fs) - clipped (f::fs) v ≤ d
      have eq : clipped (f::fs) (advance f (d-k*(f-v)) fs) - clipped (f::fs) f =
          clipped fs (advance f (d-k*(f-v)) fs) - clipped fs f := by
        simp [clipped, min_eq_right gr]
      linarith

variable {ι : Type*}
private def start (len : ι → ℕ) (p : ι × ℝ) := p.2 - len p.1
private def atLevel (len : ι → ℕ) (p : ι × ℝ) (u : ℝ) := max 0 (min u p.2 - start len p)
private def work (len : ι → ℕ) (tags : List (ι × ℝ)) (u : ℝ) :=
  (tags.map (fun p => atLevel len p u)).sum

private theorem work_mono (len : ι → ℕ) (tags : List (ι × ℝ)) : Monotone (work len tags) := by
  intro u v huv
  induction tags with
  | nil => rfl
  | cons p ps ih =>
    change atLevel len p u + work len ps u ≤ atLevel len p v + work len ps v
    exact add_le_add (by unfold atLevel; gcongr) ih

private theorem work_delta (len : ι → ℕ) (tags : List (ι × ℝ)) {u v : ℝ}
    (hu : ∀ p ∈ tags, start len p ≤ u) (hv : u ≤ v) :
    work len tags v - work len tags u =
      clipped (tags.map Prod.snd) v - clipped (tags.map Prod.snd) u := by
  induction tags with
  | nil => rfl
  | cons p ps ih =>
    have hp := hu p (by simp)
    have hf : start len p ≤ p.2 := by simp [start]
    have hz := le_min hp hf
    have hy := le_min (hp.trans hv) hf
    have ht := ih (fun q h => hu q (by simp [h]))
    simp only [work, clipped, atLevel, List.map_cons, List.sum_cons, max_eq_right (sub_nonneg.mpr hz),
      max_eq_right (sub_nonneg.mpr hy)] at ht ⊢
    linarith

private theorem insert_work {len : ι → ℕ} {s : FairSojourn.Clock ι} {arr : ι → ℝ} {x : ι}
    (u : ℝ) :
    work len (admitJob len arr s x).finishes u =
      atLevel len (x,(admitJob len arr s x).virtualTime + len x) u + work len s.finishes u := by
  exact ((List.perm_orderedInsert (fun a b : ι × ℝ => a.2 ≤ b.2)
    (x, (admitJob len arr s x).virtualTime + len x) s.finishes).map
      (fun p => atLevel len p u)).sum_eq

private theorem before_new (len : ι → ℕ) (x : ι) (u v : ℝ) (hu : u ≤ v) :
    atLevel len (x,v + len x) u = 0 := by
  simp only [atLevel, start, add_sub_cancel_right]
  exact max_eq_left (sub_nonpos.mpr ((min_le_left ..).trans hu))

private structure Valid (len : ι → ℕ) (arr : ι → ℝ) (s : FairSojourn.Clock ι) : Prop where
  past : ∀ p ∈ s.finishes, start len p ≤ s.virtualTime
  capacity : ∀ p ∈ s.finishes,
    work len s.finishes s.virtualTime - work len s.finishes (start len p) ≤ s.time - arr p.1
  between : ∀ p ∈ s.finishes, ∀ q ∈ s.finishes,
    work len s.finishes (start len q) - work len s.finishes (start len p) ≤ max 0 (arr q.1 - arr p.1)
  sorted : s.finishes.Pairwise (fun a b => a.2 ≤ b.2)
private theorem admit_valid (len : ι → ℕ) (arr : ι → ℝ) (s : FairSojourn.Clock ι)
    (x : ι) (hs : Valid len arr s) (ht : s.time ≤ arr x) : Valid len arr (admitJob len arr s x) := by
  let s' := admitJob len arr s x
  let v := s'.virtualTime
  let fresh : ι × ℝ := (x,v + len x)
  have start_new : start len fresh = v := by simp [start,fresh]
  have mem (p : ι × ℝ) : p ∈ s'.finishes ↔ p = fresh ∨ p ∈ s.finishes :=
    List.mem_orderedInsert _
  obtain ⟨grow,cap⟩ := advance_budget (s.finishes.map Prod.snd) s.virtualTime
    (arr x - s.time) (sub_nonneg.mpr ht)
  change s.virtualTime ≤ v at grow
  have inc : work len s.finishes v - work len s.finishes s.virtualTime ≤ arr x - s.time := by
    rwa [work_delta len _ hs.past grow]
  have eq {u : ℝ} (hu : u ≤ v) : work len s'.finishes u = work len s.finishes u := by
    rw [insert_work, before_new len x _ _ hu, zero_add]
  have old {p : ι × ℝ} (hp : p ∈ s.finishes) := (hs.past p hp).trans grow
  have budget {p : ι × ℝ} (hp : p ∈ s.finishes) :
      work len s.finishes v - work len s.finishes (start len p) ≤ arr x - arr p.1 := by
    linarith [hs.capacity p hp]
  change Valid len arr s'
  constructor
  · intro p hp
    rcases (mem p).mp hp with rfl | h
    · exact start_new.le
    · exact old h
  · intro p hp
    change work len s'.finishes v - _ ≤ arr x - _
    rcases (mem p).mp hp with rfl | h
    · simp [start_new, fresh]
    · rw [eq le_rfl,eq (old h)]
      exact budget h
  · intro p hp q hq
    rcases (mem p).mp hp with rfl | hp <;> rcases (mem q).mp hq with rfl | hq
    · simp
    · rw [start_new,eq (old hq),eq le_rfl]
      exact (sub_nonpos.mpr (work_mono len _ (old hq))).trans (le_max_left ..)
    · rw [start_new,eq le_rfl,eq (old hp)]
      exact (budget hp).trans (le_max_right ..)
    · rw [eq (old hq),eq (old hp)]
      exact hs.between _ hp _ hq
  · let R (a b : ι × ℝ) := a.2 ≤ b.2
    letI : Std.Total R := ⟨fun a b => le_total a.2 b.2⟩
    letI : IsTrans _ R := ⟨fun _ _ _ => le_trans⟩
    exact List.Pairwise.orderedInsert (r := R) fresh _ hs.sorted

private theorem finish_valid [Fintype ι] (m : ℕ) [NeZero m] (len : ι → ℕ) (h : ι → unitInterval) :
    let arr := fun y => FairSojourn.arrival (FairSojourn.lapStart m len (fun y => canonical m (h y))) (h y)
    let tags := FairSojourn.finishTags m len h
    tags.Pairwise (fun a b => a.2 ≤ b.2) ∧
    ∀ p ∈ tags, ∀ q ∈ tags, work len tags (start len q) - work len tags (start len p) ≤
      max 0 (arr q.1 - arr p.1) := by
  intro arr tags
  let order := (Finset.univ : Finset ι).toList.mergeSort (fun x y => decide (arr x ≤ arr y))
  have ordered : order.Pairwise (fun a b => arr a ≤ arr b) := by
    simpa [order] using (List.pairwise_mergeSort (le := fun x y : ι => decide (arr x ≤ arr y))
      (fun a b c => by simpa using (fun (hab : arr a ≤ arr b) (hbc : arr b ≤ arr c) => hab.trans hbc))
      (fun a b => by simpa using le_total (arr a) (arr b)) (Finset.univ : Finset ι).toList)
  have run (l : List ι) (hl : l.Pairwise (fun a b => arr a ≤ arr b)) (s : FairSojourn.Clock ι)
      (hs : Valid len arr s) (ht : ∀ x ∈ l, s.time ≤ arr x) : Valid len arr (l.foldl (admitJob len arr) s) := by
    induction l generalizing s with
    | nil => exact hs
    | cons x xs ih =>
      exact ih hl.of_cons _ (admit_valid len arr _ _ hs (ht x (by simp))) (List.pairwise_cons.mp hl).1
  have idle : Valid len arr (⟨0,0,[]⟩ : Clock ι) := by constructor <;> simp
  have hf := run order ordered _ idle (fun x _ => add_nonneg (Nat.cast_nonneg _) (Int.fract_nonneg _))
  exact ⟨hf.sorted,hf.between⟩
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

private theorem tag_sum [Fintype ι] {tags : List (ι × ℝ)}
    (perm : (tags.map Prod.fst).Perm (Finset.univ : Finset ι).toList) (g : ι × ℝ → ℝ) :
    (tags.map g).sum = ∑ y, g (y,(tags.lookup y).getD 0) := by
  let F (y : ι) := g (y,(tags.lookup y).getD 0)
  have nd := perm.nodup_iff.mpr (Finset.nodup_toList _)
  have eq : tags.map g = (tags.map Prod.fst).map F := by
    rw [List.map_map]
    apply List.map_congr_left
    intro p hp
    simp [F, lookup_mem _ nd p hp]
  rw [eq,(perm.map F).sum_eq,Finset.sum_map_toList]

private theorem overlap (len : ι → ℕ) (x : ι) (f : ℝ) (p : ι × ℝ) :
    max 0 (min f p.2 - max (f-len x) (p.2-len p.1)) =
      atLevel len p f - atLevel len p (f-len x) := by
  unfold atLevel start
  have h : (0:ℝ) ≤ len x := by positivity
  simp only [max_def,min_def]
  split_ifs <;> linarith

private theorem sojourn_eq [Fintype ι] (m : ℕ) [NeZero m] (len : ι → ℕ)
    (h : ι → unitInterval) (x : ι) :
    let tags := finishTags m len h
    let f := (tags.lookup x).getD 0
    sojourn m len h x = ENNReal.ofReal (work len tags f - work len tags (f - len x)) := by
  intro tags f
  change ENNReal.ofReal ((tags.map _).sum) = _
  congr 1
  simp only [overlap]
  change (tags.map (fun p => atLevel len p f - atLevel len p (f-len x))).sum = _
  generalize (f-len x) = s
  induction tags with
  | nil => simp [work]
  | cons a as ih => simp only [work,List.map_cons,List.sum_cons] at ih ⊢; linarith

private theorem selected_work [Fintype ι] (len : ι → ℕ) (tags : List (ι × ℝ))
    (perm : (tags.map Prod.fst).Perm (Finset.univ : Finset ι).toList)
    (S : Finset ι) {u v : ℝ} (huv : u ≤ v)
    (covers : ∀ y ∈ S, u ≤ (tags.lookup y).getD 0 - len y ∧ (tags.lookup y).getD 0 ≤ v) :
    ∑ y ∈ S, (len y : ℝ) ≤ work len tags v - work len tags u := by
  unfold work
  rw [tag_sum perm,tag_sum perm,← Finset.sum_sub_distrib]
  let weight (y : ι) := atLevel len (y,(tags.lookup y).getD 0) v - atLevel len (y,(tags.lookup y).getD 0) u
  have nonneg (y : ι) : 0 ≤ weight y := by
    apply sub_nonneg.mpr
    unfold atLevel
    gcongr
  calc
    _ = ∑ y ∈ S, weight y := by
      apply Finset.sum_congr rfl
      intro y hy
      obtain ⟨lo,hi⟩ := covers y hy
      have hlen : 0 ≤ (len y : ℝ) := by positivity
      simp only [weight,atLevel,start,min_eq_right hi,sub_sub_cancel,max_eq_right hlen]
      rw [max_eq_left (sub_nonpos.mpr ((min_le_left ..).trans lo)),sub_zero]
    _ ≤ _ := Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) (fun y _ _ => nonneg y)

private theorem fold_perm {ι : Type*} (len : ι → ℕ) (arr : ι → ℝ) (order : List ι)
    (s : FairSojourn.Clock ι) :
    ((order.foldl (FairSojourn.admitJob len arr) s).finishes.map Prod.fst).Perm
      (order.reverse ++ s.finishes.map Prod.fst) := by
  induction order generalizing s with
  | nil => simp
  | cons x xs ih =>
    have h := List.perm_orderedInsert (fun a b : ι × ℝ => a.2 ≤ b.2)
      (x, (FairSojourn.admitJob len arr s x).virtualTime + len x) s.finishes
    have hp := h.map Prod.fst
    simpa [List.reverse_cons, List.append_assoc] using
      (ih (FairSojourn.admitJob len arr s x)).trans (hp.append_left xs.reverse)

private theorem checked_deadline (m : ℕ) [NeZero m] {ι : Type*} [Fintype ι]
    (len : ι → ℕ) (hlen : ∀ x, 1 ≤ len x) (room : (∑ x, len x) < m)
    (h : ι → unitInterval) (x : ι) :
    (scanCost m len h (some x) (h x) : ℝ≥0∞) ≤ 1 + sojourn m len h x := by
  let c := fun y => canonical m (h y)
  let tags := finishTags m len h
  let order := tags.map Prod.fst
  let f := fun y => (tags.lookup y).getD 0
  let entry := fun y => f y - len y
  let cut := lapStart m len c
  let arr := fun y => arrival cut (h y)
  let occ := table m len h
  have perm : order.Perm (Finset.univ : Finset ι).toList := by
    let l := (Finset.univ : Finset ι).toList.mergeSort (fun a b => decide (arr a ≤ arr b))
    have q := fold_perm len arr l (⟨0,0,[]⟩ : Clock ι)
    exact (by simpa [order,tags,finishTags,l,arr,cut,c] using q : order.Perm l.reverse).trans
      (l.reverse_perm.trans (List.mergeSort_perm ..))
  have nd := perm.nodup_iff.mpr (Finset.nodup_toList _)
  have all (y : ι) : y ∈ order := perm.mem_iff.mpr (by simp)
  have tag_mem (y : ι) : (y,f y) ∈ tags := by
    obtain ⟨p,hp,hpy⟩ := List.mem_map.mp (all y)
    have eq : f p.1 = p.2 := by simp [f,lookup_mem _ nd _ hp]
    subst y
    simpa only [eq] using hp
  have valid := finish_valid m len h
  have order_key : order.Pairwise (fun a b => -f b ≤ -f a) := by
    apply List.pairwise_map.mpr
    apply valid.1.imp_of_mem
    intro p q hp hq hle
    have ep : f p.1 = p.2 := by simp [f,lookup_mem _ nd p hp]
    have eq : f q.1 = q.2 := by simp [f,lookup_mem _ nd q hq]
    exact neg_le_neg (ep.trans_le (hle.trans_eq eq.symm))
  have prior := (priority_prefix len c (fun y => -f y) order order_key).2
  have place := lemma_3_3 len hlen c order nd all room
  have hp : IsCatalanPlacement len c occ := ⟨place.1,place.2,(home_prefix len c order nd).2⟩
  obtain ⟨z,hz,hcut⟩ : ∃ z, occ z = none ∧ cut = shift z 1 := by
    obtain ⟨g,hg⟩ := global_gap hp.1 room
    have he : ¬ loadOccupied len c g := fun hh => ((load_iff hlen hp room g).mp hh) hg
    cases hn : (List.finRange m).find? (fun j => decide (¬ loadOccupied len c j)) with
    | none => exact False.elim ((List.find?_eq_none.mp hn g (List.mem_finRange g)) (by simp [he]))
    | some z =>
      have hm : ¬loadOccupied len c z := by simpa using (List.find?_some hn)
      refine ⟨z,not_not.mp (fun hh => hm ((load_iff hlen hp room z).mpr hh)),?_⟩
      simp only [cut,lapStart,hn]
  obtain ⟨e,he,_⟩ := hp.1.2.1 x (len x-1) (by have := hlen x; omega)
  have hr (y : ι) : 0 < cdist z (c y) := by
    obtain ⟨a,ha,_⟩ := hp.1.2.1 y 0 (hlen y)
    exact (cut_word hlen hp hz ha).1
  have hm : 1 < m := lt_of_le_of_lt (hr x) (distance_lt z (c x))
  have coords (y : ι) : arr y = (cdist z (c y) : ℝ) - 1 + Int.fract ((m:ℝ) * (h y : ℝ)) := by
    change (cdist cut (c y) : ℝ) + _ = _
    rw [hcut,distance_from_cut z, distance_shift z 1 hm,if_pos (show 1 ≤ cdist z (c y) from hr y),Nat.cast_sub (show 1 ≤ cdist z (c y) from hr y)]
    norm_num
  obtain ⟨b,hbx,hmass⟩ := busy_suffix len hlen c occ hp f (by
    intro e y j he d hd
    obtain ⟨w,k,hw,hk⟩ := prior e y j he d hd
    exact ⟨w,k,hw,neg_le_neg_iff.mp hk⟩) z hz x e he
  let S := Finset.univ.filter (fun y => b < cdist z (c y) ∧ f y ≤ f x)
  have hxS : x ∈ S := by simp [S,hbx]
  obtain ⟨y,hy,hmin⟩ := S.exists_min_image entry ⟨x,hxS⟩
  have hyb := (Finset.mem_filter.mp hy).2.1
  have hlenx : entry x ≤ f x := sub_le_self _ (Nat.cast_nonneg _)
  have cover := selected_work len tags perm S ((hmin x hxS).trans hlenx)
    (fun j hj => ⟨hmin _ hj,(Finset.mem_filter.mp hj).2.2⟩)
  have between := valid.2 _ (tag_mem y) _ (tag_mem x)
  change work len tags (entry x) - work len tags (entry y) ≤ max 0 (arr x - arr y) at between
  have home (j : ι) (hj : b < cdist z (c j)) : (b : ℝ) ≤ arr j := by
    have h1 : (b : ℝ) + 1 ≤ cdist z (c j) := by exact_mod_cast hj
    rw [coords]
    linarith [Int.fract_nonneg ((m:ℝ) * (h j : ℝ))]
  have lag : max 0 (arr x-arr y) ≤ arr x-b :=
    max_le (sub_nonneg.mpr (home x hbx)) (sub_le_sub_left (home y hyb) _)
  have hxe := (cut_word hlen hp hz he).2
  have hbe : b ≤ cdist z e := hbx.le.trans hxe
  have hc : (cdist z e : ℝ) - b ≤ ∑ j ∈ S, (len j : ℝ) := by
    rw [← Nat.cast_sub hbe,← Nat.cast_sum]
    rw [mass_filter] at hmass
    exact_mod_cast (show cdist z e - b ≤ ∑ j ∈ S, len j by simpa [S] using hmass)
  change (∑ j ∈ S, (len j : ℝ)) ≤ work len tags (f x) - work len tags (entry y) at cover
  have dt := sojourn_eq m len h x
  change sojourn m len h x = ENNReal.ofReal (work len tags (f x) - work len tags (entry x)) at dt
  have hn := sub_nonneg.mpr (work_mono len tags hlenx)
  rw [dt,← ENNReal.ofReal_one,← ENNReal.ofReal_add zero_le_one hn]
  have hcost := pos_cost hp hlen x e he
  change (queryCost len c occ (some x) (c x) : ℝ≥0∞) ≤ _
  rw [hcost,← ENNReal.ofReal_natCast]
  apply ENNReal.ofReal_le_ofReal
  rw [distance_from_cut z _ e,if_pos hxe,Nat.cast_add,Nat.cast_sub hxe,Nat.cast_one]
  have hupper : arr x < (cdist z (c x) : ℝ) := by rw [coords]; linarith [Int.fract_lt_one ((m:ℝ) * (h x : ℝ))]
  linarith

end FSCHDeadline

open CatalanHashing.Dynamic
open scoped ENNReal

theorem solution (m : ℕ) [NeZero m] {ι : Type*} [Fintype ι]
    (len : ι → ℕ) (hlen : ∀ x, 1 ≤ len x) (hroom : (∑ x, len x) < m)
    (h : ι → unitInterval) (x : ι) :
    (FairSojourn.scanCost m len h (some x) (h x) : ℝ≥0∞) ≤
      1 + FairSojourn.sojourn m len h x := FSCHDeadline.checked_deadline m len hlen hroom h x
