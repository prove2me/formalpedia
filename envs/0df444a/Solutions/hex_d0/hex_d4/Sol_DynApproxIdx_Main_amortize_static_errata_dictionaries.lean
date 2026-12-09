-- Prove2me | solution 1 for DynApproxIdx.Main.amortize_static_errata_dictionaries
-- status  : ACCEPTED   (prove)
-- author  : @jonas
-- created : 2026-12-09T16:48:26.948637+00:00
-- url     : https://prove2.me/submissions/70f727ba-07cd-459d-8b4a-802159cf7888

import Definitions.hex_61.hex_45.Def_DynApproxIdx_Main_StaticBucketStorage
import Theorems.hex_18.hex_f4.Thm_DynApproxIdx_Main_amortize_static_errata_handles
import Theorems.hex_f3.hex_22.Thm_DynApproxIdx_Main_weighted_errata_group_cover
open DynApproxIdx.Main WeightedGroups GroupRouting ErrataBuckets StaticCatalogs ErrataRankCharge StaticHandleCharge StaticBucketStorage
private theorem gather_ok (tag : Entry → ℕ) (xs : List Entry)
    (ord : xs.Pairwise fun x y => tag x ≤ tag y) :
    let bs := gather tag xs
    bs.flatMap Prod.snd=xs ∧ (bs.Pairwise fun x y => x.1 < y.1) ∧
    ∀ b∈bs, b.2≠[] ∧ ∀ x∈b.2, tag x=b.1 := by
  induction xs with
  | nil => simp [gather]
  | cons x xs ih =>
    obtain ⟨lx,tail⟩ := List.pairwise_cons.mp ord
    obtain ⟨e,sorted,elem⟩ := ih tail
    cases bq : gather tag xs with
    | nil =>
      simp only [bq,List.flatMap_nil] at e
      simp [gather,←e];grind
    | cons b bs =>
      rw [bq] at e sorted elem
      obtain ⟨later,bs_ord⟩ := List.pairwise_cons.mp sorted
      obtain ⟨ne,same⟩ := elem b (.head _)
      obtain ⟨y,hy⟩ := List.exists_mem_of_ne_nil _ ne
      have lower : tag x ≤ b.1 := by
        rw [←same y hy]
        apply lx
        rw [←e]
        exact List.mem_flatMap.mpr ⟨b,.head _,hy⟩
      rcases b with ⟨j,es⟩
      by_cases h : tag x=j
      · simp only [gather,bq,h,if_true,List.flatMap_cons] at ⊢ e
        refine ⟨by rw [←e];rfl,List.pairwise_cons.mpr ⟨later,bs_ord⟩,?_⟩
        intro z hz
        rcases List.mem_cons.mp hz with rfl|inbs
        · exact ⟨by simp,fun y hy => (List.mem_cons.mp hy).elim (fun eq => eq ▸ h) (same y)⟩
        · exact elem z (.tail _ inbs)
      · simp only [gather,bq,h,if_false]
        refine ⟨by simpa using congrArg (List.cons x) e,?_,?_⟩
        · refine List.pairwise_cons.mpr ⟨?_,sorted⟩
          intro z hz
          have lt : tag x < j := lt_of_le_of_ne lower h
          rcases List.mem_cons.mp hz with rfl|hb
          · exact lt
          · exact lt.trans (later _ hb)
        · intro z hz
          rcases List.mem_cons.mp hz with rfl|hb
          · simp
          · exact elem z hb

private theorem bins_ok (tag : Entry → ℕ) (xs : List Entry) :
    let bs := bins tag xs
    (bs.flatMap Prod.snd).Perm xs ∧ (bs.Pairwise fun x y => x.1 < y.1) ∧
    ∀ b∈bs, b.2≠[] ∧ ∀ x∈b.2, tag x=b.1 := by
  let le (a b : Entry) := decide (tag a ≤ tag b)
  have so := List.pairwise_mergeSort (le:=le) (by intro a b c;simpa only [le,decide_eq_true_eq] using (le_trans : tag a ≤ tag b → tag b ≤ tag c → tag a ≤ tag c))
        (by intro a b;simpa [le] using le_total (tag a) (tag b)) xs
  have ⟨e,ord,mem⟩ := gather_ok tag (xs.mergeSort le) (by simpa only [le,decide_eq_true_eq] using so)
  exact ⟨e ▸ List.mergeSort_perm xs le,ord,mem⟩

private theorem lookup_exact (bs : List Bucket) (ord : bs.Pairwise fun x y => x.1 < y.1) :
    ∀ b∈bs, contentsOf bs b.1=b.2 := by
  induction bs with
  | nil => simp
  | cons a bs ih =>
    obtain ⟨head,tail⟩ := List.pairwise_cons.mp ord
    intro b hb
    rcases List.mem_cons.mp hb with rfl|h
    · simp [contentsOf,List.lookup]
    · have ne := (head b h).ne
      have no : (b.1 == a.1)=false := beq_eq_false_iff_ne.mpr (Ne.symm ne)
      simpa only [contentsOf,List.lookup,no] using ih tail b h

private theorem grouped_all (bs : List Bucket) (ord : bs.Pairwise fun x y => x.1 < y.1) :
    grouped bs (weights bs)=bs.flatMap Prod.snd := by
  simp only [grouped,weights,List.flatMap_map]
  simp only [List.flatMap_def]
  exact congrArg List.flatten (List.map_congr_left (lookup_exact bs ord))

private theorem members_sub (tr : Tree) (r : Piece) (hr : r∈handles tr) : ∀ a∈members r,a∈contents tr := by
  induction tr with
  | empty => obtain rfl : r=.sub .empty := by simpa [handles] using hr
             simp [members,contents]
  | node l x t il ir =>
    change r∈[.sub (.node l x t),.one x] ++ handles l ++ handles t at hr
    rcases List.mem_append.mp hr with hr|hr
    · rcases List.mem_append.mp hr with hr|hr
      · rcases List.mem_cons.mp hr with rfl|hs
        · exact fun _ ha => ha
        · obtain rfl := List.mem_singleton.mp hs
          intro a ha;obtain rfl := List.mem_singleton.mp ha;simp [contents]
      · intro a ha;simpa only [contents,List.mem_append] using Or.inl (Or.inl (il hr a ha))
    · intro a ha;exact List.mem_append_right _ (ir hr a ha)

private theorem cat_copies (id : ℕ) (bs : List Bucket) (is : List Item) :
    copiesOf id (grouped bs is)=owned (fun i => copiesOf id (contentsOf bs i.1)) is := by
  induction is with
  | nil => simp [copiesOf,grouped,owned]
  | cons i is ih =>
    change copiesOf id (contentsOf bs i.1++grouped bs is)=_
    simp only [copiesOf,List.countP_append] at ih ⊢
    rw [ih];rfl

theorem solution (xs : List Entry) (id : ℕ) (tag : Entry → ℕ) (F : ℕ → ℕ) (mon : Monotone F) :
    let bs := bins tag xs
    let leaves := bs.map Prod.snd
    let G := fun j => F (j+2)
    storage id (fun db => F (rank (3*db.length))) (groups bs) +
      2*storage id (fun db => reserve G (rank db.length)) leaves ≤
      2*copiesOf id xs*reserve G (rank xs.length+1) := by
  let bs := bins tag xs
  let ws := weights bs
  let tr := hierarchy bs
  let C := fun a : Item => copiesOf id (contentsOf bs a.1)
  let G := fun j => F (j+2)
  obtain ⟨perm,ord,labels⟩ := bins_ok tag xs
  have pos (i : Item) (hi : i∈ws) : 0 < i.2 := by
    obtain ⟨b,hb,rfl⟩ := List.mem_map.mp hi
    exact List.length_pos_iff.mpr (labels b hb).1
  have eq : contents tr=ws := (weighted_errata_group_cover ws pos).1
  have all := amortize_static_errata_handles ws pos C F mon
  have mass_eq : mass ws=xs.length := by
    rw [←perm.length_eq,List.length_flatMap];simp [ws,weights,mass,List.map_map,Function.comp_def,bs]
  have own_eq : owned C ws=copiesOf id xs := by
    rw [←cat_copies,grouped_all bs ord]
    exact perm.countP_congr (by simp)
  have size (a : Item) (ha : a∈ws) : (contentsOf bs a.1).length=a.2 := by
    obtain ⟨b,hb,rfl⟩ := List.mem_map.mp ha;rw [lookup_exact bs ord b hb]
  have footprint : storage id (fun db => F (rank (3*db.length))) (groups bs)=
      ((handles tr).map (handleCost C F)).sum := by
    unfold storage groups BatchedErrata.payloads
    simp only [List.map_map,Function.comp_def]
    apply congrArg List.sum
    apply List.map_congr_left
    intro h hh
    have length_eq : (grouped bs (members h)).length=mass (members h) := by
      rw [grouped,List.length_flatMap,mass]
      exact congrArg List.sum (List.map_congr_left fun a ha => size a (eq ▸ members_sub tr h hh a ha))
    rw [length_eq,cat_copies];rfl
  have escrow : storage id (fun db => reserve G (rank db.length)) (bs.map Prod.snd)=credits C G ws := by
    simp only [storage,credits,ws,weights,List.map_map,Function.comp_def]
    apply congrArg List.sum;apply List.map_congr_left
    intro b hb
    change copiesOf id b.2*_ = copiesOf id (contentsOf bs b.1)*_
    rw [lookup_exact bs ord b hb]
  change ((handles tr).map (handleCost C F)).sum + 2*credits C G ws ≤ 2*owned C ws*reserve G (rank (mass ws)+1) at all
  rw [←footprint,←escrow,own_eq,mass_eq] at all
  exact all
