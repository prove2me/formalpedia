-- Prove2me | solution 1 for DynApproxIdx.Main.amortize_prepared_errata_family
-- status  : ACCEPTED   (prove)
-- author  : @jonas
-- created : 2026-12-09T16:54:40.697726+00:00
-- url     : https://prove2.me/submissions/93a1fd79-e0ca-480f-9ab8-879008e595cd

import Definitions.hex_07.hex_0d.Def_DynApproxIdx_Main_PreparedStorageWork
import Theorems.hex_d0.hex_d4.Thm_DynApproxIdx_Main_amortize_static_errata_dictionaries
import Theorems.hex_f3.hex_22.Thm_DynApproxIdx_Main_weighted_errata_group_cover
open DynApproxIdx.Main WeightedGroups GroupRouting ErrataDivergence BatchedErrata ErrataBuckets StaticCatalogs StaticBucketStorage MajorityReference PreparedLightChildren SubstitutionCoordinates SubstitutionErrata ErrataRankCharge PreparedStorageWork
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


private theorem typed (xs : List Entry) (tag : Entry → ℕ) :
    let bs := bins tag xs
    (bs.flatMap Prod.snd).Perm xs ∧
    contents (hierarchy bs)=weights bs ∧
    ∀ b∈bs,contentsOf bs b.1=b.2 := by
  obtain ⟨perm,ord,labels⟩ := bins_ok tag xs
  apply And.intro perm
  refine ⟨(weighted_errata_group_cover _ ?_).1,lookup_exact _ ord⟩
  intro i hi
  obtain ⟨b,hb,rfl⟩ := List.mem_map.mp hi
  exact List.length_pos_iff.mpr (labels b hb).1

private theorem sum_cat (id : ℕ) (f : List Entry → ℕ) (X Y : List (List Entry)) :
    storage id f (X++Y)=storage id f X+storage id f Y := by simp [storage]
private theorem sum_congr {α : Type} (ls : List α) (f g : α → ℕ)
    (h : ∀ a∈ls,f a=g a) : (ls.map f).sum=(ls.map g).sum :=
  congrArg List.sum (List.map_congr_left h)
private theorem sum_le {α : Type} (ls : List α) (f g : α → ℕ)
    (h : ∀ a∈ls,f a≤g a) : (ls.map f).sum≤(ls.map g).sum := by
  induction ls with
  | nil => simp
  | cons a ls ih =>
    simp only [List.map_cons,List.sum_cons]
    exact Nat.add_le_add (h a (by simp)) (ih (fun x hx => h x (by simp [hx])))
private theorem sum_scale {α : Type} (ls : List α) (f : α → ℕ) (n : ℕ) :
    (ls.map (fun x => n*f x)).sum = n*(ls.map f).sum := by induction ls <;> simp_all [Nat.mul_add]
private theorem sum_add {α : Type} (ls : List α) (f g : α → ℕ) :
    (ls.map (fun x => f x+g x)).sum = (ls.map f).sum+(ls.map g).sum := by induction ls <;> simp_all <;> omega
private theorem sum_flat (id : ℕ) (F : List Entry → ℕ) (ds : List (List Entry)) (f : List Entry → List (List Entry)) :
    storage id F (ds.flatMap f)=(ds.map fun x => storage id F (f x)).sum := by
  induction ds with
  | nil => simp [storage]
  | cons x ds ih => simp only [List.flatMap_cons,sum_cat,ih,List.map_cons,List.sum_cons]
private theorem copies_cat (id : ℕ) (db : List (List Entry)) : storage id (fun _ => 1) db=copiesOf id db.flatten := by
  induction db with
  | nil => simp [storage,copiesOf]
  | cons a db ih =>
    simp only [storage,List.map_cons,List.sum_cons,Nat.mul_one] at ih ⊢
    simp [copiesOf,List.countP_append] at *
private theorem leaves (id : ℕ) (xs : List Entry) (tag : Entry → ℕ) :
    storage id (fun _ => 1) ((bins tag xs).map Prod.snd)=copiesOf id xs := by
  rw [copies_cat]
  have p := (typed xs tag).1
  exact p.countP_congr (by simp)
private theorem no_bigger (xs : List Entry) (tag : Entry → ℕ) (b : Bucket) (hb : b∈bins tag xs) :
    b.2.length ≤ xs.length := by
  have p := (typed xs tag).1
  rw [←p.length_eq,List.length_flatMap]
  exact List.le_sum_of_mem (List.mem_map_of_mem (f:=fun a : Bucket => a.2.length) hb)

private theorem depth_eq (xs : List Entry) (r : Word) :
    let bs := depthCatalogs r xs
    depthSuffixes bs=bs.map (fun b => suffixes b.1 b.2) := by
  have ⟨_,eq,look⟩ := typed xs (fun e => lcp r e.2)
  dsimp only [depthSuffixes,depthCatalogs]
  rw [eq]
  simp only [weights,List.map_map,Function.comp_def]
  apply List.map_congr_left;intro b hb;rw [look b hb]

private theorem raw_eq (xs : List Entry) :
    let bs := symbolBins xs
    (contents (hierarchy bs)).map (fun i => contentsOf bs i.1)=bs.map Prod.snd := by
  have ⟨_,eq,look⟩ := typed xs (fun e => nextKey e.2)
  dsimp only [symbolBins]
  rw [eq]
  simp only [weights,List.map_map,Function.comp_def]
  exact List.map_congr_left look

private theorem suffix_copies (id d : ℕ) (xs : List Entry) : copiesOf id (suffixes d xs)=copiesOf id xs := by
  simp [copiesOf,suffixes,List.countP_map,Function.comp_def]
private theorem suffix_charge (id : ℕ) (F : ℕ → ℕ) (xs : List Entry) (r : Word) :
    let bs := depthCatalogs r xs
    storage id (fun s => F s.length) (depthSuffixes bs)=storage id (fun s => F s.length) (bs.map Prod.snd) := by
  dsimp only
  rw [depth_eq];simp [storage,List.map_map,Function.comp_def,suffix_copies,suffixes,List.countP_map,copiesOf]
private theorem tr_copy (id k : ℕ) (changeKey : Word → List Word) (small : ∀ w,(changeKey w).length≤k)
    (xs : List Entry) : copiesOf id (transform changeKey xs) ≤ k*copiesOf id xs ∧
      (transform changeKey xs).length≤k*xs.length := by
  induction xs with
  | nil => simp [copiesOf,transform]
  | cons e xs ih =>
    obtain ⟨ci,li⟩ := ih
    have s := small e.2
    change copiesOf id ((List.map (fun w => (e.1,w)) (changeKey e.2))++transform changeKey xs) ≤ _ ∧ _
    simp only [copiesOf,List.countP_append,List.countP_map,Function.comp_def,List.countP_cons] at ci ⊢
    change _ ∧ ((List.map (fun w => (e.1,w)) (changeKey e.2))++transform changeKey xs).length≤_
    simp only [List.length_append,List.length_map,List.length_cons,Nat.mul_succ]
    by_cases h : e.1=id <;> simp [h,Nat.mul_add] <;> omega
private theorem transform_bill (id : ℕ) (F : ℕ → ℕ) (mon : Monotone F) (k : ℕ) (hk : k≤3)
    (changeKey : Word → List Word) (small : ∀ w,(changeKey w).length≤k) (dbs : List (List Entry)) :
    storage id (fun s => F (rank s.length)) (dbs.map (transform changeKey)) ≤ k*storage id (billed F) dbs := by
  unfold storage
  simp only [List.map_map,Function.comp_def]
  rw [←sum_scale]
  apply sum_le
  intro xs _
  obtain ⟨copy,len⟩ := tr_copy id k changeKey small xs
  have cost : F (rank (transform changeKey xs).length) ≤ billed F xs :=
    mon (Nat.log_mono_right (len.trans (Nat.mul_le_mul_right _ hk)))
  exact (Nat.mul_le_mul copy cost).trans_eq (Nat.mul_assoc ..)

private theorem storage_le (id : ℕ) (dbs : List (List Entry)) (f g : List Entry → ℕ)
    (le : ∀ s∈dbs,f s≤g s) : storage id f dbs ≤ storage id g dbs :=
  sum_le _ _ _ (fun s hs => Nat.mul_le_mul_left _ (le s hs))
private theorem storage_const (id : ℕ) (dbs : List (List Entry)) (n : ℕ) :
    storage id (fun _ => n) dbs=storage id (fun _ => 1) dbs*n := by
  induction dbs with
  | nil => simp [storage]
  | cons s dbs ih => simp only [storage,List.map_cons,List.sum_cons,Nat.mul_one,Nat.add_mul] at ih ⊢;rw [ih]
private theorem inc_eq (F : ℕ → ℕ) (xs : List Entry) :
    inclusive F xs=prior F xs+F (rank xs.length+2) := Finset.sum_range_succ ..
private theorem storage_inc (id : ℕ) (F : ℕ → ℕ) (dbs : List (List Entry)) :
    storage id (inclusive F) dbs = storage id (prior F) dbs+storage id (fun s => F (rank s.length+2)) dbs := by
  simp only [storage,inc_eq,Nat.mul_add,sum_add]
private theorem tr_tails (id : ℕ) (H : ℕ → ℕ) (mon : Monotone H) (dbs : List (List Entry)) :
    storage id (fun s => H s.length) (dbs.map (transform tails)) ≤ storage id (fun s => H s.length) dbs := by
  unfold storage;simp only [List.map_map,Function.comp_def]
  apply sum_le
  intro s _
  have ⟨len,sz⟩ := tr_copy id 1 tails (by intro w;cases w <;> simp [tails]) s
  simp only [Nat.one_mul] at len sz
  exact Nat.mul_le_mul len (mon sz)
private theorem raw_cost (id : ℕ) (F : ℕ → ℕ) (mon : Monotone F) (ss : List (List Entry))
    (W : ℕ) (maxlen : ∀ s∈ss,s.length≤W) :
    let syms := ss.flatMap (fun x => groups (symbolBins x))
    let raw := ss.flatMap (fun s => (symbolBins s).map Prod.snd)
    storage id (billed F) syms + 2*storage id (prior F) raw ≤ 2*storage id (prior F) ss +
       2*storage id (fun _ => 1) ss*F (rank W+2) := by
  have bulk : storage id (billed F) (ss.flatMap fun x => groups (symbolBins x))+
      2*storage id (prior F) (ss.flatMap fun s => (symbolBins s).map Prod.snd) ≤ 2*storage id (inclusive F) ss := by
    have parts (s : List Entry) (_ : s∈ss) := amortize_static_errata_dictionaries s id (fun e => nextKey e.2) F mon
    rw [sum_flat,sum_flat]
    unfold storage
    simp only [←sum_scale,←sum_add]
    apply sum_le
    intro s hs
    rw [sum_scale]
    exact (parts s hs).trans_eq (Nat.mul_assoc ..)
  have tail : storage id (fun s => F (rank s.length+2)) ss ≤ storage id (fun _ => 1) ss*F (rank W+2) := by
    rw [←storage_const]
    apply storage_le;intro s hs;apply mon;exact Nat.add_le_add_right (Nat.log_mono_right (maxlen s hs)) _
  rw [storage_inc] at bulk
  dsimp only
  nlinarith
private theorem preserve_children (id : ℕ) (ss : List (List Entry)) :
    storage id (fun _ => 1) (ss.flatMap fun s => (symbolBins s).map Prod.snd) =
    storage id (fun _ => 1) ss := by
  rw [sum_flat];unfold storage at *
  apply sum_congr;intro s hs
  simpa [storage,symbolBins] using leaves id s (fun e => nextKey e.2)

private theorem monotone_prior (F : ℕ → ℕ) {n m : ℕ} (le : n ≤ m) :
    reserve (fun j => F (j+2)) (rank n) ≤ reserve (fun j => F (j+2)) (rank m) :=
  Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono (Nat.log_mono_right le)) (by simp)

theorem solution (substitutions : Bool) (xs : List Entry) (id : ℕ) (r : Word)
    (F : ℕ → ℕ) (mon : Monotone F) (one : ∀ i,1≤F i) :
    let f := familyFor substitutions r xs
    storage id (fun _ => 1) f.child ≤ copiesOf id xs ∧
    storage id (fun _ => 1) ([xs]++f.direct) +
      storage id (fun s => F (rank s.length)) f.lower +
      24*storage id (prior F) f.child ≤ 24*copiesOf id xs*inclusive F xs := by
  let bs := depthCatalogs r xs
  let ds := groups bs
  let ss := depthSuffixes bs
  let sy := ss.flatMap (fun x => groups (symbolBins x))
  let raw := ss.flatMap (fun x => (symbolBins x).map Prod.snd)
  let children := raw.map (transform tails)
  let Y := storage id (prior F) ss
  let Z := storage id (prior F) children
  let W := copiesOf id xs
  let R := rank xs.length
  let G := fun j => F (j+2)
  let T := W*inclusive F xs
  let D := storage id (billed F) ds
  let S := storage id (billed F) sy
  have rawSame : ss.flatMap (fun x => (contents (hierarchy (symbolBins x))).map fun i => contentsOf (symbolBins x) i.1)=raw := by
    simp only [raw,List.flatMap_def];exact congrArg List.flatten (List.map_congr_left (fun x _ => raw_eq x))
  have childEq : (familyFor substitutions r xs).child=children := by
    cases substitutions <;> change _=raw.map _ <;> exact congrArg (List.map (transform tails)) rawSame
  have mx (s : List Entry) (hs : s∈ss) : s.length≤xs.length := by
    change s∈depthSuffixes (depthCatalogs r xs) at hs
    rw [depth_eq] at hs;obtain ⟨b,hb,rfl⟩ := List.mem_map.mp hs
    exact (List.length_map ..).le.trans (no_bigger xs _ b hb)
  have sy_mx (s : List Entry) (hs : s∈raw) : s.length≤xs.length := by
    obtain ⟨y,hy,hs⟩ := List.mem_flatMap.mp hs
    obtain ⟨b,hb,rfl⟩ := List.mem_map.mp hs
    exact (no_bigger y _ b hb).trans (mx y hy)
  have ssCopy : storage id (fun _ => 1) ss=W := (suffix_charge id (fun _ => 1) xs r).trans (leaves ..)
  have rawCopy : storage id (fun _ => 1) raw=W := (preserve_children id ss).trans ssCopy
  have childCopy : storage id (fun _ => 1) children≤W :=
    (tr_tails id (fun _ => 1) (by intro i j _;rfl) raw).trans_eq rawCopy
  have p := amortize_static_errata_dictionaries xs id (fun e => lcp r e.2) F mon
  have yy : Y=storage id (prior F) (bs.map Prod.snd) := suffix_charge id (fun n => reserve G (rank n)) xs r
  change D+2*storage id (prior F) (bs.map Prod.snd) ≤ 2*W*inclusive F xs at p
  rw [←yy,Nat.mul_assoc] at p
  change D+2*Y ≤ 2*T at p
  have rt : Z ≤ storage id (prior F) raw := tr_tails id _ (fun _ _ h => monotone_prior F h) raw
  have both := raw_cost id F mon ss xs.length mx
  change S + 2*storage id (prior F) raw ≤ 2*Y+2*storage id (fun _ => 1) ss*G R at both
  rw [ssCopy,Nat.mul_assoc] at both
  have cap : storage id (prior F) raw ≤ W*prior F xs := by
    rw [←rawCopy,←storage_const]
    apply storage_le;intro s hs;exact monotone_prior F (sy_mx s hs)
  have delta : Z+W*G R ≤ T := by
    have e : T=W*prior F xs+W*G R := by dsimp only [T,G,R];rw [inc_eq,Nat.mul_add]
    omega
  have unit : W ≤ W*G R := by simpa using Nat.mul_le_mul_left W (one (R+2))
  have plain (gs : List (List Entry)) : storage id (fun _ => 1) gs ≤ storage id (billed F) gs :=
    storage_le _ _ _ _ (fun x _ => one _)
  have rawBill (gs : List (List Entry)) : storage id (fun s => F (rank s.length)) gs ≤ storage id (billed F) gs :=
    storage_le _ _ _ _ (fun x _ => mon (Nat.log_mono_right (by change x.length≤3*x.length;omega)))
  have tailsBill : storage id (fun s => F (rank s.length)) (sy.map (transform tails)) ≤ S := by
    exact (tr_tails id (fun n => F (rank n)) (fun _ _ h => mon (Nat.log_mono_right h)) sy).trans (rawBill sy)
  have cp := transform_bill id F mon 3 (by decide) (copies r) (by intro w;unfold copies;dsimp only;split <;> simp) ds
  have sub := transform_bill id F mon 1 (by decide) (corrected r) (by intro w;unfold corrected;dsimp only;split <;> simp) ds
  have dp : storage id (fun _ => 1) ds ≤ D := plain ds
  have dl : storage id (fun s => F (rank s.length)) ds ≤ D := rawBill ds
  have sl : storage id (fun s => F (rank s.length)) sy ≤ S := rawBill sy
  change _ ≤ 3*D at cp
  change _ ≤ 1*D at sub
  have direct : storage id (fun _ => 1) ([xs]++(familyFor substitutions r xs).direct) ≤ D+2*W := by
    have eq : (familyFor substitutions r xs).direct=ds++ss := by cases substitutions <;> rfl
    rw [eq,sum_cat,sum_cat,ssCopy]
    change W*1+0+_ ≤ _
    omega
  have lower : storage id (fun s => F (rank s.length)) (familyFor substitutions r xs).lower ≤ 4*D+2*S := by
    cases substitutions with
    | false =>
      change storage id _ (((ds.map _ ++ ds) ++ sy) ++ sy.map _) ≤ _
      simp only [sum_cat];omega
    | true =>
      change storage id _ ((ds.map _ ++ ds) ++ sy.map _) ≤ _
      simp only [sum_cat];omega
  dsimp only
  rw [childEq]
  refine ⟨childCopy,?_⟩
  change _+_+24*Z ≤ 24*W*inclusive F xs
  rw [Nat.mul_assoc]
  change _ ≤ 24*T
  omega
