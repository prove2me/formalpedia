-- Prove2me | solution 1 for ExactPatternStream.lemma_8_4
-- status  : ACCEPTED   (prove)
-- author  : @cecece
-- created : 2026-12-02T21:06:14.91767+00:00
-- url     : https://prove2.me/submissions/3a67552f-35c4-428f-998d-1d4451a023bf

import Definitions.hex_35.hex_14.Def_ExactPatternStream_Pad
import Definitions.hex_c2.hex_9e.Def_ExactPatternStream_Build
import Theorems.hex_0d.hex_4d.Thm_ExactPatternStream_lemma_4_7
import Definitions.hex_98.hex_87.Def_ExactPatternStream_Candidates

namespace ExactPatternStream.Formal84CompletenessProof
open ExactPatternStream

theorem shift_mono (c p : ℕ) (zs : List ℕ) {i j : ℕ} (h : i ≤ j) :
    padShift c i p zs  ≤  padShift c j p zs := by
  induction zs generalizing p with
  | nil => rfl
  | cons a zs ih =>
    simp only [padShift]
    split_ifs <;> first | omega | exact Nat.add_le_add_left (ih _) _

theorem rho_strict {α : Type*} [DecidableEq α] (S : List α) (A : List Bool)
    (u : α) (c : ℕ) (v : α) : StrictMono (padRho S A u c v) := by
  intro i j hij
  exact Nat.add_lt_add_of_lt_of_le hij (shift_mono c 0 _ hij.le)

theorem expand_eq {α : Type*} (S : List α) (ρ : ℕ → ℕ) (z : α) (hm : StrictMono ρ)
    {j : ℕ} (hj : j<S.length) :
    (expand S ρ z).getD (ρ j) z=S.getD j z := by
  have he : (List.range S.length).find? (fun i => ρ i == ρ j)=some j := by
    cases h : (List.range S.length).find? (fun i => ρ i == ρ j) with
    | none =>
      have hbad := List.find?_eq_none.mp h j (List.mem_range.mpr hj)
      simp at hbad
    | some k =>
      have htest := List.find?_some h
      change (ρ k == ρ j)=true at htest
      exact congrArg some (hm.injective (beq_iff_eq.mp htest))
  have hbound := hm hj
  simp [expand,List.getD_eq_getElem?_getD,List.getElem?_map,List.getElem?_range,hbound,he]

theorem expand_other {α : Type*} (S : List α) (ρ : ℕ → ℕ) (z : α) (j : ℕ)
    (hn : ∀ i<S.length, ρ i≠j) : (expand S ρ z).getD j z=z := by
  have he : (List.range S.length).find? (fun i => ρ i == j)=none := by
    apply List.find?_eq_none.mpr
    intro k hk
    simp [hn k (List.mem_range.mp hk)]
  by_cases hj : j<ρ S.length <;>
    simp [expand,List.getD_eq_getElem?_getD,List.getElem?_map,List.getElem?_range,hj,he]

/-- Equal intervals of payloads, with identical relative images of every boundary,
expand to equal payload intervals. This also covers the padding lying between two payloads. -/
theorem expand_aligned {α : Type*} (S T : List α) (r t : ℕ → ℕ) (z : α)
    (hr : StrictMono r) (ht : StrictMono t) (a b n : ℕ) (ha : a+n ≤ S.length) (hb : b+n ≤ T.length)
    (hs : slice S a (a+n)=slice T b (b+n))
    (hpos : ∀ j ≤ n, r (a+j)-r a=t (b+j)-t b) :
    slice (expand S r z) (r a) (r (a+n)) = slice (expand T t z) (t b) (t (b+n)) := by
  have slen (A : List α) {i j : ℕ} (h : j ≤ A.length) :
      (slice A i j).length=j-i := by simp [slice]; omega
  have hA : r (a+n) ≤ (expand S r z).length := by simpa [expand] using hr.monotone ha
  have hB : t (b+n) ≤ (expand T t z).length := by simpa [expand] using ht.monotone hb
  apply List.ext_getElem (by rw [slen _ hA,slen _ hB,hpos n le_rfl])
  intro i hi hj
  rw [slen _ hA] at hi
  rw [slen _ hB] at hj
  have hx : r a+i<r (a+n) := by omega
  have hy : t b+i<t (b+n) := by omega
  have raw (j : ℕ) (h : j<n) : S.getD (a+j) z=T.getD (b+j) z := by
    have hm : j<(slice S a (a+n)).length := by rw [slen _ ha]; omega
    have he := List.getElem_of_eq hs hm
    simpa [slice,List.getD_eq_getElem?_getD,List.getElem?_eq_getElem (show a+j<S.length by omega),
      List.getElem?_eq_getElem (show b+j<T.length by omega)] using he
  have heq : (expand S r z).getD (r a+i) z = (expand T t z).getD (t b+i) z := by
    by_cases he : ∃ j<n, r (a+j)=r a+i
    · obtain ⟨j,hj',h1⟩ := he
      have h₂ := hpos j hj'.le
      have hm : t b ≤ t (b+j) := ht.monotone (by omega)
      have h2 : t (b+j)=t b+i := by omega
      rw [← h1,← h2,expand_eq _ _ _ hr (by omega),expand_eq _ _ _ ht (by omega)]
      exact raw _ hj'
    · rw [expand_other,expand_other]
      · intro k _ hk
        have hka : b ≤ k := ht.le_iff_le.mp (by omega)
        have hkb : k<b+n := ht.lt_iff_lt.mp (by omega)
        apply he
        refine ⟨k-b,by omega,?_⟩
        have h := hpos (k-b) (by omega)
        rw [show b+(k-b)=k by omega] at h
        have := hr.monotone (show a ≤ a+(k-b) by omega)
        omega
      · intro k _ hk
        have hka : a ≤ k := hr.le_iff_le.mp (by omega)
        have hkb : k<a+n := hr.lt_iff_lt.mp (by omega)
        exact he ⟨k-a,by omega,by rwa [show a+(k-a)=k by omega]⟩
  simpa [slice,List.getD_eq_getElem?_getD,List.getElem?_eq_getElem (hx.trans_le hA),
    List.getElem?_eq_getElem (hy.trans_le hB)] using heq

end ExactPatternStream.Formal84CompletenessProof

namespace ExactPatternStream.Formal84CompletenessProof
open ExactPatternStream

theorem leaves_append (P T : List ParseTree) : leavesOf (P++T)=leavesOf P ++ leavesOf T := by
  simp [leavesOf]

theorem prefix_split {A : Type*} (s : List A) (i j : ℕ) (h : i ≤ j) :
    s.take j=s.take i++slice s i j := by
  unfold slice
  rw [← List.take_add, Nat.add_sub_of_le h]

theorem position_split {α : Type*} (S : List α) (r : ℕ → ℕ) (h : StrictMono r)
    (pad : α) (q : ℕ) (hq : q<S.length) :
    let H:=expand S r pad
    slice H (r q) (r (q+1)) =
      S[q] :: List.replicate (r (q+1)-r q-1) pad := by
  let H := expand S r pad
  have hspan : r q<r (q+1) := h (Nat.lt_succ_self q)
  have hmax : r (q+1) ≤ H.length := by simpa [H,expand] using h.monotone hq
  have hlen : (slice H (r q) (r (q+1))).length = r (q+1)-r q := by simp [slice]; omega
  change slice H (r q) (r (q+1)) = _
  have hlenR : (slice H (r q) (r (q+1))).length=(S[q] :: List.replicate (r (q+1)-r q-1) pad).length := by
    rw [hlen]; simp only [List.length_cons,List.length_replicate]; omega
  apply List.ext_getElem hlenR
  intro i hi _
  rw [hlen] at hi
  have hxi : r q+i<H.length := by omega
  cases i with
  | zero =>
    have he := expand_eq S r pad h hq
    simpa [H,slice,List.getD_eq_getElem?_getD,List.getElem?_eq_getElem (show r q<H.length by omega),
      List.getElem?_eq_getElem hq] using he
  | succ i =>
    have he := expand_other S r pad (r q+(i+1)) (by
      intro k _ hk
      have hl : q<k := h.lt_iff_lt.mp (by omega)
      have hu : k<q+1 := h.lt_iff_lt.mp (by omega)
      omega)
    simpa [slice,List.getD_eq_getElem?_getD,List.getElem?_eq_getElem hxi,H] using he

theorem erase_pad_leaves (i w n : ℕ) :
    erase (leavesOf (List.replicate n (ParseTree.padding i w))) .hash=[] := by
  induction n with
  | zero => rfl
  | succ n ih =>
    simpa [List.replicate_succ,leavesOf,ParseTree.leaves,erase,List.filter_append] using ih

/-- Padding before an original node cannot change any raw letter before it. -/
theorem erased_prefix (S : List ParseTree) (r : ℕ→ℕ) (h : StrictMono r) (hz : r 0=0)
    (i w q : ℕ) (hq : q ≤ S.length) :
    erase (leavesOf ((expand S r (.padding i w)).take (r q))) .hash =
      erase (leavesOf (S.take q)) .hash := by
  induction q with
  | zero => simp [hz]
  | succ q ih =>
    specialize ih (by omega)
    let H := expand S r (.padding i w)
    have hs := position_split S r h (.padding i w) q hq
    rw [prefix_split H (r q) (r (q+1)) (h.monotone (by omega)),hs,
      List.take_succ_eq_append_getElem (by omega : q<S.length)]
    simp only [leaves_append,List.singleton_append]
    change erase (leavesOf (H.take (r q)) ++ (S[q].leaves ++
      leavesOf (List.replicate (r (q+1)-r q-1) (.padding i w)))) .hash = _
    simp only [erase,List.filter_append] at ih ⊢
    rw [ih]
    have hp := erase_pad_leaves i w (r (q+1)-r q-1)
    simp only [erase] at hp
    simp [hp,leavesOf,ParseTree.leaves]

end ExactPatternStream.Formal84CompletenessProof

namespace ExactPatternStream.Formal84CompletenessProof
open ExactPatternStream

theorem flat_length {A B : Type*} (f : A → List B) (xs : List A) (q : ℕ)
    (h : ∀ x ∈ xs, (f x).length = q) : (xs.flatMap f).length = xs.length*q := by
  induction xs with
  | nil => simp
  | cons x xs ih =>
    simp [h x (by simp), ih (fun a ha => h a (by simp [ha])), Nat.add_mul, Nat.add_comm]

theorem flat_take_drop {A B : Type*} (f : A → List B) (xs : List A) (q k : ℕ)
    (h : ∀ x ∈ xs, (f x).length = q) :
    (xs.flatMap f).take (k*q) = (xs.take k).flatMap f ∧
    (xs.flatMap f).drop (k*q) = (xs.drop k).flatMap f := by
  induction xs generalizing k with
  | nil => simp
  | cons x xs ih =>
    cases k with
    | zero => simp
    | succ k =>
      obtain ⟨ht, hd⟩ := ih k (fun a ha => h a (by simp [ha]))
      have hx := h x (by simp)
      simp [Nat.succ_mul, List.take_append, List.drop_append, hx, ht, hd]


/-- An unfinished fingerprint stops within the next real node, or in the unchanged suffix. -/
private theorem next_part (S : List ParseTree) (tail : List Leaf) {q w d : ℕ} (hq : q<S.length)
    (hd : d ≤ w) (hw : ∀ t∈S, t.leaves.length=w) :
    ((leavesOf S++tail).drop (q*w)).take d = S[q].leaves.take d := by
  have hl : q*w ≤ (leavesOf S).length := by
    rw [leavesOf,flat_length _ _ w hw]
    exact Nat.mul_le_mul_right _ hq.le
  have hh := (flat_take_drop ParseTree.leaves S w q hw).2
  rw [List.drop_append, Nat.sub_eq_zero_of_le hl,List.drop_zero,leavesOf,hh,
    ← List.getElem_cons_drop hq,List.flatMap_cons,List.append_assoc]
  apply List.take_append_of_le_length
  rwa [hw _ (List.getElem_mem hq)]

theorem expanded_width (S : List ParseTree) (r : ℕ→ℕ) (i w : ℕ)
    (hw : ∀ t∈S, t.leaves.length=w) : ∀ t∈expand S r (.padding i w), t.leaves.length=w := by
  intro t ht
  obtain ⟨j,_,rfl⟩ := List.mem_map.mp ht
  split
  · rename_i a he
    have ha := List.mem_of_find?_eq_some he
    simp only [List.mem_range] at ha
    simpa [List.getD_eq_getElem?_getD,List.getElem?_eq_getElem ha] using hw _ (List.getElem_mem ha)
  · simp [ParseTree.leaves]

/-- At the mapped boundary, the same next d leaves are visible and the erased prefixes end
at the same raw position. The suffix after the last completed node may have arbitrary length. -/
theorem endpoint_transport (S : List ParseTree) (r : ℕ→ℕ) (hr : StrictMono r) (h0 : r 0=0)
    (tail : List Leaf) (i w q d : ℕ) (hq : q ≤ S.length) (hd : d ≤ w)
    (hw : ∀ t∈S, t.leaves.length=w) :
    let H:=expand S r (.padding i w)
    let X:=leavesOf S++tail
    let Y:=leavesOf H++tail
    (Y.drop (r q*w)).take d = (X.drop (q*w)).take d ∧
    erase (Y.take (r q*w+d)) .hash = erase (X.take (q*w+d)) .hash := by
  let H:=expand S r (.padding i w)
  have hH := expanded_width S r i w hw
  have hlen : H.length=r S.length := by simp [H,expand]
  have he := eq_or_lt_of_le hq
  have hh : ((leavesOf H++tail).drop (r q*w)).take d=((leavesOf S++tail).drop (q*w)).take d := by
    rcases he with rfl|h
    · have lS : (leavesOf S).length=S.length*w := flat_length _ _ _ hw
      have lH : (leavesOf H).length=r S.length*w := (flat_length _ _ _ hH).trans (by rw [hlen])
      rw [← lH,← lS,List.drop_left,List.drop_left]
    · have hq' : r q<H.length := (hr h).trans_eq hlen.symm
      rw [next_part H tail hq' hd hH,next_part S tail h hd hw]
      have hc := expand_eq S r (.padding i w) hr h
      change H.getD (r q) (.padding i w) = S.getD q (.padding i w) at hc
      have hx : H[r q]=S[q] := by
        simpa only [List.getD_eq_getElem?_getD,List.getElem?_eq_getElem h,
          List.getElem?_eq_getElem hq',Option.getD_some] using hc
      rw [hx]
  have pre (G : List ParseTree) (k : ℕ) (hk : k ≤ G.length) (hg : ∀ t∈G,t.leaves.length=w) :
      (leavesOf G++tail).take (k*w)=leavesOf (G.take k) := by
    rw [List.take_append_of_le_length]
    · exact (flat_take_drop _ G w k hg).1
    · change k*w ≤ (G.flatMap ParseTree.leaves).length
      rw [flat_length _ _ _ hg]; exact Nat.mul_le_mul_right w hk
  refine ⟨hh,?_⟩
  change erase ((leavesOf H++tail).take (r q*w+d)) _ = erase ((leavesOf S++tail).take (q*w+d)) _
  rw [List.take_add,List.take_add,hh,pre S q hq hw,pre H (r q) ((hr.monotone hq).trans_eq hlen.symm) hH]
  simpa only [erase,List.filter_append] using congrArg (· ++ erase (((leavesOf S++tail).drop (q*w)).take d) .hash)
    (erased_prefix S r hr h0 i w q hq)

end ExactPatternStream.Formal84CompletenessProof

namespace ExactPatternStream.Formal84CompletenessProof
open ExactPatternStream

def chunks {A B : Type*} (f : List A → B) (S : List A) (g : ℕ) : List B :=
  (List.range (S.length/g)).map fun j => f (slice S (j*g) ((j+1)*g))

private theorem slice_of_slice {A : Type*} (S : List A) (a n i j : ℕ) (hi : i ≤ j) (hj : j ≤ n) :
    slice (slice S a (a+n)) i j=slice S (a+i) (a+j) := by
  simp only [slice,Nat.add_sub_cancel_left,List.drop_take,List.drop_drop,List.take_take]
  congr 1
  omega

private theorem window {A : Type*} (P T : List A) (p t n : ℕ)
    (h : slice P p (p+n)=slice T t (t+n)) (i j : ℕ) (hi : i ≤ j) (hj : j ≤ n) :
    slice P (p+i) (p+j)=slice T (t+i) (t+j) := by
  simpa only [slice_of_slice _ _ _ _ _ hi hj] using congrArg (fun s => slice s i j) h

/-- An aligned copy of the padded pattern suffix yields the same complete parent groups
and the same residual following those groups. -/
theorem groups_and_remainder {A B : Type*} (f : List A → B) (P T : List A) (g k : ℕ)
    (hg : 0<g) (hfirst : g ≤ P.length) (hend : k*g+(P.length-g) ≤ T.length)
    (heq : slice P g P.length=slice T (k*g) (k*g+(P.length-g))) :
    let m:=P.length/g-1
    slice (chunks f P g) 1 (1+m)=slice (chunks f T g) k (k+m) ∧
    slice P ((m+1)*g) P.length=slice T ((k+m)*g) (k*g+(P.length-g)) := by
  let m:=P.length/g-1
  let n:=P.length-g
  have hq : 1 ≤ P.length/g := (Nat.le_div_iff_mul_le hg).mpr (by simpa using hfirst)
  have hp : (m+1)*g ≤ P.length := by dsimp [m]; rw [Nat.sub_add_cancel hq]; exact Nat.div_mul_le_self _ _
  have hp' : m*g ≤ n := by dsimp [n]; rw [Nat.add_mul,one_mul] at hp; omega
  have ht : k+m ≤ T.length/g := (Nat.le_div_iff_mul_le hg).mpr (by rw [Nat.add_mul]; dsimp [n] at hp'; omega)
  have hen : g+n=P.length := by dsimp [n]; omega
  have hs : slice P g (g+n)=slice T (k*g) (k*g+n) := by simpa only [hen] using heq
  have clen (S : List A) : (chunks f S g).length=S.length/g := by simp [chunks]
  have lenP : (slice (chunks f P g) 1 (1+m)).length=m := by simp [slice,clen,m]
  have lenT : (slice (chunks f T g) k (k+m)).length=m := by simp [slice,clen]; omega
  change _ ∧ slice P ((m+1)*g) P.length=slice T ((k+m)*g) (k*g+n)
  constructor
  · apply List.ext_getElem (lenP.trans lenT.symm)
    intro j hj _
    have hjs : j+1 ≤ m := by rw [lenP] at hj; omega
    have e := window P T g (k*g) n hs (j*g) ((j+1)*g)
      (by rw [Nat.add_mul,one_mul]; omega) ((Nat.mul_le_mul_right g hjs).trans hp')
    simp only [slice,List.getElem_take,List.getElem_drop,chunks,List.getElem_map,List.getElem_range]
    apply congrArg f
    convert e using 1 <;> first | rfl | congr 1 <;> ring
  · have e := window P T g (k*g) n hs (m*g) n hp' le_rfl
    rw [hen] at e
    convert e using 1 <;> first | rfl | congr 1 <;> ring

end ExactPatternStream.Formal84CompletenessProof

namespace ExactPatternStream.Formal84CompletenessProof
open ExactPatternStream

theorem chunk_cover {A : Type*} (S : List A) (g : ℕ) :
    (chunks id S g).flatten ++ slice S ((S.length/g)*g) S.length = S := by
  have aux (q : ℕ) : ((List.range q).map (fun j => slice S (j*g) ((j+1)*g))).flatten=S.take (q*g) := by
    induction q with
    | zero => simp
    | succ q ih =>
      rw [List.range_succ,List.map_append,List.flatten_append,ih]
      simp only [List.map_cons,List.map_nil,List.flatten_cons,List.flatten_nil,List.append_nil]
      exact (prefix_split S _ _ (Nat.mul_le_mul_right _ (by omega))).symm
  change ((List.range _).map _).flatten ++ _=_
  simp only [id_eq]
  rw [aux]
  have tail : slice S ((S.length/g)*g) S.length=S.drop ((S.length/g)*g) := List.take_of_length_le (by simp)
  rw [tail,List.take_append_drop]

theorem parent_leaves (F : GroupHash) (i : ℕ) (u v : Label) (c : ℕ) (zs : List (Bool×ParseTree)) :
    (parentNode F i u v c zs).leaves=leavesOf (zs.map Prod.snd) := by
  change ParseTree.leavesChildren zs=_
  induction zs with
  | nil => rfl
  | cons p zs ih => cases p; simp [ParseTree.leavesChildren,leavesOf] at *; exact ih

theorem covered_leaves (F : GroupHash) (i : ℕ) (u v : Label) (c : ℕ) (Z : List (Bool×ParseTree)) :
    let g:=c+2
    leavesOf (chunks (parentNode F i u v c) Z g) ++ leavesOf ((slice Z ((Z.length/g)*g) Z.length).map Prod.snd) =
      leavesOf (Z.map Prod.snd) := by
  let g:=c+2
  let C:=chunks id Z g
  let R:=slice Z ((Z.length/g)*g) Z.length
  have cover : C.flatten++R=Z := chunk_cover Z g
  have he (cs : List (List (Bool×ParseTree))) :
      leavesOf (cs.map (parentNode F i u v c))=leavesOf (cs.flatten.map Prod.snd) := by
    induction cs with
    | nil => rfl
    | cons x xs ih =>
      change (parentNode F i u v c x).leaves ++ leavesOf (xs.map (parentNode F i u v c))=_
      rw [parent_leaves,ih,List.flatten_cons,List.map_append,leaves_append]
  have hmap : chunks (parentNode F i u v c) Z g=C.map (parentNode F i u v c) := by simp [C,chunks,List.map_map]
  change leavesOf (chunks _ Z g) ++ leavesOf (R.map Prod.snd)=_
  rw [hmap,he,← leaves_append,← List.map_append,cover]

theorem grouped_width (F : GroupHash) (i : ℕ) (u v : Label) (c w : ℕ) (Z : List (Bool×ParseTree))
    (hw : ∀ z∈Z, z.2.leaves.length=w) :
    ∀ t∈chunks (parentNode F i u v c) Z (c+2), t.leaves.length=w*(c+2) := by
  intro t ht
  obtain ⟨j,hj,rfl⟩ := List.mem_map.mp ht
  simp only [List.mem_range] at hj
  let g:=c+2
  have he : (j+1)*g ≤ Z.length := (Nat.mul_le_mul_right g hj).trans (Nat.div_mul_le_self _ _)
  let G:=slice Z (j*g) ((j+1)*g)
  have hl : G.length=g := by
    simp only [G,slice,List.length_take,List.length_drop]
    rw [Nat.add_mul,one_mul] at *
    omega
  change (parentNode F i u v c G).leaves.length=_
  rw [parent_leaves,leavesOf,flat_length _ _ w]
  · rw [List.length_map,hl,Nat.mul_comm]
  · intro t hm
    obtain ⟨z,hz,rfl⟩ := List.mem_map.mp hm
    exact hw _ (List.mem_of_mem_drop (List.mem_of_mem_take hz))

end ExactPatternStream.Formal84CompletenessProof

namespace ExactPatternStream.Formal84CompletenessProof
open ExactPatternStream

private theorem trigger_separation {α : Type*} [DecidableEq α]
    {S : List α} {A : List Bool} {u v : α} {c x y : ℕ} (huv : u ≠ v)
    (hx : x ∈ trigOcc S A u c v) (hy : y ∈ trigOcc S A u c v) (hxy : x < y) :
    x + c + 1 ≤ y := by
  simp [trigOcc] at hx hy
  by_contra! h
  obtain ⟨hxl, hxw, _⟩ := hx
  obtain ⟨hyl, hyw, _⟩ := hy
  have h₁ : c < (slice S x (x + c + 1)).length := by simp [slice]; omega
  have he₁ := List.getElem_of_eq hxw h₁
  have hj : x + c - y < c := by omega
  have h₂ : x + c - y < (slice S y (y + c + 1)).length := by simp [slice]; omega
  have he₂ := List.getElem_of_eq hyw h₂
  have hv : S[x + c] = v := by simpa [slice, List.getElem_append] using he₁
  have hu : S[y + (x + c - y)] = u := by simpa [slice, List.getElem_append, hj] using he₂
  have hind : y + (x + c - y) = x + c := by omega
  exact huv (by simpa [hind, hv] using hu.symm)

private theorem slice_len {α : Type*} (S : List α) {p y : ℕ} (hy : y ≤ S.length) :
    (slice S p y).length = y-p := by simp [slice]; omega

private theorem slice_local {α : Type*} (S : List α) {x y p e : ℕ} (hp : x ≤ p)
    (hpe : p ≤ e) (he : e ≤ y) :
    slice (slice S x y) (p-x) (e-x) = slice S p e := by
  simp only [slice, List.drop_take, List.drop_drop, List.take_take]
  rw [show x+(p-x) = p by omega, show min ((e-x)-(p-x)) ((y-x)-(p-x)) = e-p by omega]

private theorem slices_join {α : Type*} (S : List α) {p a e : ℕ} (hp : p ≤ a) (he : a ≤ e) :
    slice S p a ++ slice S a e = slice S p e := by
  unfold slice
  conv_rhs => rw [show e-p = (a-p)+(e-a) by omega, List.take_add, List.drop_drop]
  rw [show p+(a-p) = a by omega]

private theorem take_slice {α : Type*} (S : List α) {p y e : ℕ} (he : y ≤ e) :
    (slice S p e).take (y-p) = slice S p y := by
  simp only [slice, List.take_take]
  congr 1
  omega

private structure Valid {α : Type*} (S : List α) (u v : α) (c p : ℕ) (xs : List ℕ) : Prop where
  sep : xs.Pairwise (fun a b => a+c+1 ≤ b)
  at_pos : ∀ a ∈ xs, p ≤ a ∧ a+c+1 ≤ S.length ∧ slice S a (a+c+1) = List.replicate c u ++ [v]

private theorem valid_tail {α : Type*} {S : List α} {u v : α} {c p a : ℕ} {xs : List ℕ}
    (h : Valid S u v c p (a::xs)) : Valid S u v c (a+c+1) xs :=
  ⟨(List.pairwise_cons.mp h.sep).2, fun z hz =>
    ⟨(List.pairwise_cons.mp h.sep).1 z hz, (h.at_pos z (by simp [hz])).2⟩⟩

private theorem valid_triggers {α : Type*} [DecidableEq α] (S : List α) (A : List Bool)
    (u v : α) (c : ℕ) (hne : u ≠ v) : Valid S u v c 0 (trigOcc S A u c v) := by
  have h : (trigOcc S A u c v).Pairwise (· < ·) := List.pairwise_lt_range.filter _
  refine ⟨h.imp_of_mem (fun hx hy hxy => trigger_separation hne hx hy hxy), ?_⟩
  intro a ha
  simp [trigOcc] at ha
  exact ⟨by omega, by omega, ha.2.1⟩

private def piece {α : Type*} (S : List α) (u v hash : α) (c p a : ℕ) : List α :=
  let X := slice S p a
  X ++ List.replicate c u ++ [v] ++ List.replicate (padCount c X.length) hash

private def marks (n : ℕ) : List Bool := List.replicate (n-1) false ++ [true]

private theorem piece_len {α : Type*} (S : List α) (u v hash : α) (c p a : ℕ) (ha : a ≤ S.length) :
    (piece S u v hash c p a).length = (a-p) + c + 1 + padCount c (a-p) := by
  simp [piece, slice_len S ha]; omega

private theorem marks_len {n : ℕ} (hn : 0 < n) : (marks n).length = n := by simp [marks]; omega

/- Recreate the part of the parse ending at y from just the triggers that finish by y. -/

private theorem loop_lengths {α : Type*} (S : List α) (u v z : α) (c p : ℕ) (xs : List ℕ)
    (hv : Valid S u v c p xs) (hp : p ≤ S.length) :
    let R:=padLoop S u c v z p xs
    R.1.length=S.length-p+padShift c S.length p xs ∧ R.2.length=R.1.length := by
  induction xs generalizing p with
  | nil => simp [padLoop,padShift,slice_len]
  | cons a xs ih =>
    obtain ⟨hpa,he,_⟩ := hv.at_pos a (.head _)
    have hh := ih (a+c+1) (valid_tail hv) he
    let Y:=piece S u v z c p a
    let R:=padLoop S u c v z (a+c+1) xs
    have hy : Y.length=a-p+c+1+padCount c (a-p) := piece_len S u v z c p a (by omega)
    change (Y++R.1).length=_ ∧ (marks Y.length++R.2).length=(Y++R.1).length
    simp only [List.length_append,marks_len (show 0<Y.length by omega),padShift,if_pos he]
    change R.1.length=_ ∧ R.2.length=R.1.length at hh
    omega

theorem pad_sizes {α : Type*} [DecidableEq α] (S : List α) (A : List Bool)
    (u v z : α) (c : ℕ) (hne : u≠v) :
    let R:=pad S A u c v z
    R.1.length=padRho S A u c v S.length ∧ R.2.length=R.1.length+1 := by
  have hh := loop_lengths S u v z c 0 _ (valid_triggers S A u v c hne) (Nat.zero_le _)
  simpa [pad,padRho] using And.intro hh.1 hh.2

private theorem prefix_eq {G : Type*} {a b n j : ℕ} (hj : j≤n)
    (s t : List G) (he : slice s a (a+n)=slice t b (b+n)) :
    slice s a (a+j)=slice t b (b+j) := by
  have h := congrArg (List.take j) he
  simpa [slice,List.take_take,Nat.min_eq_left hj,Nat.min_eq_right hj] using h

theorem relative_rho {α : Type*} [DecidableEq α] (X Y : List α) (A C : List Bool)
    (u v z : α) (c a b n : ℕ) (hne : u≠v) (hc : 0<c) (hzX : z∉X) (hzY : z∉Y)
    (hA : A.length=X.length+1) (hC : C.length=Y.length+1)
    (ha : c+1 ≤ a) (hb : c+1 ≤ b) (haL : a+n ≤ X.length) (hbL : b+n ≤ Y.length)
    (hX : slice X a (a+n)=slice Y b (b+n)) (hB : slice A a (a+n)=slice C b (b+n))
    (hU : slice X (a-c-1) a=List.replicate c u++[v]) (hV : slice Y (b-c-1) b=List.replicate c u++[v])
    (hact : A.getD (a-c-1) false=true) (hact' : C.getD (b-c-1) false=true) :
    ∀ j ≤ n, padRho X A u c v (a+j)-padRho X A u c v a =
      padRho Y C u c v (b+j)-padRho Y C u c v b := by
  intro j hj
  have h := (ExactPatternStream.lemma_4_7 X Y A C u v z c hne hc hzX hzY hA hC
    a (a+j) b (b+j) ha (by omega) (by omega) hb (by omega) (by omega)
    (prefix_eq hj _ _ hX) (prefix_eq hj _ _ hB) hU hV hact hact').1
  have hx := (rho_strict X A u c v).monotone (show a+j ≤ X.length by omega)
  have hy := (rho_strict Y C u c v).monotone (show b+j ≤ Y.length by omega)
  rw [← (pad_sizes X A u v z c hne).1] at hx
  rw [← (pad_sizes Y C u v z c hne).1] at hy
  simpa only [slice_len _ hx,slice_len _ hy] using congrArg List.length h

private theorem shift_at_start (c x : ℕ) (xs : List ℕ) (hx : ∀ z ∈ xs, x ≤ z) :
    padShift c x x xs = 0 := by
  cases xs with
  | nil => rfl
  | cons z zs =>
    have := hx z (by simp)
    simp only [padShift, if_neg (show ¬ z+c+1 ≤ x by omega)]

/- Split just after the chosen active trigger and its padding. The annotation at that
   boundary is true. All padding before it contributes the same additive offset to both ends. -/
private theorem split_at_trigger {α : Type*} (S : List α) (u v hash : α) (c a p y : ℕ)
    (xs : List ℕ) (h : Valid S u v c p xs) (ha : a ∈ xs) (hy : a+c+1 ≤ y) :
    let x := a+c+1
    ∃ (tail : List ℕ) (U : List α) (J : List Bool),
      (∀ z, z ∈ tail ↔ z ∈ xs ∧ x ≤ z) ∧ Valid S u v c x tail ∧
      (padLoop S u c v hash p xs).1 = U ++ (padLoop S u c v hash x tail).1 ∧
      (padLoop S u c v hash p xs).2 = J ++ true :: (padLoop S u c v hash x tail).2 ∧
      U.length = x-p+padShift c x p xs ∧ J.length+1 = U.length ∧
      padShift c y p xs = padShift c x p xs + padShift c y x tail := by
  dsimp only
  induction xs generalizing p with
  | nil => simp at ha
  | cons z zs ih =>
    obtain ⟨hpz, hend, _⟩ := h.at_pos z (by simp)
    let Y := piece S u v hash c p z
    have hlen : Y.length = (z-p)+c+1+padCount c (z-p) := piece_len S u v hash c p z (by omega)
    have hvalid := valid_tail h
    rcases List.mem_cons.mp ha with heq|ha'
    · subst a
      have hzero := shift_at_start c (z+c+1) zs (fun k hk => (hvalid.at_pos k hk).1)
      refine ⟨zs, Y, List.replicate (Y.length-1) false, ?_, hvalid, rfl, ?_, ?_, ?_, ?_⟩
      · intro k
        constructor
        · intro hk
          exact ⟨List.mem_cons_of_mem _ hk, (hvalid.at_pos k hk).1⟩
        · rintro ⟨hk, hle⟩
          rcases List.mem_cons.mp hk with rfl|hk
          · omega
          · exact hk
      · change ((List.replicate (Y.length-1) false ++ [true]) ++ _) = _
        simp [List.append_assoc]
      · simp only [padShift, le_refl, if_true, hzero, Nat.add_zero]; omega
      · simp; omega
      · simp only [padShift, if_pos hy, le_refl, if_true, hzero, Nat.add_zero]
    · have hza : z+c+1 ≤ a := (hvalid.at_pos a ha').1
      obtain ⟨tail,U,J,hm,hv,hu,hj,hlU,hlJ,hshift⟩ := ih (z+c+1) hvalid ha'
      refine ⟨tail, Y++U, marks Y.length ++ J, ?_, hv, ?_, ?_, ?_, ?_, ?_⟩
      · intro k
        rw [hm, List.mem_cons]
        constructor
        · rintro ⟨hk,hle⟩
          exact ⟨Or.inr hk, hle⟩
        · rintro ⟨(rfl|hk),hle⟩
          · omega
          · exact ⟨hk,hle⟩
      · change Y ++ (padLoop S u c v hash (z+c+1) zs).1 = _
        simp only [hu, List.append_assoc]
      · change marks Y.length ++ (padLoop S u c v hash (z+c+1) zs).2 = _
        simp only [hj, List.append_assoc]
      · simp only [List.length_append, padShift, if_pos (show z+c+1 ≤ a+c+1 by omega)]
        omega
      · rw [List.length_append, marks_len (by omega), List.length_append]; omega
      · simp only [padShift, if_pos (show z+c+1 ≤ y by omega), if_pos (show z+c+1 ≤ a+c+1 by omega)]
        omega


private theorem piece_dvd (c x : ℕ) : c+2 ∣ x+c+1+padCount c x := by
  have h := Int.dvd_emod_sub_self (x:=1-(x:ℤ)) (m:=(c:ℤ)+2)
  have hnon := Int.emod_nonneg (1-(x:ℤ)) (show (c:ℤ)+2≠0 by omega)
  have he : (padCount c x:ℤ)= (1-(x:ℤ))%((c:ℤ)+2) := Int.toNat_of_nonneg hnon
  have h' := dvd_add (dvd_refl ((c:ℤ)+2)) h
  have hh : (c:ℤ)+2 ∣ (x:ℤ)+c+1+(padCount c x:ℤ)  := by
    rw [he,show (x:ℤ)+c+1+((1-(x:ℤ))%((c:ℤ)+2)) =
      ((c:ℤ)+2)+(((1-(x:ℤ))%((c:ℤ)+2))-(1-(x:ℤ))) by ring]
    exact h'
  exact_mod_cast hh

private theorem trigger_dvd_aux {α : Type*} (S : List α) (u v : α) (c p a : ℕ)
    (xs : List ℕ) (hv : Valid S u v c p xs) (ha : a∈xs) :
    c+2 ∣ a+c+1-p+padShift c (a+c+1) p xs := by
  induction xs generalizing p with
  | nil => simp at ha
  | cons z zs ih =>
    obtain ⟨hpz,_,_⟩ := hv.at_pos z (.head _)
    have hval := valid_tail hv
    rcases List.mem_cons.mp ha with rfl|hz
    · rw [padShift,if_pos le_rfl,shift_at_start _ _ _ (fun k hk => (hval.at_pos k hk).1)]
      convert piece_dvd c (a-p) using 1 <;> omega
    · have hza := (hval.at_pos a hz).1
      have hi := ih _ hval hz
      rw [padShift,if_pos (by omega)]
      have eqn : a+c+1-p+(padCount c (z-p)+padShift c (a+c+1) (z+c+1) zs) =
          (z-p+c+1+padCount c (z-p)) + (a+c+1-(z+c+1)+padShift c (a+c+1) (z+c+1) zs) := by omega
      rw [eqn]; exact dvd_add (piece_dvd c (z-p)) hi

theorem trigger_boundary {α : Type*} [DecidableEq α] (S : List α) (A : List Bool)
    (u v z : α) (c a : ℕ) (hne : u≠v) (ha : a∈trigOcc S A u c v) :
    let e := padRho S A u c v (a+c+1)
    c+2 ∣ e ∧ (pad S A u c v z).2.getD e false=true := by
  have hv := valid_triggers S A u v c hne
  have hdiv := trigger_dvd_aux S u v c 0 a _ hv ha
  obtain ⟨tail,U,J,_,_,_,hJ,hUlen,hJlen,_⟩ := split_at_trigger S u v z c a 0 (a+c+1) _ hv ha le_rfl
  have hlen : padRho S A u c v (a+c+1)=(false::J).length := by
    simp only [padRho,List.length_cons] ; omega
  refine ⟨by simpa [padRho] using hdiv,?_⟩
  unfold pad
  dsimp only
  rw [hJ,hlen]
  change ((false::J) ++ true::_).getD (false::J).length false=true
  simp [List.getD_eq_getElem?_getD]


private theorem piece_original {α : Type*} (S : List α) (u v z : α) (c p a : ℕ)
    (hp : p≤a) (hend : a+c+1≤S.length) (word : slice S a (a+c+1)=List.replicate c u++[v]) :
    piece S u v z c p a=slice S p (a+c+1)++List.replicate (padCount c (a-p)) z := by
  dsimp only [piece]
  rw [slice_len S (by omega : a≤S.length),←slices_join S hp (show a≤a+c+1 by omega),word]
  simp [List.append_assoc]

private theorem loop_copy {α : Type*} (S : List α) (u v z : α) (c p : ℕ) (xs : List ℕ)
    (hv : Valid S u v c p xs) (k : ℕ) (hp : p≤k) (hk : k<S.length) :
    (padLoop S u c v z p xs).1.getD (k-p+padShift c k p xs) z = S.getD k z := by
  induction xs generalizing p with
  | nil =>
    have hidx : k-p<(slice S p S.length).length := by simp [slice]; omega
    simpa [padLoop,padShift,slice,List.getD_eq_getElem?_getD,List.getElem?_eq_getElem hk,
      show k-p<S.length-p by omega,show p+(k-p)=k by omega]
  | cons a xs ih =>
    obtain ⟨hpa,hen,hw⟩:=hv.at_pos a (by simp)
    let e:=a+c+1
    let Y:=piece S u v z c p a
    let R:= (padLoop S u c v z e xs).1
    have hs : Y=slice S p e++List.replicate (padCount c (a-p)) z := piece_original S u v z c p a hpa hen hw
    have hl : Y.length=e-p+padCount c (a-p) := by rw [hs,List.length_append,slice_len S hen,List.length_replicate]
    change (Y++R).getD (k-p+padShift c k p (a::xs)) z=_
    by_cases hek : e≤k
    · rw [padShift,if_pos hek]
      have hpos : k-p+(padCount c (a-p)+padShift c k e xs)=Y.length+(k-e+padShift c k e xs) := by
        dsimp [e] at *; omega
      rw [hpos]
      simpa [List.getD_eq_getElem?_getD,List.getElem?_append_right] using ih e (valid_tail hv) hek
    · rw [padShift,if_neg hek,Nat.add_zero,hs,List.append_assoc]
      have hi : k-p<(slice S p e).length := by rw [slice_len S hen]; dsimp [e] at *; omega
      simp only [List.getD_eq_getElem?_getD]
      rw [List.getElem?_append_left hi,List.getElem?_eq_getElem hi,List.getElem?_eq_getElem hk]
      simp [slice,show p+(k-p)=k by omega]

private theorem loop_erase {α : Type*} [DecidableEq α] (S : List α) (u v z : α) (c p : ℕ) (xs : List ℕ)
    (hv : Valid S u v c p xs) :
    erase (padLoop S u c v z p xs).1 z=erase (slice S p S.length) z := by
  induction xs generalizing p with
  | nil => rfl
  | cons a xs ih =>
    obtain ⟨hpa,hen,hw⟩:=hv.at_pos a (by simp)
    change erase (piece S u v z c p a++_) z=_
    rw [piece_original S u v z c p a hpa hen hw,←slices_join S (show p≤a+c+1 by omega) hen]
    have hh:=ih (a+c+1) (valid_tail hv)
    simpa [erase,List.filter_append,List.filter_replicate] using congrArg (erase (slice S p (a+c+1)) z ++ ·) hh

theorem copied_symbol {α : Type*} [DecidableEq α] (S : List α) (A : List Bool) (u v z : α)
    (c k : ℕ) (hne : u≠v) (hk : k<S.length) :
    (pad S A u c v z).1.getD (padRho S A u c v k) z=S.getD k z := by
  simpa only [pad,padRho,Nat.sub_zero] using loop_copy S u v z c 0 _ (valid_triggers S A u v c hne) k (Nat.zero_le _) hk

theorem unpad_symbols {α : Type*} [DecidableEq α] (S : List α) (A : List Bool) (u v z : α)
    (c : ℕ) (hne : u≠v) (hz : z∉S) : erase (pad S A u c v z).1 z=S := by
  have hs : erase S z=S := List.filter_eq_self.mpr (fun y hy => by simpa using (show y≠z by rintro rfl; contradiction))
  simpa [pad,slice,hs] using loop_erase S u v z c 0 _ (valid_triggers S A u v c hne)

end ExactPatternStream.Formal84CompletenessProof

namespace ExactPatternStream.Formal84CompletenessProof
open ExactPatternStream

def nodeAnn : ParseTree → Bool
  | .base _ a => a
  | .padding _ _ => false
  | .node _ a _ => a

structure Shape (w : ℕ) (S : List ParseTree) (A : List Bool) (stack : List ParseTree) : Prop where
  annotationSize : A.length=S.length+1
  annotated : ∀ j (hj : j<S.length), A.getD j false=nodeAnn S[j]
  noMarkers : ∀ i, Label.marker i∉labels S
  width : ∀ t∈S, t.leaves.length=w
  remainder : (leavesOf stack).length<w

def paddedNodes (S : List ParseTree) (A : List Bool) (i w : ℕ) (u : Label) (c : ℕ) (v : Label) :=
  expand S (padRho (labels S) A u c v) (.padding i w)
def paddedBits (S : List ParseTree) (A : List Bool) (i : ℕ) (u : Label) (c : ℕ) (v : Label) :=
  (pad (labels S) A u c v (.marker i)).2
def payload (S : List ParseTree) (A : List Bool) (i w : ℕ) (u : Label) (c : ℕ) (v : Label) :=
  (paddedBits S A i u c v).zip (paddedNodes S A i w u c v)
def groupedBits (C : List Bool) (q g : ℕ) := (List.range (q+1)).map (fun j => C.getD (j*g) false)
def tailNodes (Z : List (Bool×ParseTree)) (g : ℕ) :=
  (slice Z ((Z.length/g)*g) Z.length).map Prod.snd

theorem payload_spec (S : List ParseTree) (A : List Bool) (i w : ℕ) (u : Label) (c : ℕ) (v : Label)
    (hne : u≠v) :
    let H:=paddedNodes S A i w u c v
    let C:=paddedBits S A i u c v
    let Z:=payload S A i w u c v
    C.length=H.length+1 ∧ Z.length=H.length ∧ Z.map Prod.snd=H := by
  let H:=paddedNodes S A i w u c v
  let C:=paddedBits S A i u c v
  have hz := pad_sizes (labels S) A u v (.marker i) c hne
  have hh : C.length=H.length+1 := by
    change (pad _ _ _ _ _ _).2.length=(expand S _ _).length+1
    rw [hz.2,hz.1]; simp [expand,labels]
  refine ⟨hh,?_,?_⟩
  · change (C.zip H).length=H.length; simp [hh]
  · change (C.zip H).map Prod.snd=H
    simp [List.map_snd_zip,hh]

theorem groups_shape (F : GroupHash) (i w : ℕ) (u : Label) (c : ℕ) (v : Label)
    (S : List ParseTree) (A : List Bool) (stack : List ParseTree) (hne : u≠v) (h : Shape w S A stack) :
    let G:=padGroup F i w u c v S A
    Shape (w*(c+2)) G.2.2.2.2.1 G.2.2.2.2.2.1 (G.2.2.2.2.2.2++stack) := by
  let H:=paddedNodes S A i w u c v
  let C:=paddedBits S A i u c v
  let Z:=payload S A i w u c v
  let g:=c+2
  let q:=Z.length/g
  let R:=tailNodes Z g
  let par:=parentNode F i u v c
  have hwH : ∀ t∈H, t.leaves.length=w := expanded_width S _ i w h.width
  obtain ⟨hC,hZ,_⟩ := payload_spec S A i w u c v hne
  change C.length=H.length+1 at hC
  change Z.length=H.length at hZ
  have hwZ : ∀ z∈Z, z.2.leaves.length=w := fun z hz => hwH _ (List.of_mem_zip hz).2
  change Shape (w*g) (chunks par Z g) (groupedBits C q g) (R++stack)
  constructor
  · simp [chunks,groupedBits,q]
  · intro j hj
    have hj' : j<q := by simpa [chunks,q] using hj
    have he : (j+1)*g ≤ Z.length := (Nat.mul_le_mul_right g hj').trans (Nat.div_mul_le_self _ _)
    have hg : 0<g := by dsimp [g]; omega
    have hstart : j*g<Z.length := by rw [Nat.add_mul,one_mul] at he; omega
    have hs : (slice Z (j*g) ((j+1)*g)).head?=some Z[j*g] := by
      simp [slice,Nat.add_mul,List.head?_take,List.head?_drop,hg.ne',List.getElem?_eq_getElem hstart]
    have hget : (groupedBits C q g).getD j false=C.getD (j*g) false := by
      simp [groupedBits,List.getD_eq_getElem?_getD,show j<q+1 by omega]
    rw [hget]
    simp only [chunks,List.getElem_map,List.getElem_range,par,parentNode,nodeAnn,hs,Option.map_some,Option.getD_some]
    have hpos : j*g<C.length := by omega
    simp [Z,payload,C,List.getD_eq_getElem?_getD,List.getElem?_eq_getElem hpos]
  · intro j hj
    obtain ⟨t,hh,he⟩ := List.mem_map.mp hj
    obtain ⟨z,_,rfl⟩ := List.mem_map.mp hh
    simp [par,parentNode,ParseTree.label] at he
  · exact grouped_width F i u v c w Z hwZ
  · have hlen : R.length=Z.length%g := by
      simp [R,tailNodes,slice,Nat.mod_eq_sub_div_mul]
    have hwr : (leavesOf R).length=R.length*w := flat_length _ _ _ (by
      intro t ht
      obtain ⟨z,hz,rfl⟩ := List.mem_map.mp ht
      exact hwZ _ (List.mem_of_mem_drop (List.mem_of_mem_take hz)))
    rw [leaves_append,List.length_append,hwr,hlen,Nat.mul_comm w g]
    have hmod := Nat.mod_lt Z.length (show 0<g by dsimp [g]; omega)
    have lim := Nat.mul_le_mul_right w hmod
    rw [Nat.succ_mul] at lim
    have ht := h.remainder
    omega

end ExactPatternStream.Formal84CompletenessProof

namespace ExactPatternStream.Formal84ResidualProof
open ExactPatternStream

/- The group-product and padding estimates below are from the checked proof of Lemma 4.16.
The public statement of that lemma quantifies its constant existentially. Here the residual
probability estimate uses the explicit polynomial bound from that proof. -/
/- A trigger ends in v. A second trigger starting inside it would put u at
   that same position. This is Observation 4.2 in the paper. -/
private theorem trigger_separation {α : Type*} [DecidableEq α]
    {S : List α} {A : List Bool} {u v : α} {c x y : ℕ} (huv : u ≠ v)
    (hx : x ∈ trigOcc S A u c v) (hy : y ∈ trigOcc S A u c v) (hxy : x < y) :
    x + c + 1  ≤  y := by
  simp [trigOcc] at hx hy
  by_contra! h
  obtain ⟨hxl, hxw, _⟩ := hx
  obtain ⟨hyl, hyw, _⟩ := hy
  have h₁ : c < (slice S x (x + c + 1)).length := by simp [slice]; omega
  have he₁ := List.getElem_of_eq hxw h₁
  have hj : x + c - y < c := by omega
  have h₂ : x + c - y < (slice S y (y + c + 1)).length := by simp [slice]; omega
  have he₂ := List.getElem_of_eq hyw h₂
  have hv : S[x + c] = v := by simpa [slice, List.getElem_append] using he₁
  have hu : S[y + (x + c - y)] = u := by simpa [slice, List.getElem_append, hj] using he₂
  have hind : y + (x + c - y) = x + c := by omega
  exact huv (by simpa [hind, hv] using hu.symm)

private theorem padCount_le (c d : ℕ) : padCount c d  ≤  c + 1 := by
  unfold padCount
  have ht := Int.emod_lt_of_pos (1 - (d : ℤ)) (show (0 : ℤ) < c + 2 by omega)
  omega

private theorem shift_le (c n prev : ℕ) (xs : List ℕ)
    (hs : xs.Pairwise (fun a b => a + c + 1  ≤  b))
    (hb : ∀ x ∈ xs, prev  ≤  x ∧ x + c + 1  ≤  n) : padShift c n prev xs  ≤  n - prev := by
  induction xs generalizing prev with
  | nil => simp [padShift]
  | cons x xs ih =>
    obtain ⟨hprev, hn⟩ := hb x (by simp)
    have hrec := ih (x + c + 1) (List.pairwise_cons.mp hs).2
      (fun y hy => ⟨(List.pairwise_cons.mp hs).1 y hy, (hb y (by simp [hy])).2⟩)
    simp [padShift, hn]
    have := padCount_le c (x - prev)
    omega

private theorem padRho_end_le {α : Type*} [DecidableEq α]
    (S : List α) (A : List Bool) (u : α) (c : ℕ) (v : α) (huv : u ≠ v) :
    padRho S A u c v S.length  ≤  2 * S.length := by
  let xs := trigOcc S A u c v
  have hinc : xs.Pairwise (· < ·) := List.pairwise_lt_range.filter _
  have hsep : xs.Pairwise (fun a b => a + c + 1  ≤  b) :=
    hinc.imp_of_mem fun h₁ h₂ hlt => trigger_separation huv h₁ h₂ hlt
  have h := shift_le c S.length 0 xs hsep (by
    intro x hx
    have := (List.mem_filter.mp hx).1
    simp only [List.mem_range] at this
    omega)
  simp only [Nat.sub_zero] at h
  change S.length + padShift c S.length 0 xs  ≤  2 * S.length
  omega

/- Read off the run starting at the second label. Its maximality guarantees
   that the next label differs, so it is a valid trigger. -/
private theorem run_boundary (xs : List Label) (u : Label)
    (h : (xs.takeWhile (· = u)).length < xs.length) :
    xs.getD (xs.takeWhile (· = u)).length default ≠ u := by
  induction xs with
  | nil => simp at h
  | cons a xs ih =>
    by_cases ha : a = u
    · simpa [List.takeWhile_cons, ha, List.getD] using ih (by simpa [List.takeWhile_cons, ha] using h)
    · simp [List.takeWhile_cons, ha, List.getD]

theorem trigger_parameters (ls : List Label) (h₁ : ls.length ≠ 1)
    (hstop : runLength ls (ls.getD 1 default) ≠ ls.length - 1) :
    let u := ls.getD 1 default
    let c := runLength ls u
    1  ≤  c ∧ c + 2  ≤  ls.length ∧ u ≠ ls.getD (c + 1) default := by
  cases ls with
  | nil => simp [runLength] at hstop
  | cons a xs =>
    cases xs with
    | nil => simp at h₁
    | cons u ys =>
      let c := ((u :: ys).takeWhile (· = u)).length
      have hc : c  ≤  (u :: ys).length := (List.takeWhile_sublist ..).length_le
      have hc' : c ≠ (u :: ys).length := by simpa [c, runLength, List.getD] using hstop
      have hc'' : c < (u :: ys).length := by omega
      have hu := run_boundary (u :: ys) u hc''
      change 1  ≤  c ∧ c + 2  ≤  ys.length + 1 + 1 ∧ u ≠ (u :: ys).getD c default
      exact ⟨by simp [c], by simpa using Nat.add_le_add_right hc'' 1, Ne.symm hu⟩

/- The number of parents times the group size is at most the padded length,
   even when the annotation array is shorter than the list of expanded nodes. -/
theorem parent_length (F : GroupHash) (i w : ℕ) (u : Label) (c : ℕ) (v : Label)
    (S : List ParseTree) (A : List Bool) (huv : u ≠ v) :
    (c + 2) * (padGroup F i w u c v S A).2.2.2.2.1.length  ≤  2 * S.length := by
  let r := pad (labels S) A u c v (Label.marker i)
  let ρ := padRho (labels S) A u c v
  let hatS := expand S ρ (ParseTree.padding i w)
  change (c + 2) * ((List.range ((r.2.zip hatS).length / (c + 2))).map _).length  ≤  _
  rw [List.length_map, List.length_range]
  have hzip : (r.2.zip hatS).length  ≤  hatS.length := by simp
  have hlen : hatS.length = ρ S.length := by simp [hatS, expand]
  have hρ := padRho_end_le (labels S) A u c v huv
  simp only [labels, List.length_map] at hρ
  calc
    _  ≤  (r.2.zip hatS).length := Nat.mul_div_le _ _
    _  ≤  hatS.length := hzip
    _ = ρ S.length := hlen
    _  ≤  2 * S.length := hρ

/- If g ≥ 3 and g q  ≤  2 p, then g q³  ≤  p³ since 8  ≤  g².
   This makes the cubic potential telescope without an estimate for h. -/
private theorem cubic_step (g p q : ℕ) (hg : 3  ≤  g) (hgp : g  ≤  p) (hq : g * q  ≤  2 * p) :
    g * (max 1 q) ^ 3  ≤  (max 1 p) ^ 3 := by
  have hm : g * max 1 q  ≤  2 * max 1 p := by
    rcases le_total q 1 with h|h
    · rw [max_eq_left h, Nat.mul_one]; omega
    · rw [max_eq_right h]; omega
  have hc := Nat.pow_le_pow_left hm 3
  have hg₂ : 8  ≤  g ^ 2 := by nlinarith [Nat.mul_le_mul hg hg]
  apply Nat.le_of_mul_le_mul_left (c := g ^ 2) _ (by positivity)
  calc
    g ^ 2 * (g * max 1 q ^ 3) = (g * max 1 q) ^ 3 := by ring
    _  ≤  (2 * max 1 p) ^ 3 := hc
    _ = 8 * max 1 p ^ 3 := by ring
    _  ≤  g ^ 2 * max 1 p ^ 3 := Nat.mul_le_mul_right _ hg₂

private def groupProduct (B : List Level) : ℕ :=
  ∏ j ∈ Finset.range (topIndex B), ((lvl B j).c + 2)

private theorem groupProduct_single (l : Level) : groupProduct [l] = 1 := by
  simp [groupProduct, topIndex]

private theorem groupProduct_cons (l : Level) (B : List Level) (h : B ≠ []) :
    groupProduct (l :: B) = (l.c + 2) * groupProduct B := by
  cases B with
  | nil => contradiction
  | cons b bs =>
    simp only [groupProduct, topIndex, List.length_cons, Nat.add_one_sub_one]
    rw [Finset.prod_range_succ']
    simp [lvl, List.getD, mul_comm]

theorem buildFrom_ne_nil (F : GroupHash) (fuel i w : ℕ) (P : List ParseTree)
    (AP : List Bool) (T : List ParseTree) (AT : List Bool) (RP RT sP sT : List ParseTree) :
    buildFrom F fuel i w P AP T AT RP RT sP sT ≠ [] := by
  cases fuel with
  | zero => simp [buildFrom]
  | succ fuel => simp only [buildFrom]; split_ifs <;> exact List.cons_ne_nil _ _

private theorem groupProduct_bound (F : GroupHash) (fuel i w : ℕ) (P : List ParseTree)
    (AP : List Bool) (T : List ParseTree) (AT : List Bool) (RP RT sP sT : List ParseTree) :
    groupProduct (buildFrom F fuel i w P AP T AT RP RT sP sT)  ≤  (max 1 P.length) ^ 3 := by
  induction fuel generalizing i w P AP T AT RP RT sP sT with
  | zero => simp only [buildFrom, groupProduct_single]; apply Nat.one_le_pow; omega
  | succ fuel ih =>
    rw [buildFrom]
    dsimp only
    split
    · rw [groupProduct_single]; apply Nat.one_le_pow; omega
    rename_i h₁
    split
    · rw [groupProduct_single]; apply Nat.one_le_pow; omega
    rename_i h₂
    rw [groupProduct_cons _ _ (by apply buildFrom_ne_nil)]
    obtain ⟨hc, hgp, huv⟩ := trigger_parameters (labels P) h₁ h₂
    simp only [labels, List.length_map] at hgp
    apply le_trans (Nat.mul_le_mul_left _ (ih ..))
    apply cubic_step _ _ _ (Nat.add_le_add_right hc 2) hgp
    exact parent_length _ _ _ _ _ _ _ _ huv


theorem group_sizes_product (F : GroupHash) (P T : List ℕ) :
    let B := build F P T
    (∏ i ∈ Finset.range (topIndex B), ((lvl B i).c+2)) ≤ (P.length+1)^3 := by
  have hb := groupProduct_bound F (P.length+2) 0 1
    (.base Leaf.guard false :: P.map (fun a => ParseTree.base (.sym a) true))
    (false :: List.replicate (P.length+1) true) (T.map (fun a => ParseTree.base (.sym a) true))
    (List.replicate (T.length+1) true) [] [] [] []
  simpa [groupProduct,build,Nat.max_eq_right] using hb

theorem height_pow (F : GroupHash) (P T : List ℕ) :
    2 ^ topIndex (build F P T)  ≤  (P.length+1)^3 := by
  let B := build F P T
  have lo : 2^topIndex B  ≤  groupProduct B := by
    calc
      _ = ∏ _i ∈ Finset.range (topIndex B), (2:ℕ) := by simp
      _  ≤  _ := Finset.prod_le_prod' (fun i _ => show 2 ≤ (lvl B i).c+2 by omega)
  have hb := groupProduct_bound F (P.length+2) 0 1
    (.base Leaf.guard false :: P.map (fun a => ParseTree.base (.sym a) true))
    (false :: List.replicate (P.length+1) true) (T.map (fun a => ParseTree.base (.sym a) true))
    (List.replicate (T.length+1) true) [] [] [] []
  exact lo.trans (by simpa [B,build,Nat.max_eq_right] using hb)

private theorem text_nodes_aux (F : GroupHash) (fuel i w : ℕ) (P : List ParseTree) (AP : List Bool)
    (T : List ParseTree) (AT : List Bool) (RP RT sP sT : List ParseTree) :
    ∀ j, let B := buildFrom F fuel i w P AP T AT RP RT sP sT
      j<B.length → (lvl B j).T.length ≤ T.length := by
  intro j
  dsimp only
  induction fuel generalizing j i w P AP T AT RP RT sP sT with
  | zero =>
    intro hj
    have hj' : j=0 := by simpa [buildFrom] using hj
    subst j
    exact le_rfl
  | succ f ih =>
    rw [buildFrom]
    dsimp only
    split_ifs with h₁ h₂
    · intro hj
      have he : j=0 := by simpa using hj
      subst j
      exact le_rfl
    · intro hj
      have he : j=0 := by simpa using hj
      subst j
      exact le_rfl
    · cases j with
      | zero => intro; exact le_rfl
      | succ j =>
        intro h
        simp only [List.length_cons,Nat.add_lt_add_iff_right] at h
        have hh := ih _ _ _ _ _ _ _ _ _ _ j h
        apply hh.trans
        obtain ⟨_,_,huv⟩ := trigger_parameters (labels P) h₁ h₂
        have hh' := parent_length F i w _ (runLength (labels P) ((labels P).getD 1 default)) _ T AT huv
        nlinarith

theorem text_nodes (F : GroupHash) (P T : List ℕ) :
    let B := build F P T
    (lvl B (topIndex B)).T.length  ≤  T.length := by
  let B := build F P T
  have hB : B ≠ [] := by dsimp [B,build]; apply buildFrom_ne_nil
  have h : topIndex B<B.length := by
    have := List.length_pos_iff.mpr hB
    dsimp [topIndex]; omega
  simpa [B,build] using text_nodes_aux F (P.length+2) 0 1
    (.base Leaf.guard false :: P.map (fun a => ParseTree.base (.sym a) true))
    (false :: List.replicate (P.length+1) true) (T.map (fun a => ParseTree.base (.sym a) true))
    (List.replicate (T.length+1) true) [] [] [] [] (topIndex B) h

end ExactPatternStream.Formal84ResidualProof

namespace ExactPatternStream.Formal84CompletenessProof
open ExactPatternStream

private theorem run_prefix (s : List Label) (u : Label) :
    s.take (s.takeWhile (· = u)).length=List.replicate (s.takeWhile (· = u)).length u := by
  induction s with
  | nil => rfl
  | cons a s ih =>
    by_cases he : a=u
    · subst a; simp [List.takeWhile_cons,List.replicate_succ,ih]
    · simp [List.takeWhile_cons,he]

theorem run_word (s : List Label) (u : Label) (c : ℕ) (hc : runLength s u=c) (hv : c+2 ≤ s.length) :
    slice s 1 (c+2)=List.replicate c u++[s.getD (c+1) default] := by
  let X:=s.drop 1
  have hp := run_prefix X u
  have hx : (X.takeWhile (·=u)).length=c := hc
  rw [hx] at hp
  have h : c<X.length := by simp [X]; omega
  change X.take (c+2-1)=_
  rw [show c+2-1=c+1 by omega,List.take_succ_eq_append_getElem h,hp]
  simp [X,List.getD_eq_getElem?_getD,List.getElem?_eq_getElem (show c+1<s.length by omega),Nat.add_comm]

theorem first_trigger_image (S : List Label) (A : List Bool) (u v : Label) (c : ℕ)
    (ha : 1∈trigOcc S A u c v) (h0 : A.getD 0 false=false) :
    padRho S A u c v (c+2)=c+2 := by
  let U:=trigOcc S A u c v
  have hsort : U.Pairwise (·<·) := List.pairwise_lt_range.filter _
  have hzero : 0∉U := by
    intro hz
    have h := (of_decide_eq_true (List.mem_filter.mp hz).2).2
    change A.getD 0 false=true at h
    rw [h0] at h
    contradiction
  change 1∈U at ha
  unfold padRho
  change c+2+padShift c (c+2) 0 U=_
  cases he : U with
  | nil => rw [he] at ha; simp at ha
  | cons x xs =>
    rw [he] at ha hsort hzero
    have h1 : x=1 := by
      rcases List.mem_cons.mp ha with h|h
      · omega
      · have := (List.pairwise_cons.mp hsort).1 _ h
        have hx : x≠0 := by rintro rfl; exact hzero (.head _)
        omega
    subst x
    have hb : ∀ z∈xs, 1<z := (List.pairwise_cons.mp hsort).1
    have hz : padShift c (c+2) (1+c+1) xs=0 := by
      cases xs with
      | nil => rfl
      | cons y ys =>
        have hy := hb y (.head _)
        simp [padShift,show ¬y+c+1 ≤ c+2 by omega]
    simp [padShift,show 1+c+1 ≤ c+2 by omega,hz,padCount]

theorem trigger_of_match (P T : List Label) (A C : List Bool) (u v : Label) (c x : ℕ)
    (hword : slice P 1 (c+2)=List.replicate c u++[v]) (hg : c+2 ≤ P.length)
    (ha : A.getD 1 false=true) (ht : C.getD x false=true)
    (hx : x+(P.length-1) ≤ T.length)
    (he : slice P 1 P.length=slice T x (x+(P.length-1))) :
    1∈trigOcc P A u c v ∧ x∈trigOcc T C u c v := by
  have h := congrArg (List.take (c+1)) he
  have hp : c+1 ≤ P.length-1 := by omega
  have hh : slice T x (x+c+1)=slice P 1 (c+2) := by
    simpa [slice,List.take_take,Nat.min_eq_left hp,Nat.min_eq_right hp,Nat.add_assoc] using h.symm
  simp only [trigOcc,List.mem_filter,List.mem_range,decide_eq_true_eq]
  refine ⟨⟨by omega,?_,ha⟩,⟨by omega,hh.trans hword,ht⟩⟩
  simpa [show 1+c+1=c+2 by omega] using hword

end ExactPatternStream.Formal84CompletenessProof

namespace ExactPatternStream.Formal84SoundProof
open ExactPatternStream Formal84CompletenessProof Formal84ResidualProof

theorem pattern_boundary (F : GroupHash) (i w : ℕ) (P : List ParseTree) (A : List Bool)
    (h0 : A.getD 0 false=false) (h1 : A.getD 1 false=true)
    (hl : (labels P).length ≠ 1)
    (hs : runLength (labels P) ((labels P).getD 1 default) ≠ (labels P).length-1) :
    let u:=(labels P).getD 1 default
    let c:=runLength (labels P) u
    let v:=(labels P).getD (c+1) default
    let G:=padGroup F i w u c v P A
    u≠v ∧ c+2≤P.length ∧ padRho (labels P) A u c v (c+2)=c+2 ∧
      G.2.2.2.2.2.1.getD 0 false=false ∧ G.2.2.2.2.2.1.getD 1 false=true := by
  let ls:=labels P
  let u:=ls.getD 1 default
  let c:=runLength ls u
  let v:=ls.getD (c+1) default
  let g:=c+2
  let p:=padGroup F i w u c v P A
  let Z:=payload P A i w u c v
  let D:=paddedBits P A i u c v
  obtain ⟨hc,hg,huv⟩ := trigger_parameters ls hl hs
  change 1 ≤ c at hc
  change g ≤ ls.length at hg
  change u≠v at huv
  have hgs : c+2 ≤ P.length := by simpa [ls,labels,g] using hg
  have hword : slice ls 1 g=List.replicate c u++[v] := run_word ls u c rfl hg
  have htP : 1∈trigOcc ls A u c v := by
    simp only [trigOcc,List.mem_filter,List.mem_range,decide_eq_true_eq]
    exact ⟨by dsimp [g] at hg; omega,by simpa [show 1+c+1=g by dsimp [g]; omega] using hword,h1⟩
  have hstart := first_trigger_image ls A u v c htP h0
  have hactive := (trigger_boundary ls A u v (.marker i) c 1 huv htP).2
  rw [show 1+c+1=c+2 by omega,hstart] at hactive
  have bits : D.getD g false=true := hactive
  have hz : g ≤ Z.length := by
    have hEnd := (payload_spec P A i w u c v huv).2.1
    have hh := (rho_strict ls A u c v).monotone hg
    change padRho ls A u c v g  ≤  padRho ls A u c v ls.length at hh
    rw [hstart] at hh
    simpa [Z,payload,paddedNodes,expand,ls,labels] using hh.trans_eq
      (by simpa [paddedNodes,expand,ls,labels] using hEnd.symm :
        padRho ls A u c v ls.length=(payload P A i w u c v).length)
  have hQ : 1 ≤ Z.length/g := (Nat.le_div_iff_mul_le (show 0<g by dsimp [g]; omega)).mpr (by simpa using hz)
  have hzero : p.2.2.2.2.2.1.getD 0 false=false := by
    change (groupedBits D (Z.length/g) g).getD 0 false=false
    simp [groupedBits,D,paddedBits,pad,List.getD]
  have hone : p.2.2.2.2.2.1.getD 1 false=true := by
    change (groupedBits D (Z.length/g) g).getD 1 false=true
    simpa [groupedBits,List.getD_eq_getElem?_getD,show 1<Z.length/g+1 by omega] using bits
  exact ⟨huv,hgs,hstart,hzero,hone⟩

end ExactPatternStream.Formal84SoundProof

namespace ExactPatternStream.Formal84SoundProof
open ExactPatternStream Formal84CompletenessProof Formal84ResidualProof

structure Core (D : Level) (w : ℕ) (P T : List ParseTree) (A C : List Bool) (sP sT : List ParseTree) : Prop where
  pat : D.P=P
  txt : D.T=T
  pbits : D.AP=A
  tbits : D.AT=C
  pstack : D.stackP=sP
  tstack : D.stackT=sT
  width : D.w=w

private theorem core_first (F : GroupHash) (fuel i w : ℕ) (P T : List ParseTree) (A C : List Bool)
    (RP RT sP sT : List ParseTree) : Core (lvl (buildFrom F fuel i w P A T C RP RT sP sT) 0) w P T A C sP sT := by
  cases fuel with
  | zero => constructor <;> rfl
  | succ f => rw [buildFrom]; dsimp only; split_ifs <;> constructor <;> rfl

structure Adjacent (F : GroupHash) (L D : Level) : Prop where
  distinct : L.u≠L.v
  span : L.g≤L.P.length
  word : slice (labels L.P) 1 L.g=List.replicate L.c L.u++[L.v]
  first : padRho (labels L.P) L.AP L.u L.c L.v L.g=L.g
  rho : L.rhoT=padRho (labels L.T) L.AT L.u L.c L.v
  ppadding : L.hatP=(pad (labels L.P) L.AP L.u L.c L.v (.marker L.i)).1
  tpadding : L.hatT=(pad (labels L.T) L.AT L.u L.c L.v (.marker L.i)).1
  pnodes : L.hatPt=paddedNodes L.P L.AP L.i L.w L.u L.c L.v
  tnodes : L.hatTt=paddedNodes L.T L.AT L.i L.w L.u L.c L.v
  next : let p:=padGroup F L.i L.w L.u L.c L.v L.P L.AP
         let t:=padGroup F L.i L.w L.u L.c L.v L.T L.AT
         Core D (L.w*L.g) p.2.2.2.2.1 t.2.2.2.2.1 p.2.2.2.2.2.1 t.2.2.2.2.2.1
           (p.2.2.2.2.2.2++L.stackP) (t.2.2.2.2.2.2++L.stackT)

private theorem adjacent_tail_index {L : Level} {B : List Level} {j : ℕ} (hj : j+1<topIndex (L::B)) : j<topIndex B := by
  simp [topIndex] at *; omega

private theorem all_pairs (F : GroupHash) (fuel i w : ℕ) (P T : List ParseTree) (A C : List Bool)
    (RP RT sP sT : List ParseTree) (h0 : A.getD 0 false=false) (h1 : A.getD 1 false=true) :
    let B:=buildFrom F fuel i w P A T C RP RT sP sT
    ∀ j<topIndex B, Adjacent F (lvl B j) (lvl B (j+1)) := by
  dsimp only
  induction fuel generalizing i w P T A C RP RT sP sT with
  | zero => simp [buildFrom,topIndex]
  | succ fuel ih =>
    rw [buildFrom]; dsimp only
    split_ifs with hl hs
    · simp [topIndex]
    · simp [topIndex]
    · obtain ⟨hne,hg,hr,hz,ho⟩:=pattern_boundary F i w P A h0 h1 hl hs
      intro j hj; cases j with
      | zero =>
        refine ⟨hne,hg,?_,hr,rfl,rfl,rfl,rfl,rfl,?_⟩
        · let u:=(labels P).getD 1 default
          let c:=runLength (labels P) u
          exact run_word (labels P) u c rfl (show c+2≤(labels P).length by rw [show (labels P).length=P.length by simp [labels]]; exact hg)
        · apply core_first
      | succ j => exact ih _ _ _ _ _ _ _ _ _ _ hz ho j (adjacent_tail_index hj)

theorem adjacent (F : GroupHash) (P T : List ℕ) (j : ℕ) (hj : j<topIndex (build F P T)) :
    Adjacent F (lvl (build F P T) j) (lvl (build F P T) (j+1)) :=
  all_pairs F (P.length+2) 0 1 _ _ _ _ [] [] [] [] rfl (by simp [List.getD]) j hj

end ExactPatternStream.Formal84SoundProof

namespace ExactPatternStream.Formal84SoundProof
open ExactPatternStream Formal84CompletenessProof

private theorem marked_count {A : Type*} (S : List A) (u v z : A) (c p : ℕ) (U : List ℕ) :
    ((padLoop S u c v z p U).2).count true=U.length := by
  induction U generalizing p with
  | nil => simp [padLoop,List.count_replicate]
  | cons x xs ih => simp [padLoop,List.count_replicate,List.count_append,ih,Nat.add_comm]

private theorem card_marks (bs : List Bool) :
    ((Finset.range bs.length).filter (fun j => bs.getD j false=true)).card=bs.count true := by
  induction bs with
  | nil => simp
  | cons x xs ih =>
    simp only [Finset.card_filter,List.length_cons,Finset.sum_range_succ'] at *
    simp only [List.getD_cons_succ,List.getD_cons_zero,ih]
    cases x <;> simp [List.count_cons,Nat.add_comm]

theorem inverse_trigger {A : Type*} [DecidableEq A] (S : List A) (C : List Bool) (u v z : A)
    (c y : ℕ) (hne : u≠v) (h : (pad S C u c v z).2.getD y false=true) :
    ∃ x∈trigOcc S C u c v, padRho S C u c v (x+c+1)=y := by
  classical
  let r:=padRho S C u c v
  let e (x : ℕ) := r (x+c+1)
  let U:=trigOcc S C u c v
  let bits:=(pad S C u c v z).2
  let M:=(Finset.range bits.length).filter (fun j => bits.getD j false=true)
  have in_range {j : ℕ} (hj : bits.getD j false=true) : j<bits.length := by
    by_contra! hge
    simp [List.getD_eq_getElem?_getD,List.getElem?_eq_none hge] at hj
  have subset : U.toFinset.image e ⊆ M := by
    intro j hj
    obtain ⟨x,hx,rfl⟩:=Finset.mem_image.mp hj
    have hh:= (trigger_boundary S C u v z c x hne (List.mem_toFinset.mp hx)).2
    exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (in_range hh),hh⟩
  have inj : Function.Injective e := fun _ _ hh => by
    have hh':= (rho_strict S C u c v).injective hh
    omega
  have hc : M.card=U.length := by
    rw [show M.card=bits.count true from card_marks bits]
    simpa [bits,pad,U,List.count_cons] using marked_count S u v z c 0 U
  have hu : U.Nodup := List.nodup_range.filter _
  have eqn : U.toFinset.image e=M := Finset.eq_of_subset_of_card_le subset (by
    rw [Finset.card_image_of_injective _ inj,List.toFinset_card_of_nodup hu,hc])
  have hm : y∈M := Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (in_range h),h⟩
  rw [←eqn] at hm
  obtain ⟨x,hx,he⟩:=Finset.mem_image.mp hm
  exact ⟨x,List.mem_toFinset.mp hx,he⟩

end ExactPatternStream.Formal84SoundProof

namespace ExactPatternStream.Formal84SoundProof
open ExactPatternStream Formal84CompletenessProof

def pforest (L : Level) := paddedNodes L.P L.AP L.i L.w L.u L.c L.v
def tforest (L : Level) := paddedNodes L.T L.AT L.i L.w L.u L.c L.v
def pcut (L : Level) := (pforest L).length/L.g*L.g
def rightPart (L : Level) := slice (pforest L) (pcut L) (pforest L).length
def txtImage (L : Level) := padRho (labels L.T) L.AT L.u L.c L.v

structure ParentFacts (L D : Level) : Prop where
  plen : D.P.length=(pforest L).length/L.g
  tlen : D.T.length=(tforest L).length/L.g
  width : D.w=L.w*L.g
  remainder : D.Res=leavesOf (rightPart L)++L.Res
  text : D.Tbar=leavesOf (tforest L)++leavesOf L.stackT
  bits : D.AT=groupedBits (paddedBits L.T L.AT L.i L.u L.c L.v) ((tforest L).length/L.g) L.g

theorem parent_facts (F : GroupHash) (L D : Level) (h : Adjacent F L D) : ParentFacts L D := by
  let Z:=payload L.P L.AP L.i L.w L.u L.c L.v
  let W:=payload L.T L.AT L.i L.w L.u L.c L.v
  let f:=parentNode F L.i L.u L.v L.c
  obtain ⟨_,hlenZ,hz⟩:=payload_spec L.P L.AP L.i L.w L.u L.c L.v h.distinct
  obtain ⟨_,hlenW,hw⟩:=payload_spec L.T L.AT L.i L.w L.u L.c L.v h.distinct
  change Z.length=(pforest L).length at hlenZ
  change W.length=(tforest L).length at hlenW
  change Z.map Prod.snd=pforest L at hz
  change W.map Prod.snd=tforest L at hw
  obtain ⟨hp,ht,hA,hC,hsp,hst,hwidth⟩:=h.next
  change D.P=chunks f Z L.g at hp
  change D.T=chunks f W L.g at ht
  change D.stackP=tailNodes Z L.g++L.stackP at hsp
  change D.stackT=tailNodes W L.g++L.stackT at hst
  have tail : tailNodes Z L.g=rightPart L := by simp [rightPart,pcut,←hz,tailNodes,slice]
  have cover:=covered_leaves F L.i L.u L.v L.c W
  change leavesOf (chunks f W L.g)++leavesOf (tailNodes W L.g)=leavesOf (W.map Prod.snd) at cover
  rw [hw] at cover
  constructor
  · rw [hp]; simp [chunks,hlenZ]
  · rw [ht]; simp [chunks,hlenW]
  · exact hwidth
  · simp only [Level.Res,hsp,tail,leaves_append]
  · simp only [Level.Tbar,ht,hst,leaves_append,←List.append_assoc,cover]
  · change D.AT=groupedBits _ (W.length/L.g) L.g at hC
    rwa [hlenW] at hC

theorem preimage (F : GroupHash) (L D : Level) (h : Adjacent F L D) (y : ℕ) (hy : y∈D.Ai) :
    ∃ x∈L.UT, L.jump x=y := by
  have facts:=parent_facts F L D h
  obtain ⟨hmax,hact⟩:=hy
  rw [facts.tlen] at hmax
  rw [facts.bits] at hact
  have a : (paddedBits L.T L.AT L.i L.u L.c L.v).getD (y*L.g) false=true := by
    simpa [groupedBits,List.getD_eq_getElem?_getD,show y<(tforest L).length/L.g+1 by omega] using hact
  obtain ⟨x,hx,he⟩:=inverse_trigger (labels L.T) L.AT L.u L.v (.marker L.i) L.c (y*L.g) h.distinct a
  refine ⟨x,hx,?_⟩
  change L.rhoT (x+L.c+1)/L.g=y
  rw [h.rho,he,Nat.mul_div_cancel _ (show 0<L.g by unfold Level.g; omega)]

theorem preimage_coordinate (F : GroupHash) (L D : Level) (h : Adjacent F L D) {x y : ℕ}
    (hx : x∈L.UT) (hy : L.jump x=y) : txtImage L (x+L.c+1)=y*L.g := by
  have hd:=(trigger_boundary (labels L.T) L.AT L.u L.v (.marker L.i) L.c x h.distinct hx).1
  change L.rhoT (x+L.c+1)/L.g=y at hy
  rw [h.rho] at hy
  rw [←hy]; exact (Nat.div_mul_cancel hd).symm

end ExactPatternStream.Formal84SoundProof

namespace ExactPatternStream.Formal84SoundProof
open ExactPatternStream Formal84CompletenessProof

private theorem card_other {A : Type*} [DecidableEq A] (W : List A) (z : A) :
    ((Finset.range W.length).filter (fun j => W.getD j z≠z)).card=(erase W z).length := by
  induction W with
  | nil => simp [erase]
  | cons a xs ih =>
    simp only [Finset.card_filter,List.length_cons,Finset.sum_range_succ'] at *
    simp only [List.getD_cons_succ,List.getD_cons_zero,ih]
    by_cases ha : a=z <;> simp [erase,List.filter_cons,ha,Nat.add_comm]

theorem pad_support {A : Type*} [DecidableEq A] (S : List A) (C : List Bool) (u v z : A)
    (c : ℕ) (hne : u≠v) (hz : z∉S) (j : ℕ)
    (hval : (pad S C u c v z).1.getD j z≠z) :
    ∃ k<S.length, padRho S C u c v k=j := by
  classical
  let r:=padRho S C u c v
  let W:=(pad S C u c v z).1
  let M:=(Finset.range W.length).filter (fun i => W.getD i z≠z)
  have hr : StrictMono r := rho_strict ..
  have len : W.length=r S.length := (pad_sizes S C u v z c hne).1
  have hsub : (Finset.range S.length).image r⊆M := by
    intro y hy
    obtain ⟨k,hk,rfl⟩ := Finset.mem_image.mp hy
    have he:=Finset.mem_range.mp hk
    refine Finset.mem_filter.mpr ⟨Finset.mem_range.mpr ((hr he).trans_eq len.symm),?_⟩
    have e:=copied_symbol S C u v z c k hne he
    change W.getD (r k) z=S.getD k z at e
    rw [e]; simpa [List.getD_eq_getElem?_getD,List.getElem?_eq_getElem he] using
      (show S[k]≠z by rintro eqn; exact hz (eqn ▸ List.getElem_mem he))
  have hcard : M.card=S.length := (card_other W z).trans (congrArg List.length (unpad_symbols S C u v z c hne hz))
  have he := Finset.eq_of_subset_of_card_le hsub (by rw [hcard,Finset.card_image_of_injective _ hr.injective,Finset.card_range])
  have hj : j<W.length := by
    by_contra! h
    change W.getD j z≠z at hval
    simp [List.getD_eq_getElem?_getD,List.getElem?_eq_none h] at hval
  have hm : j∈M := Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hj,hval⟩
  rw [←he] at hm
  obtain ⟨k,hk,eqn⟩:=Finset.mem_image.mp hm
  exact ⟨k,Finset.mem_range.mp hk,eqn⟩

theorem padded_labels (S : List ParseTree) (C : List Bool) (u v : Label) (c i w : ℕ)
    (hne : u≠v) (hz : Label.marker i∉labels S) :
    labels (paddedNodes S C i w u c v)=(pad (labels S) C u c v (.marker i)).1 := by
  let r:=padRho (labels S) C u c v
  let H:=paddedNodes S C i w u c v
  let W:=(pad (labels S) C u c v (.marker i)).1
  have hr : StrictMono r := rho_strict ..
  have lh : H.length=r S.length := by simp [H,paddedNodes,expand,r]
  have lw : W.length=r S.length := by simpa [labels,r,W] using (pad_sizes (labels S) C u v (.marker i) c hne).1
  change labels H=W
  apply List.ext_getElem (by simp [labels,lh,lw])
  intro j hj hy
  have hj' : j<H.length := by simpa [labels] using hj
  by_cases hit : ∃ k<S.length, r k=j
  · obtain ⟨k,hk,rfl⟩:=hit
    have hsym:=copied_symbol (labels S) C u v (.marker i) c k hne (by simpa [labels] using hk)
    have htree:=expand_eq S r (.padding i w) hr hk
    change H.getD (r k) (.padding i w)=S.getD k (.padding i w) at htree
    change W.getD (r k) (.marker i)=(labels S).getD k (.marker i) at hsym
    simp only [List.getD_eq_getElem?_getD,List.getElem?_eq_getElem hj',List.getElem?_eq_getElem hk,
      Option.getD_some] at htree
    simpa [labels,List.getD_eq_getElem?_getD,List.getElem?_eq_getElem hy,
      List.getElem?_eq_getElem hk,htree] using hsym.symm
  · have other:=expand_other S r (.padding i w) j (fun k hk eqn => hit ⟨k,hk,eqn⟩)
    change H.getD j (.padding i w)=.padding i w at other
    have hsym : W.getD j (.marker i)=.marker i := by
      by_contra hn
      obtain ⟨k,hk,he⟩:=pad_support (labels S) C u v (.marker i) c hne hz j hn
      exact hit ⟨k,by simpa [labels] using hk,he⟩
    simp only [List.getD_eq_getElem?_getD,List.getElem?_eq_getElem hj',Option.getD_some] at other
    simpa [labels,other,ParseTree.label,List.getD_eq_getElem?_getD,List.getElem?_eq_getElem hy] using hsym.symm

end ExactPatternStream.Formal84SoundProof

namespace ExactPatternStream.Formal84SoundProof
open ExactPatternStream Formal84CompletenessProof

private theorem count_lt (c d : ℕ) : padCount c d < c+2 := by
  have h:=Int.emod_lt_of_pos (1-(d:ℤ)) (show (0:ℤ)<c+2 by omega)
  unfold padCount; omega

private theorem increment (c j p : ℕ) (xs : List ℕ) (hs : xs.Pairwise (·<·)) :
    let s:=padShift c j p xs
    let t:=padShift c (j+1) p xs
    t ≤ s+(c+1) ∧ (s<t → ∃ a∈xs, a+c+1=j+1) := by
  dsimp only
  induction xs generalizing p with
  | nil => simp [padShift]
  | cons x xs ih =>
    obtain ⟨hf,ho⟩:=List.pairwise_cons.mp hs
    by_cases h : x+c+1≤j
    · simp only [padShift,if_pos h,if_pos (show x+c+1≤j+1 by omega)]
      obtain ⟨hb,he⟩:=ih (x+c+1) ho
      constructor
      · omega
      · intro ht
        obtain ⟨a,ha,hj⟩:=he (by omega)
        exact ⟨a,List.mem_cons_of_mem x ha,hj⟩
    · by_cases e : x+c+1=j+1
      · have hz : padShift c (j+1) (x+c+1) xs=0 := by
          cases xs with
          | nil => rfl
          | cons y ys =>
            have hxy := hf y (by simp)
            rw [padShift,if_neg (by omega)]
        simp only [padShift,if_neg h,if_pos e.le,hz,Nat.add_zero,Nat.zero_add]
        exact ⟨by have := count_lt c (x-p); omega, fun _ => ⟨x,by simp,e⟩⟩
      · simp only [padShift,if_neg h,if_neg (show ¬x+c+1≤j+1 by omega)]; simp

theorem rho_gap {A : Type*} [DecidableEq A] (S : List A) (C : List Bool) (u v z : A)
    (c k : ℕ) (hne : u≠v) :
    let r:=padRho S C u c v
    r (k+1)≤r k+(c+2) ∧ (r k+1<r (k+1) → c+2∣r (k+1)) := by
  let U:=trigOcc S C u c v
  have hs : U.Pairwise (·<·) := List.pairwise_lt_range.filter _
  obtain ⟨hb,he⟩:=increment c k 0 U hs
  constructor
  · change k+1+padShift c (k+1) 0 U≤(k+padShift c k 0 U)+(c+2)
    omega
  · intro hg
    change k+padShift c k 0 U+1<k+1+padShift c (k+1) 0 U at hg
    obtain ⟨a,ha,he'⟩:=he (by omega)
    have hdiv := (trigger_boundary S C u v z c a hne ha).1
    rwa [he'] at hdiv

/-- Every group starts at the copy of an original symbol. The residual's first node
has the same property, regardless of the final incomplete group size. -/
theorem grid_origin (r : ℕ→ℕ) (g n b : ℕ) (hr : StrictMono r) (hz : r 0=0) (hg : 0<g)
    (hgap : ∀ k, r (k+1)≤r k+g ∧ (r k+1<r (k+1) → g∣r (k+1)))
    (hd : g∣b) (hb : b<r n) : ∃ k<n, r k=b := by
  have hex : ∃ j, b<r j := ⟨n,hb⟩
  let j:=Nat.find hex
  have hj : b<r j := Nat.find_spec hex
  have hjn : j≤n := Nat.find_min' hex hb
  have hjp : j≠0 := by rintro he; rw [he,hz] at hj; omega
  obtain ⟨k,hk⟩ := Nat.exists_eq_succ_of_ne_zero hjp
  have hlo : r k≤b := le_of_not_gt (Nat.find_min hex (show k<j by omega))
  refine ⟨k,by omega,?_⟩
  by_contra! hne
  have hlt : r k<b := by omega
  rw [hk] at hj
  change b<r (k+1) at hj
  obtain ⟨hwidth,hdiv⟩:=hgap k
  obtain ⟨v,hv⟩:=hdiv (by omega)
  obtain ⟨q,hq⟩:=hd
  have hprod : g*q<g*v := by omega
  have hqv : q<v := Nat.lt_of_mul_lt_mul_left hprod
  have hh:=Nat.mul_le_mul_left g (show q+1≤v by omega)
  rw [Nat.mul_succ] at hh
  omega

theorem tree_at_boundary (S : List ParseTree) (C : List Bool) (u v : Label) (c i w b : ℕ)
    (hne : u≠v) (hd : c+2∣b) (hb : b<(paddedNodes S C i w u c v).length) :
    ∃ k<S.length, padRho (labels S) C u c v k=b ∧
      (paddedNodes S C i w u c v).getD b default=S.getD k default := by
  let r:=padRho (labels S) C u c v
  have hz : r 0=0 := by unfold r padRho; cases trigOcc (labels S) C u c v <;> simp [padShift]
  obtain ⟨k,hk,he⟩:=grid_origin r (c+2) S.length b (rho_strict ..) hz (by omega)
    (fun k => rho_gap (labels S) C u v (.marker i) c k hne) hd (by simpa [paddedNodes,expand,r] using hb)
  refine ⟨k,hk,he,?_⟩
  have ex:=expand_eq S r (.padding i w) (rho_strict ..) hk
  rw [he] at ex
  simpa [paddedNodes,r,List.getD_eq_getElem?_getD,List.getElem?_eq_getElem hk,
    List.getElem?_eq_getElem (show b<(expand S r (.padding i w)).length from hb)] using ex

end ExactPatternStream.Formal84SoundProof

namespace ExactPatternStream.Formal84SoundProof
open ExactPatternStream Formal84CompletenessProof

def RawHead (leaves : List Leaf) := ∃ a, leaves.head?=some (.sym a)
def RawNodes (skip : ℕ) (S : List ParseTree) := ∀ j (hj : j<S.length), skip≤j → RawHead S[j].leaves

private theorem head_forest {S : List ParseTree} {h : 0<S.length} (hh : RawHead S[0].leaves) :
    RawHead (leavesOf S) := by
  cases S with
  | nil => simp at h
  | cons t ts =>
    obtain ⟨a,ha⟩:=hh
    refine ⟨a,?_⟩
    change (t.leaves++leavesOf ts).head?=_
    simp [List.head?_append,show t.leaves.head?=some (.sym a) from ha]

private theorem head_slice (S : List ParseTree) {b e : ℕ} (hb : b<S.length) (he : b<e)
    (h : RawHead S[b].leaves) : RawHead (leavesOf (slice S b e)) := by
  have hpos : 0<(slice S b e).length := by simp [slice]; omega
  apply head_forest (h:=hpos)
  simpa only [slice,List.getElem_take,List.getElem_drop,Nat.add_zero] using h

private theorem good_grid (S : List ParseTree) (C : List Bool) (u v : Label) (c i w skip j : ℕ)
    (hne : u≠v) (hs : RawNodes skip S) (hskip : skip≤1) (hb : skip≤j)
    (hj : j*(c+2)<(paddedNodes S C i w u c v).length) :
    RawHead ((paddedNodes S C i w u c v)[j*(c+2)]).leaves := by
  obtain ⟨k,hk,he,ht⟩:=tree_at_boundary S C u v c i w (j*(c+2)) hne (dvd_mul_left ..) hj
  have hsame : (paddedNodes S C i w u c v)[j*(c+2)]=S[k] := by
    simpa [List.getD_eq_getElem?_getD,List.getElem?_eq_getElem hj,List.getElem?_eq_getElem hk] using ht
  rw [hsame]
  apply hs k hk
  by_contra! hlt
  have hzero : k=0 := by omega
  subst k
  have h0 : padRho (labels S) C u c v 0=0 := by
    unfold padRho; cases trigOcc (labels S) C u c v <;> simp [padShift]
  rw [h0] at he
  have hjp : 0<j := by omega
  have hz:=Nat.mul_pos hjp (show 0<c+2 by omega)
  omega

theorem raw_group (F : GroupHash) (S : List ParseTree) (C : List Bool) (u v : Label)
    (c i w skip : ℕ) (hne : u≠v) (hs : RawNodes skip S) (hskip : skip≤1) :
    let G:=padGroup F i w u c v S C
    RawNodes skip G.2.2.2.2.1 ∧
      (skip≤G.2.2.2.2.1.length → G.2.2.2.2.2.2≠[] → RawHead (leavesOf G.2.2.2.2.2.2)) := by
  let g:=c+2
  let H:=paddedNodes S C i w u c v
  let Z:=payload S C i w u c v
  let f:=parentNode F i u v c
  let q:=Z.length/g
  have hg : 0<g := by dsimp [g]; omega
  have hz : Z.map Prod.snd=H := (payload_spec S C i w u c v hne).2.2
  have hlen : Z.length=H.length := (payload_spec S C i w u c v hne).2.1
  have maps (a b : ℕ) : (slice Z a b).map Prod.snd=slice H a b := by simp [←hz,slice]
  constructor
  · intro j hj hsj
    change j<(chunks f Z g).length at hj
    have hjq : j<q := by simpa [chunks,q] using hj
    have hbound := (Nat.mul_le_mul_right g (show j+1≤q by omega)).trans (Nat.div_mul_le_self Z.length g)
    have hjh : j*g<H.length := by rw [Nat.add_mul,one_mul] at hbound; omega
    have hhead:=good_grid S C u v c i w skip j hne hs hskip hsj hjh
    have hcur:=head_slice H hjh (show j*g<(j+1)*g by rw [Nat.add_mul,one_mul]; omega) hhead
    change RawHead ((chunks f Z g)[j]).leaves
    simpa [chunks,f,parent_leaves,maps] using hcur
  · intro hsq hR
    change skip≤(chunks f Z g).length at hsq
    have hskipq : skip≤q := by simpa [chunks,q] using hsq
    change (slice Z (q*g) Z.length).map Prod.snd≠[] at hR
    have hbound : q*g<Z.length := by
      by_contra! bad
      simp [slice,List.drop_eq_nil_of_le bad] at hR
    have hjh : q*g<H.length := hbound.trans_eq hlen
    have hhead := good_grid S C u v c i w skip q hne hs hskip hskipq hjh
    change RawHead (leavesOf ((slice Z (q*g) Z.length).map Prod.snd))
    rw [maps]
    exact head_slice H hjh hbound hhead

end ExactPatternStream.Formal84SoundProof

namespace ExactPatternStream.Formal84SoundProof
open ExactPatternStream Formal84CompletenessProof Formal84ResidualProof

structure HeadInvariant (L : Level) : Prop where
  pat : RawNodes 1 L.P
  txt : RawNodes 0 L.T
  residual : L.Res ≠ [] → RawHead L.Res

private theorem all_heads (F : GroupHash) (fuel i w : ℕ) (P T : List ParseTree) (A C : List Bool)
    (RP RT sP sT : List ParseTree) (h0 : A.getD 0 false=false) (h1 : A.getD 1 false=true)
    (hp : RawNodes 1 P) (ht : RawNodes 0 T) (hs : leavesOf sP≠[] → RawHead (leavesOf sP)) :
    ∀ L∈buildFrom F fuel i w P A T C RP RT sP sT, HeadInvariant L := by
  induction fuel generalizing i w P T A C RP RT sP sT with
  | zero =>
    intro L h; rcases List.mem_singleton.mp h with rfl; exact ⟨hp,ht,hs⟩
  | succ fuel ih =>
    rw [buildFrom]; dsimp only
    split_ifs with hl hstop
    · intro L h; rcases List.mem_singleton.mp h with rfl; exact ⟨hp,ht,hs⟩
    · intro L h; rcases List.mem_singleton.mp h with rfl; exact ⟨hp,ht,hs⟩
    · intro L h
      rcases List.mem_cons.mp h with rfl|hnext
      · exact ⟨hp,ht,hs⟩
      · let u:=(labels P).getD 1 default
        let c:=runLength (labels P) u
        let v:=(labels P).getD (c+1) default
        let G:=padGroup F i w u c v P A
        let R:=G.2.2.2.2.2.2
        obtain ⟨hne,hg,hstart,hzero,hone⟩:=pattern_boundary F i w P A h0 h1 hl hstop
        obtain ⟨hpa,hra⟩:=raw_group F P A u v c i w 1 hne hp le_rfl
        have hta := (raw_group F T C u v c i w 0 hne ht (by decide)).1
        have hq : 1≤G.2.2.2.2.1.length := by
          let Z:=payload P A i w u c v
          change 1≤(chunks (parentNode F i u v c) Z (c+2)).length
          simp only [chunks,List.length_map,List.length_range]
          have hlen : Z.length=padRho (labels P) A u c v P.length := by
            simpa [Z,paddedNodes,expand] using (payload_spec P A i w u c v hne).2.1
          have hval := (rho_strict (labels P) A u c v).monotone hg
          change padRho (labels P) A u c v (c+2)=c+2 at hstart
          rw [hstart,←hlen] at hval
          exact (Nat.le_div_iff_mul_le (by omega)).mpr (by simpa using hval)
        have htail : leavesOf (R++sP)≠[] → RawHead (leavesOf (R++sP)) := by
          rw [leaves_append]
          by_cases hnil : R=[]
          · simpa [hnil,leavesOf] using hs
          · obtain ⟨a,ha⟩:=hra hq hnil
            exact fun _ => ⟨a,by simp only [List.head?_append]; change ((leavesOf R).head?.or _)=_; rw [ha]; rfl⟩
        exact ih _ _ _ _ _ _ _ _ _ _ hzero hone hpa hta htail L hnext

theorem reachable_heads (F : GroupHash) (P T : List ℕ) (j : ℕ) (hj : j≤topIndex (build F P T)) :
    HeadInvariant (lvl (build F P T) j) := by
  let B:=build F P T
  have hn : B≠[] := by apply buildFrom_ne_nil
  have hj' : j<B.length := by change j≤B.length-1 at hj; have := List.length_pos_iff.mpr hn; omega
  have hmem : lvl B j∈B := by simpa [lvl,List.getD_eq_getElem?_getD,List.getElem?_eq_getElem hj'] using List.getElem_mem hj'
  apply all_heads F _ _ _ _ _ _ _ _ _ _ _ rfl (by simp [List.getD]) _ _ _ _ hmem
  · intro z hz hpos
    cases z with
    | zero => omega
    | succ z => exact ⟨P[z]'(by simpa using hz), by simp [ParseTree.leaves]⟩
  · intro z hz _; exact ⟨T[z]'(by simpa using hz),by simp [ParseTree.leaves]⟩
  · simp [leavesOf]

theorem residual_head (F : GroupHash) (P T : List ℕ) (_hm : 1≤P.length) (_hmn : P.length≤T.length)
    (_hn : T.length≤2*P.length) :
    let B:=build F P T
    ∀ i≤topIndex B, (lvl B i).Res≠[] → ∃ a, (lvl B i).Res.head?=some (.sym a) := by
  dsimp only
  intro i hi
  exact (reachable_heads F P T i hi).residual

end ExactPatternStream.Formal84SoundProof

namespace ExactPatternStream.Formal84SoundProof
open ExactPatternStream Formal84CompletenessProof Formal84ResidualProof

def Determines (skip : ℕ) (P T : List ParseTree) := ∀ p (hp : p<P.length), skip≤p →
  ∀ t (ht : t<T.length), P[p].leaves=T[t].leaves → P[p].label=T[t].label

private theorem pad_cases (S : List ParseTree) (C : List Bool) (u v : Label) (c i w j : ℕ)
    (hj : j<(paddedNodes S C i w u c v).length) :
    let H:=paddedNodes S C i w u c v
    (∃ k, ∃ hk : k<S.length, padRho (labels S) C u c v k=j ∧ H[j]=S[k]) ∨ H[j]=.padding i w := by
  let r:=padRho (labels S) C u c v
  let H:=paddedNodes S C i w u c v
  change j<H.length at hj
  by_cases hit : ∃ k<S.length, r k=j
  · obtain ⟨k,hk,e⟩:=hit
    have he:=expand_eq S r (.padding i w) (rho_strict ..) hk
    change H.getD (r k) (.padding i w)=S.getD k (.padding i w) at he
    rw [e] at he
    exact Or.inl ⟨k,hk,e,by simpa [List.getD_eq_getElem?_getD,List.getElem?_eq_getElem hj,List.getElem?_eq_getElem hk] using he⟩
  · have he:=expand_other S r (.padding i w) j (fun k hk e => hit ⟨k,hk,e⟩)
    change H.getD j (.padding i w)=.padding i w at he
    exact Or.inr (by simpa [List.getD_eq_getElem?_getD,List.getElem?_eq_getElem hj] using he)

private theorem raw_not_padding (t : ParseTree) (w : ℕ) (h : RawHead t.leaves) :
    t.leaves≠List.replicate w Leaf.hash := by
  obtain ⟨a,ha⟩:=h
  intro eqn; rw [eqn] at ha; cases w <;> simp [List.replicate_succ] at ha

theorem padded_determines (P T : List ParseTree) (A C : List Bool) (u v : Label) (c i w : ℕ)
    (hp : RawNodes 1 P) (ht : RawNodes 0 T) (hdet : Determines 1 P T) :
    Determines (c+2) (paddedNodes P A i w u c v) (paddedNodes T C i w u c v) := by
  intro j hj hmin k hk he
  have h0 : padRho (labels P) A u c v 0=0 := by
    unfold padRho; cases trigOcc (labels P) A u c v <;> simp [padShift]
  rcases pad_cases P A u v c i w j hj with ⟨p,hp',hr,h⟩|h
  · have hpos : 1≤p := by
      by_contra! hh
      have hz : p=0 := by omega
      rw [hz,h0] at hr; omega
    rw [h] at he ⊢
    rcases pad_cases T C u v c i w k hk with ⟨t,ht',_,h'⟩|h'
    · rw [h'] at he ⊢; exact hdet p hp' hpos t ht' he
    · rw [h'] at he; exact False.elim (raw_not_padding _ w (hp p hp' hpos) he)
  · rw [h] at he ⊢
    rcases pad_cases T C u v c i w k hk with ⟨t,ht',_,h'⟩|h'
    · rw [h'] at he; exact False.elim (raw_not_padding _ w (ht t ht' (Nat.zero_le _)) he.symm)
    · rw [h']

theorem leaf_cell (S : List ParseTree) (w j : ℕ) (hj : j<S.length)
    (hw : ∀ t∈S, t.leaves.length=w) :
    slice (leavesOf S) (j*w) ((j+1)*w)=S[j].leaves := by
  have hd:=(flat_take_drop ParseTree.leaves S w j hw).2
  unfold slice leavesOf
  rw [hd,Nat.add_mul,one_mul,Nat.add_sub_cancel_left,←List.getElem_cons_drop hj,List.flatMap_cons,
    ←hw S[j] (List.getElem_mem hj),List.take_left]

private theorem parent_at (F : GroupHash) (S : List ParseTree) (C : List Bool) (u v : Label)
    (c i w j : ℕ) (hne : u≠v)
    (hj : j<(padGroup F i w u c v S C).2.2.2.2.1.length) :
    let G:=padGroup F i w u c v S C
    let g:=c+2
    let H:=paddedNodes S C i w u c v
    let groupNodes:=slice H (j*g) ((j+1)*g)
    G.2.2.2.2.1[j].leaves=leavesOf groupNodes ∧
      G.2.2.2.2.1[j].label=
        (let r:=F i u v c (labels groupNodes); Label.node r.1 r.2.1 r.2.2) := by
  let Z:=payload S C i w u c v
  let H:=paddedNodes S C i w u c v
  let g:=c+2
  let f:=parentNode F i u v c
  have hz : Z.map Prod.snd=H := (payload_spec S C i w u c v hne).2.2
  let zs:=slice Z (j*g) ((j+1)*g)
  have hm : zs.map Prod.snd=slice H (j*g) ((j+1)*g) := by simp [zs,slice,←hz]
  have hb : (chunks f Z g)[j]=f zs := by simp [chunks,zs]
  dsimp only
  change (chunks f Z g)[j].leaves=_ ∧ (chunks f Z g)[j].label=_
  rw [hb]
  constructor
  · exact (parent_leaves F i u v c zs).trans (congrArg leavesOf hm)
  · have hl : zs.map (fun x => x.2.label)=labels (slice H (j*g) ((j+1)*g)) := by
      rw [←hm]; simp [labels,List.map_map,Function.comp_def]
    exact congrArg (fun xs => let out:=F i u v c xs; Label.node out.1 out.2.1 out.2.2) hl

theorem parent_determines (F : GroupHash) (P T : List ParseTree) (A C : List Bool) (u v : Label)
    (c i w : ℕ) (hne : u≠v) (hpw : ∀ t∈P,t.leaves.length=w) (htw : ∀ t∈T,t.leaves.length=w)
    (hd : Determines (c+2) (paddedNodes P A i w u c v) (paddedNodes T C i w u c v)) :
    Determines 1 (padGroup F i w u c v P A).2.2.2.2.1 (padGroup F i w u c v T C).2.2.2.2.1 := by
  intro p hp hpos t ht he
  let g:=c+2
  let H:=paddedNodes P A i w u c v
  let V:=paddedNodes T C i w u c v
  let G:=slice H (p*g) ((p+1)*g)
  let W:=slice V (t*g) ((t+1)*g)
  obtain ⟨pleaf,pl⟩:=parent_at F P A u v c i w p hne hp
  obtain ⟨tleaf,tl⟩:=parent_at F T C u v c i w t hne ht
  have hleave : leavesOf G=leavesOf W := pleaf.symm.trans (he.trans tleaf)
  have width (S : List ParseTree) (D : List Bool) (j : ℕ) (hj : j<(padGroup F i w u c v S D).2.2.2.2.1.length) :
      (slice (paddedNodes S D i w u c v) (j*g) ((j+1)*g)).length=g := by
    let Z:=payload S D i w u c v
    change j<(chunks _ Z g).length at hj
    simp only [chunks,List.length_map,List.length_range] at hj
    have hbound := (Nat.mul_le_mul_right g hj).trans (Nat.div_mul_le_self Z.length g)
    have hlen:= (payload_spec S D i w u c v hne).2.1
    change Z.length=_ at hlen
    change (j+1)*g≤Z.length at hbound
    rw [Nat.add_mul,one_mul,hlen] at hbound
    simp [slice,Nat.add_mul]; omega
  have hG : G.length=g := width P A p hp
  have hW : W.length=g := width T C t ht
  have hlabel : labels G=labels W := by
    apply List.ext_getElem (by simp [labels,hG,hW])
    intro k hk hk'
    have hkg : k<G.length := by simpa [labels] using hk
    have hkw : k<W.length := by simpa [labels] using hk'
    have hwH := expanded_width P (padRho (labels P) A u c v) i w hpw
    have hwV := expanded_width T (padRho (labels T) C u c v) i w htw
    have a:=leaf_cell G w k hkg (fun x hx => hwH x (List.mem_of_mem_drop (List.mem_of_mem_take hx)))
    have b:=leaf_cell W w k hkw (fun x hx => hwV x (List.mem_of_mem_drop (List.mem_of_mem_take hx)))
    rw [hleave,b] at a
    have eh : G[k].leaves=W[k].leaves := a.symm
    simp only [G,W,slice,List.getElem_take,List.getElem_drop] at eh
    have hc:= hd (p*g+k) _ (by have := Nat.mul_le_mul_right g hpos; dsimp [g] at *; omega)
      (t*g+k) _ eh
    simpa [labels,G,W,slice] using hc
  rw [pl,tl]; change Label.node _ _ _ = Label.node _ _ _
  change (let r:=F i u v c (labels G); Label.node r.1 r.2.1 r.2.2) =
    (let r:=F i u v c (labels W); Label.node r.1 r.2.1 r.2.2)
  rw [hlabel]

end ExactPatternStream.Formal84SoundProof

namespace ExactPatternStream.Formal84CompletenessProof
open ExactPatternStream

theorem root_shapes (P T : List ℕ) :
    Shape 1 (.base Leaf.guard false::P.map (fun a => ParseTree.base (.sym a) true))
      (false::List.replicate (P.length+1) true) [] ∧
    Shape 1 (T.map (fun a => ParseTree.base (.sym a) true)) (List.replicate (T.length+1) true) [] := by
  constructor
  · constructor
    · simp
    · intro j hj
      cases j with
      | zero => rfl
      | succ j =>
        simp only [List.length_cons,List.length_map,Nat.add_lt_add_iff_right] at hj
        simp [nodeAnn,List.getD,List.getElem?_eq_getElem,show j<P.length+1 by omega]
    · intro i; simp [labels,ParseTree.label,List.map_map,Function.comp_def]
    · intro t ht
      rcases List.mem_cons.mp ht with rfl|hm
      · rfl
      · obtain ⟨a,_,rfl⟩ := List.mem_map.mp hm; rfl
    · decide
  · constructor
    · simp
    · intro j hj
      simp only [List.length_map] at hj
      simp [nodeAnn,List.getD,show j<T.length+1 by omega]
    · intro i; simp [labels,ParseTree.label,List.map_map,Function.comp_def]
    · intro t ht; obtain ⟨a,_,rfl⟩ := List.mem_map.mp ht; rfl
    · decide

end ExactPatternStream.Formal84CompletenessProof

namespace ExactPatternStream.Formal84SoundProof
open ExactPatternStream Formal84CompletenessProof Formal84ResidualProof

def Observed (L : Level) := ∀ p t : ℕ, L.g≤p → p<L.hatPt.length → t<L.hatTt.length →
  (L.hatPt.getD p default).leaves=(L.hatTt.getD t default).leaves →
    L.hatP.getD p default=L.hatT.getD t default

private theorem observed (P T : List ParseTree) (A C : List Bool) (u v : Label) (c i w : ℕ)
    (hne : u≠v) (hpz : Label.marker i∉labels P) (htz : Label.marker i∉labels T)
    (hd : Determines (c+2) (paddedNodes P A i w u c v) (paddedNodes T C i w u c v)) :
    ∀ p t : ℕ, c+2≤p → p<(paddedNodes P A i w u c v).length → t<(paddedNodes T C i w u c v).length →
      ((paddedNodes P A i w u c v).getD p default).leaves=((paddedNodes T C i w u c v).getD t default).leaves →
      (pad (labels P) A u c v (.marker i)).1.getD p default=(pad (labels T) C u c v (.marker i)).1.getD t default := by
  intro p t hb hp ht he
  rw [←padded_labels P A u v c i w hne hpz,←padded_labels T C u v c i w hne htz]
  simp only [List.getD_eq_getElem?_getD,List.getElem?_eq_getElem hp,List.getElem?_eq_getElem ht,Option.getD_some] at he
  simpa [labels,List.getD_eq_getElem?_getD,List.getElem?_eq_getElem hp,List.getElem?_eq_getElem ht] using hd p hp hb t ht he

private theorem tail_index {L : Level} {B : List Level} {j : ℕ} (h : j+1<topIndex (L::B)) : j<topIndex B := by
  simp [topIndex] at *; omega

private theorem all_observed (F : GroupHash) (fuel i w : ℕ) (P T : List ParseTree) (A C : List Bool)
    (RP RT sP sT : List ParseTree) (hp : RawNodes 1 P) (ht : RawNodes 0 T)
    (hP : Shape w P A sP) (hT : Shape w T C sT) (hd : Determines 1 P T) :
    let B:=buildFrom F fuel i w P A T C RP RT sP sT
    ∀ j<topIndex B, Observed (lvl B j) := by
  dsimp only
  induction fuel generalizing i w P T A C RP RT sP sT with
  | zero => simp [buildFrom,topIndex]
  | succ fuel ih =>
    rw [buildFrom]; dsimp only
    split_ifs with hl hs
    · simp [topIndex]
    · simp [topIndex]
    · let u:=(labels P).getD 1 default
      let c:=runLength (labels P) u
      let v:=(labels P).getD (c+1) default
      have hne : u≠v := (trigger_parameters (labels P) hl hs).2.2
      have hpadded:=padded_determines P T A C u v c i w hp ht hd
      intro j hj; cases j with
      | zero => exact observed P T A C u v c i w hne (hP.noMarkers i) (hT.noMarkers i) hpadded
      | succ j =>
        have hpa := (raw_group F P A u v c i w 1 hne hp le_rfl).1
        have hta := (raw_group F T C u v c i w 0 hne ht (by decide)).1
        apply ih _ _ _ _ _ _ _ _ _ _ hpa hta (groups_shape F i w u c v P A sP hne hP)
          (groups_shape F i w u c v T C sT hne hT) (parent_determines F P T A C u v c i w hne hP.width hT.width hpadded) j
        exact tail_index hj

theorem equal_leaf_labels (F : GroupHash) (P T : List ℕ) (_hm : 1≤P.length)
    (_hmn : P.length≤T.length) (_hn : T.length≤2*P.length) :
    let B:=build F P T
    ∀ i<topIndex B, Observed (lvl B i) := by
  let P0:=ParseTree.base Leaf.guard false::P.map (fun a => ParseTree.base (.sym a) true)
  let T0:=T.map (fun a => ParseTree.base (.sym a) true)
  obtain ⟨hP,hT⟩:=Formal84CompletenessProof.root_shapes P T
  apply all_observed F (P.length+2) 0 1 P0 T0 _ _ [] [] [] [] _ _ hP hT
  · intro j hj hjp t ht he
    cases j with
    | zero => omega
    | succ j =>
      simp [P0,T0,ParseTree.leaves] at he
      simpa [P0,T0,ParseTree.label] using he
  · intro z hz hpos
    cases z with
    | zero => omega
    | succ z => exact ⟨P[z]'(by simpa [P0] using hz), by simp [P0,ParseTree.leaves]⟩
  · intro z hz _; exact ⟨T[z]'(by simpa [T0] using hz),by simp [T0,ParseTree.leaves]⟩

end ExactPatternStream.Formal84SoundProof

namespace ExactPatternStream.Formal84SoundProof
open ExactPatternStream Formal84CompletenessProof

theorem pad_as_expand {A : Type*} [DecidableEq A] (S : List A) (C : List Bool) (u v z : A)
    (c : ℕ) (hne : u≠v) (hz : z∉S) :
    (pad S C u c v z).1=expand S (padRho S C u c v) z := by
  let r:=padRho S C u c v
  let W:=(pad S C u c v z).1
  let H:=expand S r z
  have lh : H.length=r S.length := by simp [H,expand]
  change W=H
  apply List.ext_getElem ((pad_sizes S C u v z c hne).1.trans lh.symm)
  intro j hj hk
  change j<W.length at hj
  suffices W.getD j z=H.getD j z by simpa [List.getD_eq_getElem?_getD,List.getElem?_eq_getElem hj,List.getElem?_eq_getElem hk] using this
  by_cases hit : ∃ k<S.length,r k=j
  · obtain ⟨k,hi,rfl⟩:=hit
    exact (copied_symbol S C u v z c k hne hi).trans (expand_eq S r z (rho_strict ..) hi).symm
  have he:=expand_other S r z j (fun k hk e => hit ⟨k,hk,e⟩)
  apply Eq.trans _ he.symm
  by_contra! h
  exact hit (pad_support S C u v z c hne hz j h)

theorem erase_before {A : Type*} [DecidableEq A] (S : List A) (r : ℕ→ℕ) (z : A) (q : ℕ)
    (hr : StrictMono r) (h0 : r 0=0) (hz : z∉S) (hq : q≤S.length) :
    erase ((expand S r z).take (r q)) z=S.take q := by
  induction q with
  | zero => simp [h0,erase]
  | succ q ih =>
    have hlt : q<S.length := hq
    have he:=position_split S r hr z q hlt
    rw [prefix_split _ (r q) (r (q+1)) (hr.monotone (by omega)),he,List.take_succ_eq_append_getElem hlt]
    have hh:=ih hlt.le
    have hne : S[q]≠z := by intro e; exact hz (e ▸ List.getElem_mem hlt)
    simpa [erase,List.filter_append,List.filter_cons,List.filter_replicate,hne] using congrArg (· ++ [S[q]]) hh

theorem erase_aligned {A : Type*} [DecidableEq A] (S : List A) (r : ℕ→ℕ) (z : A) (a q : ℕ)
    (hr : StrictMono r) (h0 : r 0=0) (hz : z∉S) (ha : a≤q) (hq : q≤S.length) :
    erase (slice (expand S r z) (r a) (r q)) z=slice S a q := by
  have h:=erase_before S r z q hr h0 hz hq
  rw [prefix_split (expand S r z) (r a) (r q) (hr.monotone ha),prefix_split S a q ha] at h
  change (erase ((expand S r z).take (r a)++slice (expand S r z) (r a) (r q)) z)=_ at h
  have e : erase ((expand S r z).take (r a)++slice (expand S r z) (r a) (r q)) z =
    erase ((expand S r z).take (r a)) z ++ erase (slice (expand S r z) (r a) (r q)) z := by simp [erase]
  rw [e,erase_before S r z a hr h0 hz (ha.trans hq)] at h
  exact List.append_cancel_left h

theorem slices_append {A : Type*} (S : List A) {a b c : ℕ} (ha : a≤b) (hb : b≤c) :
    slice S a b++slice S b c=slice S a c := by
  unfold slice
  conv_rhs => rw [show c-a=(b-a)+(c-b) by omega,List.take_add,List.drop_drop,Nat.add_sub_of_le ha]

theorem window_origin (r : ℕ→ℕ) (n a b : ℕ) (hr : StrictMono r) (ha : r a≤b) (hb : b≤r n) :
    ∃ q, a≤q ∧ q≤n ∧ b≤r q ∧ (∀ k<q, r k<b) := by
  have hex : ∃ j,b≤r j := ⟨n,hb⟩
  let q:=Nat.find hex
  have hq : b≤r q := Nat.find_spec hex
  refine ⟨q,hr.le_iff_le.mp (ha.trans hq),Nat.find_min' hex hb,hq,?_⟩
  intro k hk
  exact lt_of_not_ge (Nat.find_min hex hk)

theorem trailing_padding {A : Type*} (S : List A) (r : ℕ→ℕ) (z : A) (q b : ℕ)
    (hr : StrictMono r) (hq : q≤S.length) (hb : b≤r q) (hmin : ∀ k<q,r k<b) :
    slice (expand S r z) b (r q)=List.replicate (r q-b) z := by
  let H:=expand S r z
  have hm : r q≤H.length := by simpa [H,expand] using hr.monotone hq
  change slice H b (r q)=_
  apply List.ext_getElem (by simp [slice]; omega)
  intro k hk _
  have hl : b+k<r q := by simp [slice] at hk; omega
  have h:=expand_other S r z (b+k) (by
    intro j _ e
    have hj : j<q := hr.lt_iff_lt.mp (e.trans_lt hl)
    have := hmin j hj; omega)
  change H.getD (b+k) z=z at h
  simpa [slice,List.getD_eq_getElem?_getD,List.getElem?_eq_getElem (hl.trans_le hm)] using h

theorem erase_window {A : Type*} [DecidableEq A] (S : List A) (r : ℕ→ℕ) (z : A) (a q b : ℕ)
    (hr : StrictMono r) (h0 : r 0=0) (hz : z∉S) (ha : r a≤b) (hb : b≤r q)
    (hq : q≤S.length) (hmin : ∀ k<q,r k<b) :
    erase (slice (expand S r z) (r a) b) z=slice S a q := by
  have h:=erase_aligned S r z a q hr h0 hz (hr.le_iff_le.mp (ha.trans hb)) hq
  rw [←slices_append _ ha hb,trailing_padding S r z q b hr hq hb hmin] at h
  simpa [erase,List.filter_replicate] using h

end ExactPatternStream.Formal84SoundProof

namespace ExactPatternStream.Formal84SoundProof
open ExactPatternStream Formal84CompletenessProof

private theorem forest_prefix (S : List ParseTree) (tail : List Leaf) (w k : ℕ) (hk : k≤S.length)
    (hw : ∀ t∈S,t.leaves.length=w) :
    (leavesOf S++tail).take (k*w)=leavesOf (S.take k) := by
  have hlim : k*w≤(leavesOf S).length := (Nat.mul_le_mul_right w hk).trans_eq (flat_length _ _ w hw).symm
  rw [List.take_append_of_le_length hlim]; exact (flat_take_drop _ S w k hw).1

theorem recover_endpoint (S : List ParseTree) (r : ℕ→ℕ) (tail old : List Leaf) (i w q b : ℕ)
    (hr : StrictMono r) (h0 : r 0=0) (hw : ∀ t∈S,t.leaves.length=w)
    (hq : q≤S.length) (hb : b≤r q) (hmin : ∀ k<q,r k<b)
    (hd : old.length<w) (hhead : old≠[] → RawHead old)
    (scan : let H:=expand S r (.padding i w)
      ((leavesOf H++tail).drop (b*w)).take old.length=old) :
    let X:=leavesOf S++tail
    let Y:=leavesOf (expand S r (.padding i w))++tail
    q*w+old.length≤X.length ∧ (X.drop (q*w)).take old.length=old ∧
      erase (X.take (q*w+old.length)) .hash=erase (Y.take (b*w+old.length)) .hash := by
  let H:=expand S r (.padding i w)
  let X:=leavesOf S++tail
  let Y:=leavesOf H++tail
  have hH : ∀ t∈H,t.leaves.length=w := expanded_width S r i w hw
  have hmax : r q≤H.length := by simpa [H,expand] using hr.monotone hq
  have maxX : q*w≤X.length := by
    have l : (leavesOf S).length=S.length*w := flat_length _ _ _ hw
    change q*w≤(leavesOf S++tail).length
    rw [List.length_append,l]
    exact (Nat.mul_le_mul_right w hq).trans (Nat.le_add_right _ _)
  obtain ⟨hnext,herase⟩:=endpoint_transport S r hr h0 tail i w q old.length hq hd.le hw
  change (Y.drop (r q*w)).take old.length=(X.drop (q*w)).take old.length at hnext
  change (Y.drop (b*w)).take old.length=old at scan
  by_cases same : b=r q
  · rw [same] at scan ⊢
    have eqn:=hnext.symm.trans scan
    have he:=congrArg List.length eqn
    simp only [List.length_take,List.length_drop] at he
    exact ⟨by change q*w+old.length≤X.length; omega,eqn,herase.symm⟩
  have hlt : b<r q := by omega
  have hbh : b<H.length := hlt.trans_le hmax
  have pad := trailing_padding S r (.padding i w) q b hr hq hb hmin
  change slice H b (r q)=List.replicate (r q-b) (.padding i w) at pad
  have no : old=[] := by
    by_contra hn
    obtain ⟨a,ha⟩:=hhead hn
    have hpos := List.length_pos_iff.mpr hn
    have hcopy:=expand_other S r (.padding i w) b (by
      intro k _ hk
      have h:=hmin k (hr.lt_iff_lt.mp (hk.trans_lt hlt))
      omega)
    have hp : H[b]=.padding i w := by
      change H.getD b (.padding i w)=.padding i w at hcopy
      simpa [List.getD_eq_getElem?_getD,List.getElem?_eq_getElem hbh] using hcopy
    have hbw : b*w≤(leavesOf H).length := (Nat.mul_le_mul_right w hbh.le).trans_eq (flat_length _ _ w hH).symm
    have hdrop : Y.drop (b*w) = List.replicate w Leaf.hash ++ (leavesOf (H.drop (b+1))++tail) := by
      dsimp [Y]
      rw [List.drop_append,Nat.sub_eq_zero_of_le hbw,List.drop_zero,leavesOf,(flat_take_drop _ H w b hH).2,
        ←List.getElem_cons_drop hbh,List.flatMap_cons,hp,ParseTree.leaves,List.append_assoc]; rfl
    rw [←scan,hdrop] at ha
    obtain ⟨d,ed⟩:=Nat.exists_eq_succ_of_ne_zero (show w≠0 by omega)
    obtain ⟨l,el⟩:=Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hpos)
    rw [ed,el,List.replicate_succ] at ha
    simp at ha
  subst old
  simp only [List.length_nil,Nat.add_zero,List.take_zero] at *
  have he : erase (Y.take (r q*w)) .hash=erase (Y.take (b*w)) .hash := by
    rw [forest_prefix H tail w (r q) hmax hH,forest_prefix H tail w b hbh.le hH,
      prefix_split H b (r q) hb,leaves_append,pad]
    simpa [erase,List.filter_append] using congrArg (erase (leavesOf (H.take b)) .hash ++ ·) (erase_pad_leaves i w (r q-b))
  exact ⟨maxX,True.intro,herase.symm.trans he⟩

end ExactPatternStream.Formal84SoundProof

namespace ExactPatternStream.Formal84SoundProof
open ExactPatternStream Formal84CompletenessProof

theorem recover_main {α : Type*} [DecidableEq α] (P T : List α) (A C : List Bool) (u v z : α)
    (c x b : ℕ) (hne : u≠v) (hpz : z∉P) (htz : z∉T) (hg : c+2≤P.length)
    (word : slice P 1 (c+2)=List.replicate c u++[v]) (hit : x∈trigOcc T C u c v)
    (first : padRho P A u c v (c+2)=c+2) (lo : padRho T C u c v (x+c+1)≤b)
    (hi : b≤padRho T C u c v T.length)
    (eqn : slice (pad P A u c v z).1 (c+2) (padRho P A u c v P.length) =
      slice (pad T C u c v z).1 (padRho T C u c v (x+c+1)) b) :
    let endx:=x+(P.length-1)
    endx≤T.length ∧ slice T x endx=slice P 1 P.length ∧
      b≤padRho T C u c v endx ∧ (∀ k<endx,padRho T C u c v k<b) := by
  let p:=padRho P A u c v
  let r:=padRho T C u c v
  let a:=x+c+1
  let g:=c+2
  have hr : StrictMono r := rho_strict ..
  have zero (S : List α) (D : List Bool) : padRho S D u c v 0=0 := by
    unfold padRho; cases trigOcc S D u c v <;> simp [padShift]
  obtain ⟨q,ha,hq,hb,hm⟩:=window_origin r T.length a b hr lo hi
  have ep:=erase_aligned P p z g P.length (rho_strict ..) (zero P A) hpz hg le_rfl
  change p g=g at first
  rw [first] at ep
  have et:=erase_window T r z a q b hr (zero T C) htz lo hb hq hm
  rw [pad_as_expand P A u v z c hne hpz,pad_as_expand T C u v z c hne htz] at eqn
  have raw : slice T a q=slice P g P.length := et.symm.trans ((congrArg (fun xs => erase xs z) eqn.symm).trans ep)
  have hlen:=congrArg List.length raw
  simp [slice] at hlen
  have hqeq : q=x+(P.length-1) := by dsimp [a,g] at *; omega
  have he := (of_decide_eq_true (List.mem_filter.mp hit).2).1
  change slice T x a=List.replicate c u++[v] at he
  rw [←word] at he
  have hs : slice T x q=slice P 1 P.length := by
    rw [←slices_append T (show x≤a by dsimp [a]; omega) ha,he,raw,slices_append P (show 1≤c+2 by omega) hg]
  rw [hqeq] at hq hs hb hm
  exact ⟨hq,hs,hb,hm⟩

end ExactPatternStream.Formal84SoundProof

namespace ExactPatternStream.Formal84CompletenessProof
open ExactPatternStream

/-- A whole block of new residual nodes precedes the old residual prefix, even if the
endpoint is in the lower-level text suffix. -/
theorem prepend_residual (S : List ParseTree) (tail : List Leaf) (w a b d : ℕ)
    (hab : a ≤ b) (hb : b ≤ S.length) (hw : ∀ t∈S,t.leaves.length=w) :
    let Y:=leavesOf S++tail
    slice Y (a*w) (b*w+d)=leavesOf (slice S a b) ++ (Y.drop (b*w)).take d := by
  let Y:=leavesOf S++tail
  have habw := Nat.mul_le_mul_right w hab
  have hbw : b*w ≤ (leavesOf S).length := (Nat.mul_le_mul_right w hb).trans_eq
    (flat_length _ _ w hw).symm
  have ha := (flat_take_drop ParseTree.leaves S w a hw).2
  have cut : slice Y (a*w) (b*w)=leavesOf (slice S a b) := by
    unfold slice
    have hp : (b-a)*w  ≤  ((S.drop a).flatMap ParseTree.leaves).length := by
      rw [flat_length _ _ w (fun t ht => hw t (List.mem_of_mem_drop ht)),List.length_drop]
      exact Nat.mul_le_mul_right w (Nat.sub_le_sub_right hb _)
    rw [← Nat.sub_mul]
    change (((leavesOf S++tail).drop (a*w)).take ((b-a)*w))=_
    rw [List.drop_append,Nat.sub_eq_zero_of_le (habw.trans hbw),List.drop_zero]
    change (((S.flatMap ParseTree.leaves).drop (a*w)++tail).take ((b-a)*w))=_
    rw [ha,List.take_append_of_le_length hp]
    exact (flat_take_drop _ _ w (b-a) (fun t ht => hw t (List.mem_of_mem_drop ht))).1
  change slice Y (a*w) (b*w+d)=_
  rw [← cut]
  unfold slice
  rw [show b*w+d-a*w=(b*w-a*w)+d by omega,List.take_add,List.drop_drop,
    show a*w+(b*w-a*w)=b*w by omega]

theorem residual_step (S : List ParseTree) (r : ℕ→ℕ) (hr : StrictMono r) (h0 : r 0=0)
    (tail old : List Leaf) (new : List ParseTree) (i w q a : ℕ) (hq : q ≤ S.length)
    (hd : old.length ≤ w) (hw : ∀ t∈S,t.leaves.length=w)
    (ho : ((leavesOf S++tail).drop (q*w)).take old.length=old)
    (ha : a+new.length=r q)
    (hcopy : slice (expand S r (.padding i w)) a (r q)=new) :
    let H:=expand S r (.padding i w)
    let Y:=leavesOf H++tail
    let endp:=a*w+(leavesOf new++old).length
    endp ≤ Y.length ∧ slice Y (a*w) endp=leavesOf new++old ∧
      erase (Y.take endp) .hash = erase ((leavesOf S++tail).take (q*w+old.length)) .hash := by
  let H:=expand S r (.padding i w)
  have hH := expanded_width S r i w hw
  have hl : (leavesOf new).length=new.length*w := by
    apply flat_length
    intro t ht
    rw [← hcopy] at ht
    exact hH _ (List.mem_of_mem_drop (List.mem_of_mem_take ht))
  have he : a*w+(leavesOf new++old).length=r q*w+old.length := by
    rw [List.length_append,hl,← ha,Nat.add_mul]; omega
  obtain ⟨hnext,hraw⟩ := endpoint_transport S r hr h0 tail i w q old.length hq hd hw
  have hb : r q ≤ H.length := by simpa [H,expand] using hr.monotone hq
  have hpart := prepend_residual H tail w a (r q) old.length (by omega) hb hH
  change slice (leavesOf H++tail) _ _ = leavesOf (slice H _ _) ++ _ at hpart
  rw [hcopy,hnext,ho] at hpart
  have hlen := congrArg List.length hpart
  have hs : r q*w  ≤  (leavesOf H++tail).length := by
    simp only [List.length_append]
    have := (Nat.mul_le_mul_right w hb).trans_eq (flat_length _ _ w hH).symm
    change _  ≤  (leavesOf H).length at this
    omega
  simp only [slice,List.length_take,List.length_drop,List.length_append,hl] at hlen
  dsimp only
  rw [he]
  refine ⟨?_,hpart,hraw⟩
  change r q*w+old.length  ≤  (leavesOf H++tail).length
  rw [← ha,Nat.add_mul] at *
  simp only [List.length_append] at *
  omega

end ExactPatternStream.Formal84CompletenessProof

namespace ExactPatternStream.Formal84SoundProof
open ExactPatternStream Formal84CompletenessProof

theorem split_suffix (V R : List ParseTree) (tail old : List Leaf) (q w : ℕ)
    (hwv : ∀ t∈V,t.leaves.length=w) (hwr : ∀ t∈R,t.leaves.length=w) (ht : tail.length<w)
    (hfit : q*w+(leavesOf R++old).length≤(leavesOf V++tail).length)
    (hres : slice (leavesOf V++tail) (q*w) (q*w+(leavesOf R++old).length)=leavesOf R++old) :
    q+R.length≤V.length ∧ leavesOf (slice V q (q+R.length))=leavesOf R ∧
      ((leavesOf V++tail).drop ((q+R.length)*w)).take old.length=old := by
  have hr : (leavesOf R).length=R.length*w := flat_length _ _ _ hwr
  have hv : (leavesOf V).length=V.length*w := flat_length _ _ _ hwv
  rw [List.length_append,hr,List.length_append,hv] at hfit
  have hbound : q+R.length≤V.length := by
    by_contra! h
    have hh:=Nat.mul_le_mul_right w (show V.length+1≤q+R.length by omega)
    rw [Nat.add_mul,one_mul,Nat.add_mul] at hh; omega
  let U:=slice V q (q+R.length)
  have hu : U.length=R.length := by simp [U,slice]; omega
  have hlen : (leavesOf U).length=(leavesOf R).length := by
    have hU : ∀ t∈U,t.leaves.length=w := fun t h => hwv t (List.mem_of_mem_drop (List.mem_of_mem_take h))
    rw [hr,leavesOf,flat_length ParseTree.leaves U w hU,hu]
  have he:=prepend_residual V tail w q (q+R.length) old.length (by omega) hbound hwv
  have e : q*w+(leavesOf R++old).length=(q+R.length)*w+old.length := by rw [List.length_append,hr,Nat.add_mul]; omega
  rw [e] at hres
  have eqn:=he.symm.trans hres
  change leavesOf U++_=leavesOf R++old at eqn
  have hc:=congrArg (List.take (leavesOf R).length) eqn
  rw [List.take_left' hlen,List.take_left] at hc
  rw [hc] at eqn
  exact ⟨hbound,hc,List.append_cancel_left eqn⟩

theorem recover_labels (P T : List ParseTree) (s t n w skip : ℕ) (hmin : skip ≤ s)
    (hp : s+n≤P.length) (ht : t+n≤T.length)
    (wp : ∀ x∈P,x.leaves.length=w) (wt' : ∀ x∈T,x.leaves.length=w)
    (hd : Determines skip P T)
    (he : leavesOf (slice P s (s+n))=leavesOf (slice T t (t+n))) :
    labels (slice P s (s+n))=labels (slice T t (t+n)) := by
  let U:=slice P s (s+n)
  let V:=slice T t (t+n)
  have hu : U.length=n := by simp [U,slice]; omega
  have hv : V.length=n := by simp [V,slice]; omega
  change labels U=labels V
  apply List.ext_getElem (by simp [labels,hu,hv])
  intro k hk hk'
  have hku : k<U.length := by simpa [labels] using hk
  have hkv : k<V.length := by simpa [labels] using hk'
  have a:=leaf_cell U w k hku (fun x hx => wp x (List.mem_of_mem_drop (List.mem_of_mem_take hx)))
  have b:=leaf_cell V w k hkv (fun x hx => wt' x (List.mem_of_mem_drop (List.mem_of_mem_take hx)))
  change leavesOf U=leavesOf V at he
  rw [he,b] at a
  have e:=a.symm
  simp only [U,V,slice,List.getElem_take,List.getElem_drop] at e
  have h:=hd (s+k) _ (by omega) (t+k) _ e
  simpa [labels,U,V,slice] using h

end ExactPatternStream.Formal84SoundProof

namespace ExactPatternStream.Formal84SoundProof
open ExactPatternStream Formal84CompletenessProof

theorem complete_padded_suffix (H V : List ParseTree) (old tail : List Leaf) (w g k : ℕ)
    (hg : 0<g) (hlen : g≤H.length) (hdet : Determines g H V)
    (hpw : ∀ t∈H,t.leaves.length=w) (htw : ∀ t∈V,t.leaves.length=w) (hshort : tail.length<w) :
    let d:=H.length/g*g
    let m:=H.length/g-1
    let R:=slice H d H.length
    let q:=(k+m)*g
    let b:=q+R.length
    let Y:=leavesOf V++tail
    slice (labels V) (k*g) q=slice (labels H) g d →
    q*w+(leavesOf R++old).length≤Y.length →
    slice Y (q*w) (q*w+(leavesOf R++old).length)=leavesOf R++old →
    k*g≤b ∧ b≤V.length ∧
      slice (labels H) g H.length=slice (labels V) (k*g) b ∧
      (Y.drop (b*w)).take old.length=old ∧
      q*w+(leavesOf R++old).length=b*w+old.length := by
  let d:=H.length/g*g
  let m:=H.length/g-1
  let R:=slice H d H.length
  let q:=(k+m)*g
  let b:=q+R.length
  dsimp only
  intro main fit scan
  have hd : d≤H.length := Nat.div_mul_le_self _ _
  have hq': 1≤H.length/g := (Nat.le_div_iff_mul_le hg).mpr (by simpa using hlen)
  have hgd : g≤d := by simpa [d] using Nat.mul_le_mul_right g hq'
  have hkg : k*g≤q := Nat.mul_le_mul_right g (Nat.le_add_right k m)
  have hR : R.length=H.length-d := by simp [R,slice]
  have hdR : d+R.length=H.length := by omega
  have hwr : ∀ t∈R, t.leaves.length=w := fun t ht => hpw t (List.mem_of_mem_drop (List.mem_of_mem_take ht))
  obtain ⟨hb,hblock,hpart⟩:=split_suffix V R tail old q w htw hwr hshort fit scan
  have raw : leavesOf (slice H d (d+R.length))=leavesOf (slice V q (q+R.length)) := by rw [hdR]; exact hblock.symm
  have hlabels := recover_labels H V d q R.length w g hgd hdR.le hb hpw htw hdet raw
  have maps (S : List ParseTree) (a c : ℕ) : labels (slice S a c)=slice (labels S) a c := by simp [slice,labels]
  rw [maps,maps,hdR] at hlabels
  refine ⟨by change k*g≤q+R.length; omega,hb,?_,hpart,?_⟩
  · change slice (labels H) g H.length=slice (labels V) (k*g) b
    change slice (labels V) (k*g) q=slice (labels H) g d at main
    rw [←slices_append (labels H) hgd hd,←main,hlabels,slices_append _ hkg (show q≤b by dsimp [b]; omega)]
  · change q*w+(leavesOf R++old).length=(q+R.length)*w+old.length
    rw [List.length_append,leavesOf,flat_length _ R w hwr,Nat.add_mul]; omega

end ExactPatternStream.Formal84SoundProof

namespace ExactPatternStream.Formal84CompletenessProof
open ExactPatternStream Formal84ResidualProof

def BothShapes (L : Level) := Shape L.w L.P L.AP L.stackP ∧ Shape L.w L.T L.AT L.stackT

private theorem all_shapes (F : GroupHash) (fuel i w : ℕ) (P T : List ParseTree) (A C : List Bool)
    (RP RT sP sT : List ParseTree) (hp : Shape w P A sP) (ht : Shape w T C sT) :
    ∀ L ∈ buildFrom F fuel i w P A T C RP RT sP sT, BothShapes L := by
  induction fuel generalizing i w P T A C RP RT sP sT with
  | zero =>
    intro L hL; simp only [buildFrom,List.mem_singleton] at hL; subst L; exact ⟨hp,ht⟩
  | succ fuel ih =>
    rw [buildFrom]
    dsimp only
    split_ifs with hl hs
    · intro L hL; rcases List.mem_singleton.mp hL with rfl; exact ⟨hp,ht⟩
    · intro L hL; rcases List.mem_singleton.mp hL with rfl; exact ⟨hp,ht⟩
    · intro L hL
      rcases List.mem_cons.mp hL with rfl|hm
      · exact ⟨hp,ht⟩
      · have huv := (trigger_parameters (labels P) hl hs).2.2
        exact ih _ _ _ _ _ _ _ _ _ _ (groups_shape F i w _ _ _ P A sP huv hp)
          (groups_shape F i w _ _ _ T C sT huv ht) L hm

theorem reachable_shape (F : GroupHash) (P T : List ℕ) (j : ℕ) (hj : j≤topIndex (build F P T)) :
    BothShapes (lvl (build F P T) j) := by
  let B:=build F P T
  have hn : B≠[] := by apply buildFrom_ne_nil
  have hj' : j<B.length := by change j≤B.length-1 at hj; have := List.length_pos_iff.mpr hn; omega
  have hmem : lvl B j ∈ B := by simpa [lvl,List.getD_eq_getElem?_getD,List.getElem?_eq_getElem hj'] using List.getElem_mem hj'
  obtain ⟨hp,ht⟩ := root_shapes P T
  exact all_shapes F _ _ _ _ _ _ _ _ _ _ _ hp ht _ hmem

end ExactPatternStream.Formal84CompletenessProof

namespace ExactPatternStream.Formal84SoundProof
open ExactPatternStream Formal84CompletenessProof

private theorem det_of_observed (F : GroupHash) (L D : Level) (adj : Adjacent F L D)
    (s : BothShapes L) (obs : Observed L) : Determines L.g (pforest L) (tforest L) := by
  intro p hp hpg t ht he
  have hj : p<L.hatPt.length := by rwa [adj.pnodes]
  have hk : t<L.hatTt.length := by rwa [adj.tnodes]
  have equal:=obs p t hpg hj hk (by
    rw [adj.pnodes,adj.tnodes]
    simpa [pforest,tforest,List.getD_eq_getElem?_getD,List.getElem?_eq_getElem (show p<(paddedNodes _ _ _ _ _ _ _).length from hp),
      List.getElem?_eq_getElem (show t<(paddedNodes _ _ _ _ _ _ _).length from ht)] using he)
  have ppad:=padded_labels L.P L.AP L.u L.v L.c L.i L.w adj.distinct (s.1.noMarkers L.i)
  have tpad:=padded_labels L.T L.AT L.u L.v L.c L.i L.w adj.distinct (s.2.noMarkers L.i)
  rw [adj.ppadding,adj.tpadding,←ppad,←tpad] at equal
  change (labels (pforest L)).getD p default=(labels (tforest L)).getD t default at equal
  simpa [labels,List.getD_eq_getElem?_getD,List.getElem?_eq_getElem hp,List.getElem?_eq_getElem ht] using equal

private theorem one_reverse (F : GroupHash) (L D : Level) (adj : Adjacent F L D) (s : BothShapes L)
    (hhead : L.Res≠[]→RawHead L.Res) (obs : Observed L) (k : ℕ) (hk : k∈D.Mi)
    (him : Implication20 L D k) (x : ℕ) (hx : x∈L.UT) (hj : L.jump x=k) :
    x∈L.Mi ∧ L.γ (L.e x)=D.γ (D.e k) := by
  let H:=pforest L
  let V:=tforest L
  let g:=L.g
  let w:=L.w
  let np:=H.length/g
  let m:=np-1
  let d:=np*g
  let q:=(k+m)*g
  let R:=rightPart L
  let b:=q+R.length
  let tail:=leavesOf L.stackT
  let old:=L.Res
  let Y:=leavesOf V++tail
  let r:=txtImage L
  have facts:=parent_facts F L D adj
  have plen : D.P.length=np := facts.plen
  have cmi : D.mi=m := by unfold Level.mi; rw [plen]
  have rlen : D.Res=leavesOf R++old := facts.remainder
  have txt : D.Tbar=Y := facts.text
  have hw : D.w=w*g := facts.width
  have scale : (k+D.mi)*D.w=q*w := by rw [cmi,hw]; dsimp [q]; ring
  have endD : D.e k=q*w+(leavesOf R++old).length := by simp only [Level.e,scale,rlen]
  obtain ⟨ha,hl,hfit,hscan⟩:=hk
  have hpad:=him hl
  change slice L.hatT (k*g) ((k+D.mi)*g)=slice L.hatP g (D.P.length*g) at hpad
  rw [cmi,plen,adj.tpadding,adj.ppadding,←padded_labels L.T L.AT L.u L.v L.c L.i L.w adj.distinct (s.2.noMarkers L.i),
    ←padded_labels L.P L.AP L.u L.v L.c L.i L.w adj.distinct (s.1.noMarkers L.i)] at hpad
  have hdete : Determines g H V := det_of_observed F L D adj s obs
  have wp : ∀ t∈H,t.leaves.length=w := expanded_width _ _ _ _ s.1.width
  have wt' : ∀ t∈V,t.leaves.length=w := expanded_width _ _ _ _ s.2.width
  have lH : H.length=padRho (labels L.P) L.AP L.u L.c L.v (labels L.P).length := by simp [H,pforest,paddedNodes,expand,labels]
  have lV : V.length=r (labels L.T).length := by simp [V,tforest,paddedNodes,expand,labels,r,txtImage]
  have span : g≤(labels L.P).length := by simpa [labels,g] using adj.span
  have hH : g≤H.length := by
    have e:=(rho_strict (labels L.P) L.AP L.u L.c L.v).monotone span
    rw [adj.first,←lH] at e; exact e
  rw [endD,txt] at hfit
  rw [scale,endD,txt,rlen] at hscan
  obtain ⟨start,finish,whole,scan,endCoord⟩:=complete_padded_suffix H V old tail w g k
    (by dsimp [g,Level.g]; omega) hH hdete wp wt' s.2.remainder hpad hfit hscan
  change k*g≤b at start
  change b≤V.length at finish
  change slice (labels H) g H.length=slice (labels V) (k*g) b at whole
  change (Y.drop (b*w)).take old.length=old at scan
  change q*w+(leavesOf R++old).length=b*w+old.length at endCoord
  have he:=preimage_coordinate F L D adj hx hj
  change r (x+L.c+1)=k*g at he
  have ppad : labels H=(pad (labels L.P) L.AP L.u L.c L.v (.marker L.i)).1 :=
    padded_labels L.P L.AP L.u L.v L.c L.i L.w adj.distinct (s.1.noMarkers L.i)
  have tpad : labels V=(pad (labels L.T) L.AT L.u L.c L.v (.marker L.i)).1 :=
    padded_labels L.T L.AT L.u L.v L.c L.i L.w adj.distinct (s.2.noMarkers L.i)
  rw [ppad,tpad,lH,←he] at whole
  obtain ⟨hq,raw,hb,hmin⟩:=recover_main (labels L.P) (labels L.T) L.AP L.AT L.u L.v (.marker L.i) L.c x b
    adj.distinct (s.1.noMarkers L.i) (s.2.noMarkers L.i) span adj.word hx adj.first (he.trans_le start)
      (finish.trans_eq lV) whole
  let stop:=x+L.mi
  have qlen : stop≤L.T.length := by simpa [stop,Level.mi,labels] using hq
  have h0 : r 0=0 := by unfold r txtImage padRho; cases trigOcc (labels L.T) L.AT L.u L.c L.v <;> simp [padShift]
  have hb' : b≤r stop := by simpa [stop,r,txtImage,labels,Level.mi] using hb
  have hm' : ∀ j<stop,r j<b := by simpa [stop,r,txtImage,labels,Level.mi] using hmin
  obtain ⟨ok,eqres,γ⟩:= recover_endpoint L.T r tail old L.i w stop b (rho_strict ..) h0 s.2.width qlen hb' hm' s.1.remainder hhead scan
  have tbar : L.Tbar=leavesOf L.T++tail := leaves_append ..
  have high : D.e k=b*w+old.length := endD.trans endCoord
  have bits := (of_decide_eq_true (List.mem_filter.mp hx).2).2
  have hP : L.mi+1=L.P.length := by have hsp:=adj.span; unfold Level.g at hsp; unfold Level.mi; omega
  refine ⟨⟨⟨by dsimp [stop] at qlen; omega,bits⟩,?_,?_,?_⟩,?_⟩
  · rw [hP]; simpa [stop,labels,Level.mi] using raw
  · rwa [tbar]
  · simpa only [Level.e,tbar,slice,Nat.add_sub_cancel_left,stop,w,old] using eqres
  · simp only [Level.γ,tbar,txt,high,slice,List.drop_zero,Nat.sub_zero]
    exact congrArg List.length γ

theorem reverse_descent (F : GroupHash) (P T : List ℕ) (hm : 1≤P.length) (hmn : P.length≤T.length)
    (hn : T.length≤2*P.length) :
    let B:=build F P T
    ∀ i<topIndex B, ∀ y∈(lvl B (i+1)).Mi, Implication20 (lvl B i) (lvl B (i+1)) y →
      (∃ x∈(lvl B i).UT, (lvl B i).jump x=y) ∧ ∀ x∈(lvl B i).UT, (lvl B i).jump x=y →
        x∈(lvl B i).Mi ∧ (lvl B i).γ ((lvl B i).e x)=(lvl B (i+1)).γ ((lvl B (i+1)).e y) := by
  dsimp only
  intro i hi y hy h
  have a:=adjacent F P T i hi
  exact ⟨preimage F _ _ a y hy.1,one_reverse F _ _ a (reachable_shape F P T i hi.le)
    (residual_head F P T hm hmn hn i hi.le) (equal_leaf_labels F P T hm hmn hn i hi) y hy h⟩

end ExactPatternStream.Formal84SoundProof

open ExactPatternStream

theorem solution (F : GroupHash) (P T : List ℕ) (hm : 1 ≤ P.length) (hmn : P.length ≤ T.length)
    (hn : T.length ≤ 2 * P.length) :
    let B := build F P T
    ∀ i < topIndex B, ∀ y ∈ (lvl B (i + 1)).Mi, Implication20 (lvl B i) (lvl B (i + 1)) y →
      (∃ x ∈ (lvl B i).UT, (lvl B i).jump x = y) ∧
      ∀ x ∈ (lvl B i).UT, (lvl B i).jump x = y →
        x ∈ (lvl B i).Mi ∧
          (lvl B i).γ ((lvl B i).e x) = (lvl B (i + 1)).γ ((lvl B (i + 1)).e y) := by
  exact Formal84SoundProof.reverse_descent F P T hm hmn hn
