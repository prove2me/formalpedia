-- Prove2me | solution 1 for ExactPatternStream.lemma_5_2
-- status  : ACCEPTED   (prove)
-- author  : @cecece
-- created : 2026-12-02T21:05:56.560158+00:00
-- url     : https://prove2.me/submissions/14a653b1-63a5-4797-9ee2-9806b398c587

import Mathlib
import Definitions.hex_37.hex_0d.Def_ExactPatternStream_Strings
import Definitions.hex_35.hex_14.Def_ExactPatternStream_Pad
import Definitions.hex_aa.hex_a9.Def_ExactPatternStream_ParseTree
import Definitions.hex_c2.hex_9e.Def_ExactPatternStream_Build
import Theorems.hex_0d.hex_4d.Thm_ExactPatternStream_lemma_4_7

namespace ExactPatternStream.CompleteSizes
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

end ExactPatternStream.CompleteSizes

namespace ExactPatternStream.CompletenessProof
open ExactPatternStream CompleteSizes

theorem top_cons (a : Level) (B : List Level) (h : B ≠ []) :
    lvl (a::B) (topIndex (a::B))=lvl B (topIndex B) := by
  cases B with
  | nil => contradiction
  | cons b bs => simp [lvl,topIndex,List.getD]

private def Stops (B : List Level) : Prop :=
  (lvl B (topIndex B)).c=(lvl B (topIndex B)).mi

private theorem stops_aux (F : GroupHash) (fuel i w : ℕ) (P : List ParseTree)
    (AP : List Bool) (T : List ParseTree) (AT : List Bool) (RP RT sP sT : List ParseTree)
    (hf : P.length ≤ fuel) : Stops (buildFrom F fuel i w P AP T AT RP RT sP sT) := by
  induction fuel generalizing i w P AP T AT RP RT sP sT with
  | zero =>
    have hP : P=[] := List.length_eq_zero_iff.mp (by omega)
    subst P; rfl
  | succ f ih =>
    rw [buildFrom]
    dsimp only
    split_ifs with h₁ h₂
    · simpa [Stops,topIndex,lvl,lastLevel,Level.mi,labels,List.getD] using
        (show 0=P.length-1 by simp only [labels,List.length_map] at h₁; omega)
    · simpa [Stops,topIndex,lvl,lastLevel,Level.mi,List.getD,labels] using h₂
    · unfold Stops
      rw [top_cons _ _ (by apply buildFrom_ne_nil)]
      apply ih
      obtain ⟨hc,hspan,huv⟩ := trigger_parameters (labels P) h₁ h₂
      have h := parent_length F i w _ (runLength (labels P) ((labels P).getD 1 default)) _ P AP huv
      simp only [labels,List.length_map] at hspan
      by_contra! hh
      have ht := Nat.mul_le_mul (by omega : 3≤runLength (labels P) ((labels P).getD 1 default)+2) hh
      omega

theorem terminal_run (F : GroupHash) (P T : List ℕ) :
    let B := build F P T
    (lvl B (topIndex B)).c=(lvl B (topIndex B)).mi := by
  apply stops_aux
  simp

/-- These are the three occurrence invariants in the proof of Lemma 5.2. -/
def Tracks (m a : ℕ) (L : Level) (x : ℕ) : Prop :=
  x∈occSet L ∧ L.e x≤L.Tbar.length ∧
    slice L.Tbar ((x+L.mi)*L.w) (L.e x)=L.Res ∧ L.γ (L.e x)=a+m

private theorem map_slice {A C : Type} (f : A → C) (x : List A) (a b : ℕ) :
    slice (x.map f) a b=(slice x a b).map f := by simp [slice]

theorem accept_tracked {β : Type*} [DecidableEq β] (F : GroupHash) (fR : List Leaf → β)
    (P T : List ℕ) (a x : ℕ) (h : let B:=build F P T; Tracks P.length a (lvl B (topIndex B)) x) :
    (a:ℤ)∈matchSet F fR P T := by
  let B := build F P T
  let L := lvl B (topIndex B)
  have hc : L.c=L.mi := terminal_run F P T
  obtain ⟨⟨hx,ha,he⟩,_,hres,hγ⟩ := h
  apply Finset.mem_image.mpr
  refine ⟨x,Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega),ha,?_,?_⟩,?_⟩
  · change slice (labels L.T) x (x+L.c)=slice (labels L.P) 1 (L.c+1)
    rw [hc]; simpa only [labels,map_slice] using congrArg (List.map ParseTree.label) he
  · apply congrArg fR
    change slice L.Tbar ((x+L.c)*L.w) ((x+L.c)*L.w+L.Res.length)=L.Res
    rw [hc]; exact hres
  · change (L.γ ((x+L.c)*L.w+L.Res.length):ℤ)-P.length=a
    rw [hc]
    change (L.γ (L.e x):ℤ)-P.length=a
    rw [hγ]; omega

end ExactPatternStream.CompletenessProof

namespace ExactPatternStream.CompletenessProof
open ExactPatternStream
open CompleteSizes

private def First (P T : List ℕ) (L : Level) : Prop :=
  L.P=(.base Leaf.guard false :: P.map (fun a => ParseTree.base (.sym a) true)) ∧
  L.T=T.map (fun a => ParseTree.base (.sym a) true) ∧
  L.AT=List.replicate (T.length+1) true ∧ L.stackP=[] ∧ L.stackT=[] ∧ L.w=1

private theorem first_level (F : GroupHash) (P T : List ℕ) : First P T (lvl (build F P T) 0) := by
  unfold build
  rw [buildFrom]
  dsimp only
  split_ifs <;> exact ⟨rfl,rfl,rfl,rfl,rfl,rfl⟩

theorem initial_track (F : GroupHash) (P T : List ℕ) {a : ℕ} (h : a∈occ P T) :
    Tracks P.length a (lvl (build F P T) 0) a := by
  let L := lvl (build F P T) 0
  obtain ⟨hp,ht,hA,hRP,hRT,hw⟩ := first_level F P T
  change L.P=_ at hp
  change L.T=_ at ht
  change L.AT=_ at hA
  change L.stackP=[] at hRP
  change L.stackT=[] at hRT
  change L.w=1 at hw
  have he := (Finset.mem_filter.mp h).2
  change slice T a (a+P.length)=P at he
  have hlen := congrArg List.length he
  simp [slice] at hlen
  have ha := (Finset.mem_range.mp (Finset.mem_filter.mp h).1)
  have hEnd : a+P.length ≤ T.length := by omega
  have hm : L.mi=P.length := by simp [Level.mi,hp]
  have hr : L.Res=[] := by simp [Level.Res,hRP,leavesOf]
  have htbar : L.Tbar=T.map Leaf.sym := by
    have aux (Z : List ℕ) : Z.flatMap (fun a => [Leaf.sym a])=Z.map Leaf.sym := by
      induction Z with | nil => rfl | cons x xs ih => simp [ih]
    simp [aux,Level.Tbar,ht,hRT,leavesOf,List.flatMap_map,Function.comp_def,ParseTree.leaves]
  have he' : L.e a=a+P.length := by simp [Level.e,hm,hw,hr]
  have htlen : L.Tbar.length=T.length := by simp [htbar]
  change Tracks P.length a L a
  refine ⟨⟨?_,?_,?_⟩,?_,?_,?_⟩
  · simp [ht]; omega
  · simp [hA,List.getD_eq_getElem?_getD,show a<T.length+1 by omega]
  · have hh : (P.map (fun a => ParseTree.base (.sym a) true)).take P.length=P.map (fun a => ParseTree.base (.sym a) true) := List.take_of_length_le (by simp)
    simpa [hm,ht,hp,slice,hh] using congrArg (List.map (fun a => ParseTree.base (.sym a) true)) he
  · omega
  · simp [he',hm,hw,hr,slice]
  · have htake : min (a+P.length) T.length=a+P.length := Nat.min_eq_left hEnd
    have hf : erase ((T.map Leaf.sym).take (a+P.length)) .hash=(T.map Leaf.sym).take (a+P.length) := by
      apply List.filter_eq_self.mpr
      intro y hy
      obtain ⟨z,_,rfl⟩ := List.mem_map.mp (List.mem_of_mem_take hy)
      simp
    simpa [Level.γ,he',htbar,slice,hf,htake]

/-- The only hypothesis is the one-level transport of a tracked genuine occurrence.
Its conclusion is exactly public Lemma 5.2, for all choices of either hash. -/
theorem complete_of_transport (F : GroupHash) (P T : List ℕ)
    (step : let B:=build F P T; ∀ a∈occ P T, ∀ i<topIndex B, ∀ x,
      Tracks P.length a (lvl B i) x → Tracks P.length a (lvl B (i+1)) ((lvl B i).jump x))
    {β : Type*} [DecidableEq β] (fR : List Leaf → β) :
    ∀ a∈occ P T, (a:ℤ)∈matchSet F fR P T := by
  let B := build F P T
  intro a ha
  have path (j : ℕ) (hj : j ≤ topIndex B) : ∃ x, Tracks P.length a (lvl B j) x := by
    induction j with
    | zero => exact ⟨a,initial_track F P T ha⟩
    | succ j ih =>
      obtain ⟨x,hx⟩ := ih (by omega)
      exact ⟨_,step a ha j (show j<topIndex B by omega) x hx⟩
  obtain ⟨x,hx⟩ := path _ le_rfl
  exact accept_tracked F fR P T a x hx

end ExactPatternStream.CompletenessProof

namespace ExactPatternStream.CompletenessProof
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

end ExactPatternStream.CompletenessProof

namespace ExactPatternStream.CompletenessProof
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

end ExactPatternStream.CompletenessProof

namespace ExactPatternStream.CompletenessProof
open ExactPatternStream

theorem zip_slice {A C : Type*} (X : List A) (Y : List C) (a b : ℕ) :
    slice (X.zip Y) a b = (slice X a b).zip (slice Y a b) := by
  simp [slice,List.zip,List.drop_zipWith,List.take_zipWith]

/-- At corresponding active trigger boundaries, the entire tree payload and each annotation
agree after padding, including the interior of groups and the terminal residual fragment. -/
theorem zipped_continuation (P T : List ParseTree) (A C : List Bool) (u v : Label)
    (c a b n i w : ℕ) (huv : u≠v) (hc : 0<c)
    (hfP : Label.marker i∉labels P) (hfT : Label.marker i∉labels T)
    (hA : A.length=P.length+1) (hC : C.length=T.length+1)
    (ha : c+1 ≤ a) (hb : c+1 ≤ b) (haL : a+n ≤ P.length) (hbL : b+n ≤ T.length)
    (hp : slice P a (a+n)=slice T b (b+n)) (hB : slice A a (a+n)=slice C b (b+n))
    (hU : slice (labels P) (a-c-1) a=List.replicate c u++[v])
    (hV : slice (labels T) (b-c-1) b=List.replicate c u++[v])
    (hac : A.getD (a-c-1) false=true) (hac' : C.getD (b-c-1) false=true) :
    let r:=padRho (labels P) A u c v
    let t:=padRho (labels T) C u c v
    let P' := (pad (labels P) A u c v (.marker i)).2.zip (expand P r (.padding i w))
    let T' := (pad (labels T) C u c v (.marker i)).2.zip (expand T t (.padding i w))
    slice P' (r a) (r (a+n))=slice T' (t b) (t (b+n)) := by
  let Z := Label.marker i
  let r:=padRho (labels P) A u c v
  let t:=padRho (labels T) C u c v
  have hlen (S : List ParseTree) : (labels S).length=S.length := by simp [labels]
  have hlab : slice (labels P) a (a+n)=slice (labels T) b (b+n) := by
    simpa [slice,labels] using congrArg (List.map ParseTree.label) hp
  have hA' := hA.trans (congrArg (·+1) (hlen P).symm)
  have hC' := hC.trans (congrArg (·+1) (hlen T).symm)
  have hp' := haL.trans_eq (hlen P).symm
  have ht' := hbL.trans_eq (hlen T).symm
  have rel := relative_rho (labels P) (labels T) A C u v Z c a b n huv hc hfP hfT
    hA' hC' ha hb hp' ht' hlab hB hU hV hac hac'
  have ex := expand_aligned P T r t (.padding i w) (rho_strict ..) (rho_strict ..) a b n haL hbL hp rel
  have an := (ExactPatternStream.lemma_4_7 (labels P) (labels T) A C u v Z c huv hc hfP hfT hA' hC'
    a (a+n) b (b+n) ha (by omega) hp' hb (by omega) ht' hlab hB hU hV hac hac').2
  let AP := (pad (labels P) A u c v Z).2
  let AT := (pad (labels T) C u c v Z).2
  change slice AP (r a) (r (a+n)+1)=slice AT (t b) (t (b+n)+1) at an
  have hrel : r (a+n)-r a=t (b+n)-t b := rel n le_rfl
  have hr := (rho_strict (labels P) A u c v).monotone (show a ≤ a+n by omega)
  have ht := (rho_strict (labels T) C u c v).monotone (show b ≤ b+n by omega)
  change r a ≤ r (a+n) at hr
  change t b ≤ t (b+n) at ht
  have ann : slice AP (r a) (r (a+n))=slice AT (t b) (t (b+n)) := by
    have hh := congrArg (List.take (r (a+n)-r a)) an
    have ha' : r (a+n)-r a  ≤  r (a+n)+1-r a := by omega
    have hb' : r (a+n)-r a  ≤  t (b+n)+1-t b := by omega
    simp only [slice,List.take_take,Nat.min_eq_left ha',Nat.min_eq_left hb'] at hh
    simpa only [slice,hrel] using hh
  dsimp only
  rw [zip_slice,zip_slice,ex]
  exact congrArg (fun l : List Bool => l.zip _) ann

end ExactPatternStream.CompletenessProof

namespace ExactPatternStream.CompletenessProof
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

end ExactPatternStream.CompletenessProof

namespace ExactPatternStream.CompletenessProof
open ExactPatternStream

theorem leaves_append (P T : List ParseTree) : leavesOf (P++T)=leavesOf P ++ leavesOf T := by
  simp [leavesOf]

theorem prefix_split {A : Type*} (s : List A) (i j : ℕ) (h : i ≤ j) :
    s.take j=s.take i++slice s i j := by
  unfold slice
  rw [← List.take_add, Nat.add_sub_of_le h]

theorem position_split (S : List ParseTree) (r : ℕ → ℕ) (h : StrictMono r)
    (pad : ParseTree) (q : ℕ) (hq : q<S.length) :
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

end ExactPatternStream.CompletenessProof

namespace ExactPatternStream.CompletenessProof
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

end ExactPatternStream.CompletenessProof

namespace ExactPatternStream.CompletenessProof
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

end ExactPatternStream.CompletenessProof

namespace ExactPatternStream.CompletenessProof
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

end ExactPatternStream.CompletenessProof

namespace ExactPatternStream.CompletenessProof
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

end ExactPatternStream.CompletenessProof

namespace ExactPatternStream.CompletenessProof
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

end ExactPatternStream.CompletenessProof

namespace ExactPatternStream.CompletenessProof
open ExactPatternStream

theorem ann_slice {w : ℕ} {S stack : List ParseTree} {A : List Bool} (h : Shape w S A stack)
    (a n : ℕ) (hs : a+n ≤ S.length) : slice A a (a+n)=(slice S a (a+n)).map nodeAnn := by
  have hl := h.annotationSize
  have la : (slice A a (a+n)).length=n := by simp [slice]; omega
  have ls : (slice S a (a+n)).length=n := by simp [slice]; omega
  apply List.ext_getElem (by rw [la,List.length_map,ls])
  intro j hj _
  rw [la] at hj
  have hv := h.annotated (a+j) (by omega)
  simpa [slice,List.getD_eq_getElem?_getD,List.getElem?_eq_getElem (show a+j<A.length by omega)] using hv

private theorem omit_prefix {G : Type*} (S T : List G) (a b l k : ℕ)
    (hk : k ≤ l) (he : slice S a (a+l)=slice T b (b+l)) :
    slice S (a+k) (a+l)=slice T (b+k) (b+l) := by
  have h := congrArg (List.drop k) he
  simpa [slice,List.drop_take,List.drop_drop,show a+l-(a+k)=l-k by omega,show b+l-(b+k)=l-k by omega] using h

/-- The positions and copies at one actual trigger. The equal fragment starts immediately
after the trigger. Its endpoints include any marker run emitted by that trigger. -/
theorem align_step {P T sP sT : List ParseTree} {A C : List Bool} {w : ℕ}
    (hP : Shape w P A sP) (hT : Shape w T C sT) (i x c : ℕ) (u v : Label)
    (hne : u≠v) (hc : 0<c) (hsize : c+2 ≤ P.length)
    (hword : slice (labels P) 1 (c+2)=List.replicate c u++[v])
    (h0 : A.getD 0 false=false) (ha : A.getD 1 false=true) (ht : C.getD x false=true)
    (hx : x+(P.length-1) ≤ T.length) (he : slice P 1 P.length=slice T x (x+(P.length-1))) :
    let g:=c+2
    let Z:=payload P A i w u c v
    let W:=payload T C i w u c v
    let r:=padRho (labels T) C u c v
    let k:=r (x+c+1)/g
    let e:=r (x+(P.length-1))
    g ≤ Z.length ∧ e ≤ W.length ∧ (paddedBits T C i u c v).getD (k*g) false=true ∧
    k*g+(Z.length-g)=e ∧ slice Z g Z.length=slice W (k*g) e := by
  let g:=c+2
  let m:=P.length-1
  let n:=P.length-g
  let Z:=payload P A i w u c v
  let W:=payload T C i w u c v
  let p:=padRho (labels P) A u c v
  let r:=padRho (labels T) C u c v
  let k:=r (x+c+1)/g
  have hlen (S : List ParseTree) : (labels S).length=S.length := by simp [labels]
  have hm : 1+m=P.length := by dsimp [m,g] at *; omega
  have he' : slice P 1 (1+m)=slice T x (x+m) := by rwa [hm]
  have heL : slice (labels P) 1 (labels P).length=slice (labels T) x (x+((labels P).length-1)) := by
    simpa [slice,labels] using congrArg (List.map ParseTree.label) he
  obtain ⟨triggerP,triggerT⟩ := trigger_of_match _ _ A C u v c x hword
    (by simpa [labels] using hsize) ha ht (by simpa [labels] using hx) heL
  have pstart : p g=g := first_trigger_image _ _ _ _ _ triggerP h0
  obtain ⟨hd,active⟩ := trigger_boundary _ _ u v (.marker i) c x hne triggerT
  have kr : k*g=r (x+c+1) := Nat.div_mul_cancel hd
  have endP : p P.length=Z.length := by
    have h := (payload_spec P A i w u c v hne).2.1
    simpa [paddedNodes,expand,Z,p,labels] using h.symm
  have endT : r T.length=W.length := by
    have h := (payload_spec T C i w u c v hne).2.1
    simpa [paddedNodes,expand,W,r,labels] using h.symm
  have hg : g ≤ Z.length := by rw [← endP,← pstart]; exact (rho_strict ..).monotone hsize
  have hn : g+n=P.length := by dsimp [g,n]; omega
  have hn' : x+c+1+n=x+m := by dsimp [g,n,m]; omega
  have heA := (ann_slice hP 1 m hm.le).trans ((congrArg (List.map nodeAnn) he').trans (ann_slice hT x m hx).symm)
  have hsuf {G : Type} (S V : List G) (h : slice S 1 (1+m)=slice V x (x+m)) :
      slice S g (g+n)=slice V (x+c+1) (x+c+1+n) := by
    have h' := omit_prefix S V 1 x m (c+1) (by dsimp [m]; omega) h
    rw [hn,hn']
    rwa [hm,show 1+(c+1)=g by dsimp [g]; omega,show x+(c+1)=x+c+1 by omega] at h'
  have tu : slice (labels T) x (x+c+1)=List.replicate c u++[v] := (of_decide_eq_true (List.mem_filter.mp triggerT).2).1
  have aa : g-c-1=1 := by dsimp [g]; omega
  have ab : x+c+1-c-1=x := by omega
  have hz := zipped_continuation P T A C u v c g (x+c+1) n i w hne hc (hP.noMarkers i) (hT.noMarkers i)
    hP.annotationSize hT.annotationSize (by dsimp [g]; omega) (by omega) (by rw [hn]) (by rw [hn']; exact hx)
    (hsuf P T he') (hsuf A C heA) (by rwa [aa]) (by rwa [ab]) (by rwa [aa]) (by rwa [ab])
  change slice Z (p g) (p (g+n))=slice W (r (x+c+1)) (r (x+c+1+n)) at hz
  rw [hn,hn',endP,pstart,← kr] at hz
  have hb : r (x+m) ≤ W.length := ((rho_strict ..).monotone hx).trans_eq endT
  have hk : k*g ≤ r (x+m) := by rw [kr]; apply (rho_strict ..).monotone; dsimp [m]; omega
  have hl := congrArg List.length hz
  simp only [slice,List.length_take,List.length_drop] at hl
  refine ⟨hg,hb,?_,(show k*g+(Z.length-g)=r (x+m) by omega),hz⟩
  change (paddedBits T C i u c v).getD (k*g) false=true
  rw [kr]; exact active

end ExactPatternStream.CompletenessProof

namespace ExactPatternStream.CompletenessProof
open ExactPatternStream

def view (P T : List ParseTree) (A C : List Bool) (sP sT : List ParseTree) (w : ℕ) : Level :=
  lastLevel 0 w 0 P A T C [] [] sP sT

theorem next_track {P T sP sT : List ParseTree} {A C : List Bool} {w : ℕ}
    (hP : Shape w P A sP) (hT : Shape w T C sT) (F : GroupHash) (i x c m a : ℕ) (u v : Label)
    (hne : u≠v) (hc : 0<c) (hg : c+2 ≤ P.length)
    (hword : slice (labels P) 1 (c+2)=List.replicate c u++[v])
    (h0 : A.getD 0 false=false) (h1 : A.getD 1 false=true)
    (htrack : Tracks m a (view P T A C sP sT w) x) :
    let p:=padGroup F i w u c v P A
    let t:=padGroup F i w u c v T C
    let k:=padRho (labels T) C u c v (x+c+1)/(c+2)
    Tracks m a (view p.2.2.2.2.1 t.2.2.2.2.1 p.2.2.2.2.2.1 t.2.2.2.2.2.1
      (p.2.2.2.2.2.2++sP) (t.2.2.2.2.2.2++sT) (w*(c+2))) k := by
  let g:=c+2
  let Z:=payload P A i w u c v
  let W:=payload T C i w u c v
  let H:=paddedNodes T C i w u c v
  let r:=padRho (labels T) C u c v
  let k:=r (x+c+1)/g
  let s:=P.length-1
  let q:=x+s
  let m':=Z.length/g-1
  let par:=parentNode F i u v c
  let R:=tailNodes Z g
  let Rt:=tailNodes W g
  let old:=leavesOf sP
  let tail:=leavesOf sT
  let L:=view P T A C sP sT w
  obtain ⟨⟨hx,active,he⟩,bound,hs,hr⟩ := htrack
  change slice T x (x+s)=slice P 1 (s+1) at he
  have hp1 : s+1=P.length := by dsimp [s]; omega
  rw [hp1] at he
  have hlen := congrArg List.length he
  simp [slice] at hlen
  have hq : q ≤ T.length := by dsimp [q,s]; change x ≤ T.length at hx; omega
  obtain ⟨hgZ,hEnd,hact,offset,copy⟩ := align_step hP hT i x c u v hne hc hg hword h0 h1 active hq he.symm
  change g ≤ Z.length at hgZ
  change r q ≤ W.length at hEnd
  change k*g+(Z.length-g)=r q at offset
  change slice Z g Z.length=slice W (k*g) (r q) at copy
  have hqZ : 1 ≤ Z.length/g := (Nat.le_div_iff_mul_le (by dsimp [g]; omega)).mpr (by simpa using hgZ)
  have heOff : (m'+1)*g ≤ Z.length := by dsimp [m']; rw [Nat.sub_add_cancel hqZ]; exact Nat.div_mul_le_self _ _
  obtain ⟨groups,rest⟩ := groups_and_remainder par Z W g k (by dsimp [g]; omega) hgZ
    (offset.le.trans hEnd) (offset ▸ copy)
  change slice (chunks par Z g) 1 (1+m')=slice (chunks par W g) k (k+m') at groups
  change slice Z ((m'+1)*g) Z.length=slice W ((k+m')*g) (k*g+(Z.length-g)) at rest
  rw [offset] at rest
  have hm' : m'+1=Z.length/g := Nat.sub_add_cancel hqZ
  have rlen : R.length=Z.length-(m'+1)*g := by simp [R,tailNodes,slice,hm']
  have hl : (k+m')*g+R.length=r q := by
    rw [← offset,Nat.add_mul,rlen,Nat.add_mul,one_mul]
    rw [Nat.add_mul,one_mul] at heOff
    omega
  have hWH : W.map Prod.snd=H := (payload_spec T C i w u c v hne).2.2
  have rest' : slice H ((k+m')*g) (r q)=R := by
    rw [← hWH]
    simpa [R,tailNodes,hm',slice] using congrArg (List.map Prod.snd) rest.symm
  have hzero : r 0=0 := by
    dsimp [r,padRho]
    cases trigOcc (labels T) C u c v <;> simp [padShift]
  have hold : ((leavesOf T++tail).drop (q*w)).take old.length=old := by
    simpa only [view,lastLevel,Level.e,Level.mi,Level.Res,Level.Tbar,slice,leaves_append,
      Nat.add_sub_cancel_left,old,q,s,tail] using hs
  obtain ⟨hebound,hres,herase⟩ := residual_step T r (rho_strict ..) hzero tail old R i w q ((k+m')*g)
    hq hP.remainder.le hT.width hold hl rest'
  have cover : leavesOf (chunks par W g) ++ leavesOf Rt = leavesOf H := by
    rw [← hWH]; exact covered_leaves F i u v c W
  have total : leavesOf (chunks par W g ++ (Rt++sT))=leavesOf H++tail := by
    simp only [leaves_append,← List.append_assoc,cover,tail]
  have Psz : (chunks par Z g).length=Z.length/g := by simp [chunks]
  have Tsz : (chunks par W g).length=W.length/g := by simp [chunks]
  have hk : k ≤ W.length/g := (Nat.le_div_iff_mul_le (by dsimp [g]; omega)).mpr (by omega)
  have ac : (groupedBits (paddedBits T C i u c v) (W.length/g) g).getD k false=true := by
    simpa [groupedBits,List.getD_eq_getElem?_getD,show k<W.length/g+1 by omega] using hact
  let e:=((k+m')*g)*w+(leavesOf R++old).length
  have mulEq : (k+m')*(w*g)=((k+m')*g)*w := by ring
  change Tracks m a (view (chunks par Z g) (chunks par W g) _ _ (R++sP) (Rt++sT) (w*g)) k
  unfold Tracks occSet Level.e Level.mi Level.Res Level.Tbar Level.γ view lastLevel
  dsimp only
  simp only [Psz,Tsz,total,leaves_append]
  refine ⟨⟨hk,ac,?_⟩,?_,?_,?_⟩
  · simpa only [Nat.add_comm 1 m'] using groups.symm
  · change (k+m')*(w*g)+(leavesOf R++old).length ≤ (leavesOf H++tail).length
    rw [mulEq]; exact hebound
  · change slice (leavesOf H++tail) ((k+m')*(w*g)) ((k+m')*(w*g)+(leavesOf R++old).length)=leavesOf R++old
    rw [mulEq]; exact hres
  · simp only [Level.Tbar,total]
    change (erase (slice (leavesOf H++tail) 0 ((k+m')*(w*g)+(leavesOf R++old).length)) .hash).length=_
    rw [mulEq]; simp only [slice,List.drop_zero,Nat.sub_zero]
    rw [show erase ((leavesOf H++tail).take e) .hash = erase ((leavesOf T++tail).take (q*w+old.length)) .hash from herase]
    simpa only [view,lastLevel,Level.γ,Level.e,Level.mi,Level.Res,Level.Tbar,slice,List.drop_zero,
      Nat.sub_zero,leaves_append,old,q,s,tail] using hr

end ExactPatternStream.CompletenessProof

namespace ExactPatternStream.CompletenessProof
open ExactPatternStream CompleteSizes

private theorem aux (F : GroupHash) (fuel i w m a x : ℕ) (P T : List ParseTree) (A C : List Bool)
    (RP RT sP sT : List ParseTree) (hP : Shape w P A sP) (hT : Shape w T C sT)
    (h0 : A.getD 0 false=false) (h1 : A.getD 1 false=true)
    (h : Tracks m a (view P T A C sP sT w) x) :
    let B:=buildFrom F fuel i w P A T C RP RT sP sT
    ∃ k, Tracks m a (lvl B (topIndex B)) k := by
  dsimp only
  induction fuel generalizing i w x P T A C RP RT sP sT with
  | zero => exact ⟨x,h⟩
  | succ fuel ih =>
    rw [buildFrom]
    dsimp only
    split_ifs with hl hstop
    · exact ⟨x,h⟩
    · exact ⟨x,h⟩
    · rw [top_cons _ _ (by apply buildFrom_ne_nil)]
      let ls:=labels P
      let u:=ls.getD 1 default
      let c:=runLength ls u
      let v:=ls.getD (c+1) default
      let g:=c+2
      let p:=padGroup F i w u c v P A
      let t:=padGroup F i w u c v T C
      let Z:=payload P A i w u c v
      let D:=paddedBits P A i u c v
      obtain ⟨hc,hg,huv⟩ := trigger_parameters ls hl hstop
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
      have next := next_track hP hT F i x c m a u v huv hc hgs hword h0 h1 h
      exact ih _ _ _ _ _ _ _ _ _ _ _ (groups_shape F i w u c v P A sP huv hP)
        (groups_shape F i w u c v T C sT huv hT) hzero hone next

private theorem root_shapes (P T : List ℕ) :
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

theorem complete {β : Type*} [DecidableEq β] (F : GroupHash) (fR : List Leaf → β) (P T : List ℕ)
    (_hm : 1 ≤ P.length) (_hmn : P.length ≤ T.length) (_hn : T.length ≤ 2*P.length) :
    ∀ a∈occ P T, (a:ℤ)∈matchSet F fR P T := by
  intro a ha
  obtain ⟨hp,ht⟩ := root_shapes P T
  have h := initial_track F P T ha
  have hh : Tracks P.length a (view (.base Leaf.guard false::P.map (fun b => ParseTree.base (.sym b) true))
      (T.map (fun b => ParseTree.base (.sym b) true)) (false::List.replicate (P.length+1) true)
      (List.replicate (T.length+1) true) [] [] 1) a := by
    unfold build at h
    rw [buildFrom] at h
    dsimp only at h
    split_ifs at h <;> exact h
  obtain ⟨k,hk⟩ := aux F (P.length+2) 0 1 P.length a a _ _ _ _ [] [] [] [] hp ht rfl
    (by simp [List.getD]) hh
  exact accept_tracked F fR P T a k hk

end ExactPatternStream.CompletenessProof

open ExactPatternStream

theorem solution {β : Type*} [DecidableEq β] (F : GroupHash) (fR : List Leaf → β) (P T : List ℕ)
    (hm : 1 ≤ P.length) (hmn : P.length ≤ T.length) (hn : T.length ≤ 2 * P.length) :
    ∀ a ∈ occ P T, (a : ℤ) ∈ matchSet F fR P T := by
  exact CompletenessProof.complete F fR P T hm hmn hn
