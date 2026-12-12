-- Prove2me | solution 1 for TwinWidthI.GridThm.theorem_5_4
-- status  : ACCEPTED   (prove)
-- author  : @Jie Luo
-- created : 2026-12-12T14:41:28.514646+00:00
-- url     : https://prove2.me/submissions/79ee2287-366a-40c4-a296-cb1433be9725

import Theorems.hex_bd.hex_4c.Thm_TwinWidthI_GridThm_row_types_le
import Theorems.hex_b5.hex_b1.Thm_TwinWidthI_GridThm_lemma_5_2
import Theorems.hex_cb.hex_1e.Thm_TwinWidthI_GridThm_lemma_5_7
import Theorems.hex_48.hex_66.Thm_TwinWidthI_GridThm_theorem_5_4_first
set_option autoImplicit false
set_option maxHeartbeats 1000000
noncomputable section
open Finset Classical TwinWidthI.GridThm TwinWidthI.BoolWidth
namespace TGrid
abbrev Part (n : ℕ) := Finpartition (univ : Finset (Fin n))
variable {A : Type*} {n m : ℕ} {M : Matrix (Fin n) (Fin m) A}
  {R : Part n} {C : Part m} {f : ℕ → Finset (Fin n)} {g : ℕ → Finset (Fin m)}
  {k : ℕ}

lemma mixed_mono {U U' : Finset (Fin n)} {V V' : Finset (Fin m)}
    (h : IsMixed M U V) (hu : U ⊆ U') (hv : V ⊆ V') : IsMixed M U' V' :=
  ⟨fun a => h.1 (fun _ p _ q _ r => a _ (hu p) _ (hu q) _ (hv r)),
   fun a => h.2 (fun _ p _ q _ r => a _ (hu p) _ (hv q) _ (hv r))⟩

lemma trans_mixed (M : Matrix (Fin n) (Fin m) A) (U : Finset (Fin n)) (V : Finset (Fin m)) :
    IsMixed M.transpose V U ↔ IsMixed M U V := by
  unfold IsMixed IsHorizontal IsVertical
  simp only [Matrix.transpose_apply]
  constructor
  · rintro ⟨a,b⟩
    exact ⟨fun h => b (fun j hj i hi u hu => h i hi u hu j hj),
      fun h => a (fun j hj v hv i hi => h i hi j hj v hv)⟩
  · rintro ⟨a,b⟩
    exact ⟨fun h => b (fun i hi j hj v hv => h j hj v hv i hi),
      fun h => a (fun i hi u hu j hj => h j hj i hi u hu)⟩

variable {d : ℕ}
lemma trans_col (M : Matrix (Fin n) (Fin m) A) (R : Part n) (U : Finset (Fin m)) :
    mixedValueCol M.transpose U R = mixedValueRow M R U := by
  unfold mixedValueCol mixedValueRow
  congr 2 <;> ext <;> rw [mem_filter,mem_filter] <;> simp only [IsMixedCutRow,IsMixedCutCol,trans_mixed]

lemma trans_row (M : Matrix (Fin n) (Fin m) A) (C : Part m) (U : Finset (Fin n)) :
    mixedValueRow M.transpose C U = mixedValueCol M U C := by
  unfold mixedValueCol mixedValueRow
  congr 2 <;> ext <;> rw [mem_filter,mem_filter] <;> simp only [IsMixedCutRow,IsMixedCutCol,trans_mixed]

lemma trans_mv (h : MixedValueLE M R C d) : MixedValueLE M.transpose C R d := by
  simpa only [MixedValueLE,trans_col,trans_row] using And.intro h.2 h.1
    -- simplify the goal by transposition

end TGrid
namespace TGrid
variable {A : Type*} {n m : ℕ} {M : Matrix (Fin n) (Fin m) A} {R R' : Part n} {C C' : Part m}
  {d a : ℕ}

def agrees (M : Matrix (Fin n) (Fin m) A) (R : Part n) (C : Part m) : Setoid (Fin n) where
  r i j := R.part i = R.part j ∧
    ∀ y, ¬ IsMixed M (R.part i) (C.part y) → M i y = M j y
  iseqv := by
    refine ⟨fun _ => ⟨rfl,fun _ _ => rfl⟩,?_,?_⟩
    · rintro i j ⟨e,h⟩
      exact ⟨e.symm,fun y hy => (h y (e.symm ▸ hy)).symm⟩
    rintro i j k ⟨e,h⟩ ⟨f,g⟩
    exact ⟨e.trans f,fun y hy => (h y hy).trans (g y (e ▸ hy))⟩

def fine (M : Matrix (Fin n) (Fin m) A) (R : Part n) (C : Part m) : Part n :=
  Finpartition.ofSetoid (agrees M R C)

lemma same {i j : Fin n} :
    (fine M R C).part i = (fine M R C).part j ↔ R.part i = R.part j ∧
    ∀ y, ¬ IsMixed M (R.part i) (C.part y) → M i y = M j y := by
  rw [eq_comm,← (fine M R C).mem_part_iff_part_eq_part (mem_univ j) (mem_univ i)]
  exact Finpartition.mem_part_ofSetoid_iff_rel

lemma le_of_parts {P Q : Part n} (h : ∀ i j, P.part i = P.part j → Q.part i = Q.part j) :
    P ≤ Q := by
  intro X hx
  obtain ⟨i,hi⟩ := P.nonempty_of_mem_parts hx
  refine ⟨Q.part i,Q.part_mem.mpr (mem_univ i),fun j hj => ?_⟩
  exact (Q.mem_part_iff_part_eq_part (mem_univ _) (mem_univ _)).mpr (h j i
    ((P.part_eq_of_mem hx hj).trans (P.part_eq_of_mem hx hi).symm))

lemma subset_part {P Q : Part n} (h : P ≤ Q) (i : Fin n) : P.part i ⊆ Q.part i := by
  obtain ⟨X,hX,u⟩ := h (P.part_mem.mpr (mem_univ i))
  rw [Q.part_eq_of_mem hX (u (P.mem_part_self.mpr (mem_univ _)))]
  exact u

lemma below : fine M R C ≤ R := le_of_parts (fun _ _ h => (same.mp h).1)

lemma fine_mono (hr : R ≤ R') (hc : C ≤ C') : fine M R C ≤ fine M R' C' := by
  apply le_of_parts
  intro i j e
  obtain ⟨eq,agree⟩ := same.mp e
  apply same.mpr
  refine ⟨?_,fun y hy => agree _ (fun m => hy (mixed_mono m (subset_part hr i) (subset_part hc y)))⟩
  exact (R'.mem_part_iff_part_eq_part (mem_univ _) (mem_univ _)).mp
    (subset_part hr j ((R.mem_part_iff_part_eq_part (mem_univ _) (mem_univ _)).mpr eq))

def Cap (P Q : Part n) (a : ℕ) := ∀ X ∈ Q.parts, (X.image P.part).card ≤ a

lemma img_le {α β γ : Type*} [DecidableEq β] [DecidableEq γ]
    {s : Finset α} {f : α → β} {g : α → γ}
    (h : ∀ i ∈ s, ∀ j ∈ s, g i = g j → f i = f j) :
    (s.image f).card ≤ (s.image g).card := by
  by_cases e : s.Nonempty
  · let l (y : γ) := if hy : y ∈ s.image g then (mem_image.mp hy).choose else e.choose
    refine le_trans (b:=((s.image g).image (fun y => f (l y))).card) (card_le_card ?_) card_image_le
    intro b hb
    obtain ⟨i,hi,rfl⟩ := mem_image.mp hb
    have hg := mem_image_of_mem g hi
    refine mem_image.mpr ⟨g i,hg,?_⟩
    unfold l
    rw [dif_pos hg]
    exact h _ (mem_image.mp hg).choose_spec.1 _ hi (mem_image.mp hg).choose_spec.2
  simp [not_nonempty_iff_eq_empty.mp e]

lemma fine_cap [Fintype A] (hm : 1 ≤ m) (hr : IsDivision R) (hc : IsDivision C)
    (hv : MixedValueLE M R C d) : Cap (fine M R C) R (Fintype.card A ^ (d+1)) := by
  intro X hX
  refine le_trans ?_ (row_types_le hm M R C hr hc d hv X hX)
  apply img_le
  intro i hi j hj h
  apply same.mpr
  rw [R.part_eq_of_mem hX hi,R.part_eq_of_mem hX hj]
  exact ⟨rfl,fun y hy => congrFun h ⟨y,hy⟩⟩

lemma change_le (h : IsMergeStep R R' ∨ R' = R) : R ≤ R' := by
  rcases h with ⟨X,hX,Y,hY,_,he⟩|rfl
  · intro Z hz
    rw [he]
    by_cases zx : Z = X
    · exact ⟨_,mem_insert_self ..,zx ▸ subset_union_left⟩
    by_cases zy : Z = Y
    · exact ⟨_,mem_insert_self ..,zy ▸ subset_union_right⟩
    exact ⟨Z,mem_insert_of_mem (mem_erase.mpr ⟨zy,mem_erase.mpr ⟨zx,hz⟩⟩),Subset.refl _⟩
  exact le_rfl

lemma change_cap {P : Part n} (ha : Cap P R a) (h : IsMergeStep R R' ∨ R' = R) :
    Cap P R' (2*a) := by
  intro Z hz
  rw [two_mul]
  rcases h with ⟨X,hX,Y,hY,_,he⟩|rfl
  · rw [he,mem_insert] at hz
    rcases hz with rfl|h
    · rw [image_union]
      exact (card_union_le ..).trans (Nat.add_le_add (ha _ hX) (ha _ hY))
    exact (ha Z (mem_erase.mp (mem_erase.mp h).2).2).trans (Nat.le_add_right ..)
  exact (ha Z hz).trans (Nat.le_add_right ..)

lemma cap_refines {P Q S : Part n} (hp : P ≤ Q) (hq : Q ≤ S) (hc : Cap P S a) :
    KRefines a P Q := by
  refine ⟨hp,?_⟩
  intro Y hy
  obtain ⟨Z,hz,l⟩ := hq hy
  apply le_trans _ (hc _ hz)
  apply card_le_card
  intro X hx
  obtain ⟨u,v⟩ := mem_filter.mp hx
  obtain ⟨x,mx⟩ := P.nonempty_of_mem_parts u
  exact mem_image.mpr ⟨_,l (v mx),P.part_eq_of_mem u mx⟩


end TGrid
set_option autoImplicit false
set_option maxHeartbeats 1000000
noncomputable section
open Finset Classical TwinWidthI.GridThm TwinWidthI.BoolWidth
namespace TGrid
variable {A : Type*} {n m : ℕ} {M : Matrix (Fin n) (Fin m) A} {R R' : Part n} {C C' : Part m}
  {d a : ℕ}

lemma coarsen {P Q : Part n} (cap : Cap P Q a) (S : Finset (Finset (Fin n))) (hs : S ⊆ Q.parts)
    (T : Finset (Finset (Fin n))) (ht : T ⊆ P.parts)
    (h : ∀ X ∈ T, ∃ Y ∈ S, X ⊆ Y) : T.card ≤ S.card*a := by
  let F (Y : Finset (Fin n)) := Y.image P.part
  have l : T ⊆ S.biUnion F := by
    intro X hx
    obtain ⟨Y,hy,xy⟩ := h _ hx
    obtain ⟨x,hx'⟩ := P.nonempty_of_mem_parts (ht hx)
    exact mem_biUnion.mpr ⟨_,hy,mem_image.mpr ⟨_,xy hx',P.part_eq_of_mem (ht hx) hx'⟩⟩
  exact (card_le_card l).trans (card_biUnion_le.trans
    ((sum_le_card_nsmul S (fun y => (F y).card) a (fun Y hy => cap _ (hs hy))).trans (by rw [smul_eq_mul])))

lemma distinct_bound (hv : MixedValueLE M R C d) (hc : Cap (fine M.transpose C R) C a)
    {X : Finset (Fin n)} (hx : X ∈ (fine M R C).parts) :
    #{Y ∈ (fine M.transpose C R).parts | ¬ ZoneConst M X Y} ≤ d*a := by
  obtain ⟨U,hu,xu⟩ := (below (M:=M) (R:=R) (C:=C)) hx
  let S := C.parts.filter (fun V => IsMixed M U V)
  have sz : S.card ≤ d := (Nat.le_add_right _ _).trans (hv.2 U hu)
  refine le_trans (coarsen hc S (filter_subset ..) _ (filter_subset ..) ?_) (Nat.mul_le_mul_right _ sz)
  intro Y hy
  obtain ⟨hp,hb⟩ := mem_filter.mp hy
  obtain ⟨V,hv,yv⟩ := (below (M:=M.transpose) (R:=C) (C:=R)) hp
  refine ⟨V,mem_filter.mpr ⟨hv,?_⟩,yv⟩
  by_contra h
  apply hb
  intro i hi i' hi' j hj j' hj'
  have e := same.mp (((fine M R C).part_eq_of_mem hx hi).trans
    ((fine M R C).part_eq_of_mem hx hi').symm)
  have f := same.mp (((fine M.transpose C R).part_eq_of_mem hp hj).trans
    ((fine M.transpose C R).part_eq_of_mem hp hj').symm)
  exact (e.2 j (by rwa [R.part_eq_of_mem hu (xu hi),C.part_eq_of_mem hv (yv hj)])).trans
    (f.2 i' (by rwa [trans_mixed,R.part_eq_of_mem hu (xu hi'),C.part_eq_of_mem hv (yv hj)]))

lemma fine_error (hv : MixedValueLE M R C d) (hr : Cap (fine M R C) R a)
    (hc : Cap (fine M.transpose C R) C a) :
    ErrorLE M (fine M R C) (fine M.transpose C R) (d*a) := by
  refine ⟨fun _ hx => distinct_bound hv hc hx,?_⟩
  intro Y hy
  refine le_trans (card_le_card ?_) (distinct_bound (trans_mv hv) hr hy)
  intro X hx
  obtain ⟨p,q⟩ := mem_filter.mp hx
  exact mem_filter.mpr ⟨p,fun h => q (fun i hi u hu j hj v hv => h j hj v hv i hi u hu)⟩

lemma rstep (cap : Cap (fine M R C) R a) (h : IsMergeStep R R' ∨ R' = R)
    (h' : IsMergeStep C C' ∨ C' = C) : KRefines (2*a) (fine M R C) (fine M R' C') :=
  cap_refines (fine_mono (change_le h) (change_le h')) below (change_cap cap h)

lemma final_step {P : Part n} (hr : R.parts.card ≤ 1) (hp : P ≤ R) (cap : Cap P R a) :
    KRefines (2*a) P ⊤ := by
  have c := coarsen cap R.parts (Subset.refl _) P.parts (Subset.refl _) (fun _ hx => hp hx)
  refine ⟨fun _ hx => (show P ≤ ⊤ from le_top) hx,fun _ _ => (card_filter_le ..).trans (c.trans ?_)⟩
  exact Nat.mul_le_mul_right _ (by omega)

lemma finebot (M : Matrix (Fin n) (Fin m) A) : fine M ⊥ ⊥ = ⊥ := bot_unique below

lemma top_small (n : ℕ) : (⊤ : Part n).parts.card ≤ 1 := by
  exact card_le_one.mpr (fun _ hx _ hy => Finpartition.parts_top_subsingleton _ hx hy)

lemma top_error (M : Matrix (Fin n) (Fin m) A) (hd : 1 ≤ d) : ErrorLE M ⊤ ⊤ d :=
  ⟨fun _ _ => (card_filter_le ..).trans ((top_small m).trans hd),
   fun _ _ => (card_filter_le ..).trans ((top_small n).trans hd)⟩
end TGrid

set_option autoImplicit false
set_option maxHeartbeats 1200000
noncomputable section
open Finset Classical TwinWidthI.GridThm TwinWidthI.BoolWidth
namespace TGrid
variable {A : Type*} [Fintype A] {n m : ℕ} {M : Matrix (Fin n) (Fin m) A}
  {d a : ℕ}

def close {n N : ℕ} (R : Fin (N+1) → Part n) : Fin (N+1+1) → Part n :=
  Fin.snoc (α:=fun _ => Part n) R ⊤
lemma close_at {N : ℕ} (R : Fin (N+1) → Part n) (i : Fin (N+1)) : close R i.castSucc = R i :=
  Fin.snoc_castSucc .. 
lemma close_last {N : ℕ} (R : Fin (N+1) → Part n) : close R (Fin.last (N+1)) = ⊤ :=
  Fin.snoc_last .. 

lemma close_step {N : ℕ} (R : Fin (N+1) → Part n)
    (h : ∀ i : Fin N, KRefines a (R i.castSucc) (R i.succ))
    (last : KRefines a (R (Fin.last N)) ⊤) (i : Fin (N+1)) :
    KRefines a (close R i.castSucc) (close R i.succ) := by
  cases i using Fin.lastCases with
  | last => rw [close_at,Fin.succ_last,close_last]; exact last
  | cast j => rw [close_at,Fin.succ_castSucc,close_at]; exact h j

lemma rough {t : ℕ} (hn : 1 ≤ n) (hm : 1 ≤ m) (ht : 1 ≤ t) (h : MixedFree M t)
    (hd : d = ⌊2*cMT t⌋₊) (ha : a = Fintype.card A ^ (d+1)) (hp : 1 ≤ d*a) :
    MatTwinWidthLE M (2*a * (d*a)) := by
  obtain ⟨N,R,C,r0,c0,rn,cn,hs,hg⟩ := lemma_5_7 n m t ht hn hm M h
  rw [← hd] at hg
  let P (i : Fin (N+1)) := fine M (R i) (C i)
  let Q (i : Fin (N+1)) := fine M.transpose (C i) (R i)
  have pr (i) : Cap (P i) (R i) a := by
    rw [ha]; exact fine_cap hm (hg i).1 (hg i).2.1 (hg i).2.2
  have pc (i) : Cap (Q i) (C i) a := by
    rw [ha]; exact fine_cap hn (hg i).2.1 (hg i).1 (trans_mv (hg i).2.2)
  have rr (i : Fin N) : IsMergeStep (R i.castSucc) (R i.succ) ∨ R i.succ = R i.castSucc :=
    (hs i).imp And.left And.left
  have cc (i : Fin N) : IsMergeStep (C i.castSucc) (C i.succ) ∨ C i.succ = C i.castSucc :=
    (hs i).symm.imp And.right And.right
  apply lemma_5_2 M (2*a) (d*a) (N+1) (close P) (close Q)
  · rw [← Fin.castSucc_zero,close_at]; simp only [P,r0,c0,finebot]
  · rw [← Fin.castSucc_zero,close_at]; simp only [Q,r0,c0,finebot]
  · rw [close_last]; exact top_small _
  · rw [close_last]; exact top_small _
  · exact close_step P (fun i => rstep (pr _) (rr i) (cc i)) (final_step rn below (pr _))
  · exact close_step Q (fun i => rstep (pc _) (cc i) (rr i)) (final_step cn below (pc _))
  intro i
  cases i using Fin.lastCases with
  | last => rw [close_last,close_last]; exact top_error M hp
  | cast i =>
    rw [close_at,close_at]
    exact fine_error (hg i).2.2 (pr i) (pc i)

lemma pos_c (t : ℕ) : 1 ≤ 2 * cMT t := by
  have ht : 1 ≤ ((t:ℝ)+1)^2 := one_le_pow₀ (by simp)
  have hu : 1 ≤ (2:ℝ)^(4*t) := one_le_pow₀ (by norm_num)
  unfold cMT
  nlinarith [one_le_mul_of_one_le_of_one_le ht hu]

lemma num (b t : ℕ) (hb : 1 ≤ b) (hd : d = ⌊2*cMT t⌋₊) (ha : a = b ^ (d+1)) :
    2*a * (d*a) ≤ ⌊4 * cMT t * (b:ℝ) ^ (4 * cMT t + 2)⌋₊ := by
  have p := pos_c t
  have l : (d:ℝ) ≤ 2*cMT t := hd.symm ▸ Nat.floor_le (by linarith)
  apply Nat.le_floor
  rw [ha,show 2*b^(d+1)*(d*b^(d+1)) = 2*d*b^((d+1)+(d+1)) by rw [pow_add]; ring]
  push_cast only [Nat.cast_mul,Nat.cast_pow,Nat.cast_ofNat]
  apply mul_le_mul (by linarith) _ (by positivity) (by linarith)
  rw [← Real.rpow_natCast]
  apply Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast hb)
  push_cast
  linarith

lemma second {t : ℕ} (hn : 1 ≤ n) (hm : 1 ≤ m) (ht : 1 ≤ t) (h : MixedFree M t) :
    MatTwinWidthLE M ⌊4 * cMT t * (Fintype.card A : ℝ) ^ (4 * cMT t + 2)⌋₊ := by
  let d := ⌊2*cMT t⌋₊
  let a := Fintype.card A ^ (d+1)
  let : Nonempty A := ⟨M ⟨0,hn⟩ ⟨0,hm⟩⟩
  have hb : 1 ≤ Fintype.card A := Fintype.card_pos
  have pd : 1 ≤ d := Nat.le_floor (by simpa using pos_c t)
  have pa : 1 ≤ a := Nat.one_le_pow _ _ hb
  obtain ⟨N,R,C,r0,c0,rn,cn,hs,he⟩ := rough hn hm ht h (rfl : d = _) (rfl : a = _)
    (one_le_mul_of_one_le_of_one_le pd pa)
  have l := num _ _ hb (rfl : d = ⌊2*cMT t⌋₊) (rfl : a = _)
  exact ⟨N,R,C,r0,c0,rn,cn,hs,fun i => ⟨fun X hx => ((he i).1 X hx).trans l,
    fun Y hy => ((he i).2 Y hy).trans l⟩⟩

end TGrid
theorem solution {A : Type*} [Fintype A] [DecidableEq A] (n m t : ℕ) (hn : 1 ≤ n)
    (hm : 1 ≤ m) (M : Matrix (Fin n) (Fin m) A) :
    (TwinOrdered M t → MixedFree M (2 * t + 2)) ∧
    (1 ≤ t → MixedFree M t →
      MatTwinWidthLE M ⌊4 * cMT t * (Fintype.card A : ℝ) ^ (4 * cMT t + 2)⌋₊) := ⟨theorem_5_4_first M t,TGrid.second hn hm⟩
