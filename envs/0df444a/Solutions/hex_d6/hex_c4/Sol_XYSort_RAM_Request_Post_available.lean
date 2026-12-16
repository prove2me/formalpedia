-- Prove2me | solution 1 for XYSort.RAM.Request.Post.available
-- status  : ACCEPTED   (prove)
-- author  : @orz
-- created : 2026-12-16T09:53:15.292619+00:00
-- url     : https://prove2.me/submissions/7e5b11ee-0e12-43a8-a1b0-fcbe45a442a0

import Definitions.hex_5f.hex_c9.Def_XYSortInterfaces

-- Solutions.BlockMatrix
section
namespace XYSort.Blocks
open Finset
open scoped Classical
variable {G : Type} {M n H k a b q : ℕ}
namespace Plan
variable (A : Plan M G)
def coordBlock (H : ℕ) : A.Coord → ℕ
  | .inl j => blockNo (A.cuts H) (A.bin j)
  | .inr x => blockNo (A.cuts H) x.1.val

theorem coordBlock_eq {x : A.Coord} (hx : x ∈ A.cols H a b) : A.coordBlock H x = b := by
  rcases mem_union.mp hx with hj₀ | hi₀
  · obtain ⟨j,hj,rfl⟩ := mem_image.mp hj₀
    exact (mem_filter.mp hj).2
  obtain ⟨i,hi,hx⟩ := mem_biUnion.mp hi₀
  obtain ⟨r,_,hx⟩ := mem_biUnion.mp hx
  obtain ⟨j,_,rfl⟩ := mem_image.mp hx
  exact (mem_filter.mp hi).2

end Plan
namespace Valid
end Valid
end XYSort.Blocks
namespace XYSort.Blocks.Plan
end XYSort.Blocks.Plan
end

-- Solutions.LightRoot
section
namespace XYSort
theorem rootCeil_bounds {n p : ℕ} (hn : 16 ≤ n) (hp : 8 ≤ p) :
    0 < rootCeil n p ∧ n ≤ (rootCeil n p)^p ∧
    (rootCeil n p - 1)^p < n ∧ (rootCeil n p)^4 ≤ n := by
  have hs : n ≤ (rootCeil n p)^p := by
    have h : n ≤ (rootCeil n p)^(p-1+1) := Nat.find_spec (root_ex n (p-1))
    rw [Nat.sub_add_cancel (by omega : 1 ≤ p)] at h
    exact h
  have hr : 0 < rootCeil n p := by
    by_contra! hz
    rw [Nat.eq_zero_of_le_zero hz, zero_pow (show p ≠ 0 by omega)] at hs
    omega
  have hl : (rootCeil n p - 1)^p < n := by
    have h := Nat.find_min (root_ex n (p-1)) (show rootCeil n p - 1 < rootCeil n p by omega)
    rw [Nat.sub_add_cancel (by omega : 1 ≤ p)] at h
    exact lt_of_not_ge h
  refine ⟨hr,hs,hl,?_⟩
  by_cases h : rootCeil n p ≤ 2
  · exact (Nat.pow_le_pow_left h 4).trans hn
  · have e : 2 ≤ rootCeil n p - 1 := by omega
    calc
      _ ≤ (2*(rootCeil n p - 1))^4 := Nat.pow_le_pow_left (by omega) _
      _ ≤ ((rootCeil n p - 1)*(rootCeil n p - 1))^4 :=
        Nat.pow_le_pow_left (Nat.mul_le_mul_right _ e) _
      _ = (rootCeil n p - 1)^8 := by ring
      _ ≤ _ := (Nat.pow_le_pow_right (by omega) hp).trans hl.le

end XYSort
end

-- Solutions.Compress
section
namespace XYSort.Signed
open Finset
variable {n M : ℕ} {α : Type} [Fintype α]
theorem sum_compress {R : Type} [AddCommMonoid R] (U : Finset α)
    (f : α → R) (hz : ∀ i, i ∉ U → f i = 0) :
    ∑ i, f (coordOf U i) = ∑ i, f i := by
  rw [show (∑ i, f (coordOf U i)) = ∑ i : U, f i from
    U.equivFin.symm.sum_comp (fun i => f i),Finset.sum_coe_sort]
  exact (sum_subset (subset_univ U) (fun x _ => hz x))

end XYSort.Signed
end

-- Solutions.RadixSize
section
namespace XYSort
variable (P : Program) {n m k : ℕ}
/-- One more bit than the floor logarithm strictly dominates the input
size. Repeating that group of bits gives the program's radix. -/
theorem radix_lower (n : ℕ) : (n+1)^(P.factor+1) < radix P n := by
  rw [radix,Nat.mul_comm (P.factor+1),Nat.pow_mul]
  exact Nat.pow_lt_pow_left (Nat.lt_pow_of_log_lt (by decide) (Nat.lt_succ_self _))
    (Nat.succ_ne_zero _)

theorem radix_power_lt (n : ℕ) {a : ℕ} (ha : a ≤ P.factor + 1) :
    n^a < radix P n := by
  exact (Nat.pow_le_pow_left (Nat.le_succ n) a).trans_lt
    ((Nat.pow_le_pow_right (Nat.succ_pos _) ha).trans_lt (radix_lower P n))

end XYSort
end

-- Solutions.BlockDrawLaw
section
namespace XYSort.RAM.BlockDraw
open Finset Filter
variable {n M : ℕ} {F : Family M}
theorem off_next (n : ℕ) (F : Family M) (i : Fin F.ℓ) :
    off n F (i.val+1)=off n F i.val+count n F i := by
  have eq : (univ.filter fun j : Fin F.ℓ => j.val < i.val+1) =
      insert i (univ.filter fun j : Fin F.ℓ => j.val < i.val) := by
    ext j; simp only [mem_insert,mem_filter,mem_univ,true_and,Fin.ext_iff];omega
  unfold off; rw [eq,sum_insert (by simp),add_comm]

theorem off_le (n : ℕ) (F : Family M) (i : ℕ) : off n F i ≤ ∑ j, count n F j :=
  sum_le_sum_of_subset (filter_subset _ _)

theorem cap_bound (n : ℕ) : cut n + capacity n = n^2 := by unfold cut capacity cut; omega

theorem Bounds.endpos (b : Bounds n F) (i : Fin F.ℓ) :
    off n F i.val + count n F i ≤ capacity n := by
  rw [← off_next]; exact (off_le _ _ _).trans b.fits

end XYSort.RAM.BlockDraw
end

-- Solutions.DecodeWord
section
namespace XYSort.RAM
variable {n : ℕ} (P : Program) (X Y : Fin n → ℝ)
noncomputable def calculate (tape : ℕ → Fin (radix P n)) (s : Data) : List Prim → Data
  | [] => s
  | p :: ps => calculate (dropTape tape 1) (p.eval P X Y s (tape 0)) ps

theorem straight_exec (ps : List Prim) (tape : ℕ → Fin (radix P n)) (s : Data) :
    Exec P X Y tape (straight ps) s ps.length (calculate P X Y tape s ps) := by
  induction ps generalizing s tape with
  | nil => exact .skip
  | cons p ps ih =>
    rw [List.length_cons,Nat.add_comm]
    exact .seq (.prim p) (ih _ _)

end XYSort.RAM
end

-- Solutions.RangeLoop
section
namespace XYSort.RAM
open Finset
/-- Prefix cost, counting the guard, increment and jump in each iteration.
The final unsuccessful guard and exit jump add two further instructions. -/
def rangeCost (bodyCost : ℕ → ℕ) (m : ℕ) : ℕ :=
  (∑ i ∈ range m, bodyCost i) + 3*m

theorem rangeCost_succ (c : ℕ → ℕ) (i : ℕ) :
    rangeCost c (i+1) = rangeCost c i + c i + 3 := by
  unfold rangeCost
  rw [sum_range_succ]
  omega

theorem rangeCost_const (c m : ℕ) : rangeCost (fun _ => c) m = (c+3)*m := by
  simp [rangeCost]
  ring

variable {n cur last one base m : ℕ}
  (P : Program) (X Y : Fin n → ℝ)
/-- A loop invariant may include arbitrary conditions on registers and
memory. Body runtimes can vary with data and tape, with per-index bounds. -/
theorem exec_range_bounds (tape : ℕ → Fin (radix P n)) (s : Data)
    (body : Cmd) (I : ℕ → Data → Prop) (lo hi : ℕ → ℕ)
    (diff : cur ≠ last) (diff' : cur ≠ one)
    (pos : 0 < base+m) (space : base+m < radix P n)
    (start : s.reg cur = base) (stop : s.reg last = base+m-1) (unit : s.reg one = 1)
    (init : I 0 s)
    (body_ok : ∀ i < m, ∀ (a : Data) (w : ℕ → Fin (radix P n)),
      a.reg cur = base+i → a.reg last = base+m-1 → a.reg one = 1 → I i a →
      ∃ t b, Exec P X Y w body a t b ∧ lo i ≤ t ∧ t ≤ hi i ∧
        b.reg cur = base+i ∧ b.reg last = base+m-1 ∧ b.reg one = 1 ∧
        I (i+1) (b.write (radix P n) cur (base+i+1))) :
    ∃ t z, Exec P X Y tape (rangeLoop cur last one body) s t z ∧
      rangeCost lo m + 2 ≤ t ∧ t ≤ rangeCost hi m + 2 ∧
      z.reg cur = base+m ∧ z.reg last = base+m-1 ∧ z.reg one = 1 ∧ I m z := by
  have go (remaining i : ℕ) (he : i+remaining = m)
      (a : Data) (w : ℕ → Fin (radix P n))
      (hc : a.reg cur = base+i) (hl : a.reg last = base+m-1)
      (ho : a.reg one = 1) (inv : I i a) :
      ∃ t z, Exec P X Y w (rangeLoop cur last one body) a t z ∧
        rangeCost lo m + 2 ≤ rangeCost lo i + t ∧
        rangeCost hi i + t ≤ rangeCost hi m + 2 ∧
        z.reg cur = base+m ∧ z.reg last = base+m-1 ∧ z.reg one = 1 ∧ I m z := by
    induction remaining generalizing i a w with
    | zero =>
      rw [Nat.add_zero] at he
      subst i
      exact ⟨2,a,.whileFalse (by omega),le_rfl,le_rfl,hc,hl,ho,inv⟩
    | succ remaining ih =>
      obtain ⟨t,b,hb,low,high,bc,bl,bo,bI⟩ :=
        body_ok i (by omega) a (dropTape w 1) hc hl ho inv
      let d := b.write (radix P n) cur (base+i+1)
      have hinc : base+i+1 < radix P n := by omega
      have dc : d.reg cur = base+(i+1) := by
        rw [← Nat.add_assoc]
        simp [d,Data.write,Nat.mod_eq_of_lt hinc]
      have dl : d.reg last = base+m-1 := by simp [d,Data.write,diff.symm,bl]
      have do' : d.reg one = 1 := by simp [d,Data.write,diff'.symm,bo]
      have bodyExec : Exec P X Y (dropTape w 1) (.seq body (.bin cur .add cur one)) a (t+1) d := by
        apply Exec.seq hb
        change Exec _ _ _ _ _ _ _ (b.write _ _ _)
        rw [show base+i+1 = b.reg cur + b.reg one by rw [bc,bo]]
        exact .prim (.bin cur .add cur one)
      obtain ⟨u,z,hz,hlo,hhi,post⟩ := ih (i+1) (by omega) d
        (dropTape w (1+(t+1)+1)) dc dl do' bI
      rw [rangeCost_succ] at hlo hhi
      exact ⟨_,z,.whileTrue (by omega) bodyExec hz,by omega,by omega,post⟩
  simpa [rangeCost] using go m 0 (by omega) s tape start stop unit init

/-- Constant-cost loop body, with exact total running time. -/
theorem exec_range (tape : ℕ → Fin (radix P n)) (s : Data)
    (body : Cmd) (I : ℕ → Data → Prop) (cost : ℕ)
    (diff : cur ≠ last) (diff' : cur ≠ one)
    (pos : 0 < base+m) (space : base+m < radix P n)
    (start : s.reg cur = base) (stop : s.reg last = base+m-1) (unit : s.reg one = 1)
    (init : I 0 s)
    (body_ok : ∀ i < m, ∀ (a : Data) (w : ℕ → Fin (radix P n)),
      a.reg cur = base+i → a.reg last = base+m-1 → a.reg one = 1 → I i a →
      ∃ b, Exec P X Y w body a cost b ∧
        b.reg cur = base+i ∧ b.reg last = base+m-1 ∧ b.reg one = 1 ∧
        I (i+1) (b.write (radix P n) cur (base+i+1))) :
    ∃ z, Exec P X Y tape (rangeLoop cur last one body) s ((cost+3)*m+2) z ∧
      z.reg cur = base+m ∧ z.reg last = base+m-1 ∧ z.reg one = 1 ∧ I m z := by
  have step (i) (h : i < m) (a : Data) (w : ℕ → Fin (radix P n))
      (hc : a.reg cur = base+i) (hl : a.reg last = base+m-1)
      (ho : a.reg one = 1) (inv : I i a) := body_ok i h a w hc hl ho inv
  obtain ⟨t,z,hz,hlo,hhi,post⟩ := exec_range_bounds P X Y tape s body I
    (fun _ => cost) (fun _ => cost) diff diff' pos space start stop unit init (by
      intro i h a w hc hl ho inv
      obtain ⟨b,hb,rest⟩ := step i h a w hc hl ho inv
      exact ⟨_,b,hb,le_rfl,le_rfl,rest⟩)
  rw [rangeCost_const] at hlo hhi
  exact ⟨z,le_antisymm hhi hlo ▸ hz,post⟩

end XYSort.RAM
end

-- Solutions.MergeInterface
section
namespace XYSort.RAM.MS
variable {n : ℕ}
def Frame (s z : Data) (u l : ℕ) : Prop :=
  ∀ i, i < u ∨ u+l ≤ i → z.mem i = s.mem i

end XYSort.RAM.MS
end

-- Solutions.CountDown
section
namespace XYSort.RAM.Count
/-- Invariant I describes memory after processing all indices at least i.
Registers 0, 1, 9 and the parameter registers from 22 on are protected. -/
theorem exec_descend {n : ℕ} (P : Program) (X Y : Fin n → ℝ)
    (tape : ℕ → Fin (radix P n)) (s : Data) (src m : ℕ) (body : Cmd) (cost : ℕ)
    (I : ℕ → (ℕ → ℕ) → Prop)
    (one : s.reg 1 = 1) (zero : s.reg 9 = 0)
    (start : s.reg src = m) (fit : m < radix P n) (init : I m s.mem)
    (step : ∀ i < m, ∀ (a : Data) (w : ℕ → Fin (radix P n)),
      a.reg 2 = i → (∀ j, j < 2 ∨ j = 9 ∨ 21 < j → a.reg j = s.reg j) → I (i+1) a.mem →
      ∃ b, Exec P X Y w body a cost b ∧ b.reg 2 = i ∧
        (∀ j, j < 2 ∨ j = 9 ∨ 21 < j → b.reg j = a.reg j) ∧ I i b.mem) :
    ∃ z, Exec P X Y tape (descend src body) s ((cost+3)*m+3) z ∧
      (∀ j, j < 2 ∨ j = 9 ∨ 21 < j → z.reg j = s.reg j) ∧ I 0 z.mem := by
  let loop := Cmd.whileLE 1 2 (.seq (.bin 2 .sub 2 1) body)
  have go (i : ℕ) (hi : i ≤ m) (a : Data) (w : ℕ → Fin (radix P n))
      (atI : a.reg 2 = i) (keep : ∀ j, j < 2 ∨ j = 9 ∨ 21 < j → a.reg j = s.reg j)
      (inv : I i a.mem) :
      ∃ z, Exec P X Y w loop a ((cost+3)*i+2) z ∧
        (∀ j, j < 2 ∨ j = 9 ∨ 21 < j → z.reg j = s.reg j) ∧ I 0 z.mem := by
    have one' := (keep 1 (by decide)).trans one
    induction i generalizing a w with
    | zero => exact ⟨a,.whileFalse (by omega),keep,inv⟩
    | succ i ih =>
      let b := a.write (radix P n) 2 (a.reg 2 + radix P n - a.reg 1)
      have dec : Exec P X Y (dropTape w 1) (.bin 2 .sub 2 1) a 1 b := .prim _
      have bi : b.reg 2 = i := by
        change (a.reg 2 + radix P n - a.reg 1) % radix P n = _
        rw [show a.reg 2 + radix P n - a.reg 1 = radix P n + i by omega,
          Nat.add_mod_left,Nat.mod_eq_of_lt (by omega)]
      have bk (j) (hj : j < 2 ∨ j = 9 ∨ 21 < j) : b.reg j = s.reg j :=
        (show b.reg j = a.reg j from if_neg (by omega)).trans (keep j hj)
      obtain ⟨c,run,ci,ck,cinv⟩ := step i hi b (dropTape (dropTape w 1) 1) bi bk inv
      have cs (j) (hj : j < 2 ∨ j = 9 ∨ 21 < j) : c.reg j = s.reg j :=
        (ck j hj).trans (bk j hj)
      obtain ⟨z,rest,zk,zinv⟩ := ih (by omega) c (dropTape w (1+(1+cost)+1))
        ci cs cinv ((cs 1 (by decide)).trans one)
      refine ⟨z,?_,zk,zinv⟩
      rw [show (cost+3)*(i+1)+2 = 1+(1+cost)+1+((cost+3)*i+2) by rw [Nat.mul_succ]; omega]
      exact .whileTrue (by omega) (.seq dec run) rest
  let a := s.write (radix P n) 2 (s.reg src + s.reg 9)
  have first : Exec P X Y tape (.bin 2 .add src 9) s 1 a := .prim _
  have ai : a.reg 2 = m := by simp [a,Data.write,start,zero,Nat.mod_eq_of_lt fit]
  obtain ⟨z,hz,post⟩ := go m le_rfl a (dropTape tape 1) ai
    (fun _ _ => if_neg (by omega)) init
  rw [show (cost+3)*m+3 = 1+((cost+3)*m+2) by omega]
  exact ⟨z,.seq first hz,post⟩

end XYSort.RAM.Count
end

-- Solutions.BlockEntries
section
namespace XYSort.Blocks.Plan
open Finset
open scoped Classical
variable {M q H n k a : ℕ} {G : Type} [Fintype G] {A : Plan M G}
    {good : Finset (Fin M)} {time : G → Fin M} {g : Fin M → Fin q → ℤ}
    {c : Fin M → G → ℤ} {t : Fin M} {j : A.P}
/-- Representative columns aggregate integer gap coefficients. Each gap
can contribute at most once in each round. -/
theorem nonpivot_entry (A : Plan M G) {x : A.Coord}
    (hx : ∀ j : A.P, x ≠ Sum.inl j) (hc : Forest.mass (c t) ≤ n^4) :
    ∃ z : ℤ, (A.coeff H a c t x : ℝ) = z ∧ z.natAbs ≤ a*n^4 := by
  refine ⟨∑ i ∈ A.gapTerms H t, ∑ r ∈ range a,
    if A.chosen i r = x then c t (A.e i) else 0, ?_, ?_⟩
  · have hne (j : A.P) : Sum.inl j ≠ x := (hx j).symm
    simp only [coeff, hne, ↓reduceIte, sum_const_zero, zero_add, Rat.cast_sum,
      apply_ite Rat.cast, Rat.cast_intCast, Rat.cast_zero, Int.cast_sum,
      apply_ite Int.cast, Int.cast_zero]
  apply (Int.natAbs_sum_le _ _).trans
  calc
    _ ≤ ∑ i ∈ A.gapTerms H t, ∑ _r ∈ range a, (c t (A.e i)).natAbs := by
      refine sum_le_sum fun i _ => (Int.natAbs_sum_le _ _).trans ?_
      refine sum_le_sum fun r _ => ?_
      split <;> simp
    _ = a * ∑ i ∈ A.gapTerms H t, (c t (A.e i)).natAbs := by simp [mul_sum]
    _ ≤ a * ∑ i, (c t (A.e i)).natAbs :=
      Nat.mul_le_mul_left _ (sum_le_sum_of_subset (subset_univ _))
    _ ≤ a * n^4 := by
      rw [A.e.sum_comp (fun i => (c t i).natAbs)]
      exact Nat.mul_le_mul_left _ hc

end XYSort.Blocks.Plan
end

-- Solutions.TotalCols
section
namespace XYSort.Blocks.Plan
open Finset
open scoped Classical
theorem total_cols {M : ℕ} {G : Type} [Fintype G] (A : Plan M G) (H a : ℕ)
    {ι : Type*} [Fintype ι] (L : ι → ℕ) (inj : Function.Injective L) :
    (∑ i, (A.cols H a (L i)).card) ≤ A.P.card + a * Fintype.card G := by
  have hdisj : (↑(univ : Finset ι) : Set ι).PairwiseDisjoint (fun i => A.cols H a (L i)) := by
    intro i _ j _ hij
    exact disjoint_left.mpr fun _ hi hj =>
      hij (inj ((A.coordBlock_eq hi).symm.trans (A.coordBlock_eq hj)))
  let piv : Finset A.Coord := (univ : Finset A.P).image Sum.inl
  let gaps (r : ℕ) := (univ : Finset (Listed A.m)).image (fun x => A.repCol x.1 r x.2)
  have sub : (univ.biUnion fun i => A.cols H a (L i)) ⊆ piv ∪ (range a).biUnion gaps := by
    intro x hx
    obtain ⟨i,_,hx⟩ := mem_biUnion.mp hx
    rcases mem_union.mp hx with hp | hg
    · obtain ⟨j,_,rfl⟩ := mem_image.mp hp
      exact mem_union_left _ (mem_image_of_mem _ (mem_univ j))
    obtain ⟨b,_,hg⟩ := mem_biUnion.mp hg
    obtain ⟨r,hr,hg⟩ := mem_biUnion.mp hg
    obtain ⟨j,_,rfl⟩ := mem_image.mp hg
    exact mem_union_right _ (mem_biUnion.mpr ⟨r,hr,mem_image.mpr ⟨⟨b,j⟩,mem_univ _,rfl⟩⟩)
  rw [← card_biUnion hdisj]
  apply ((card_le_card sub).trans (card_union_le _ _)).trans
  refine Nat.add_le_add (card_image_le.trans ?_) (card_biUnion_le.trans ?_)
  · rw [card_univ,Fintype.card_coe]
  calc
    _ ≤ ∑ _r ∈ range a, Fintype.card G := by
      refine sum_le_sum fun r _ => card_image_le.trans ?_
      rw [card_univ,Fintype.card_congr A.e]
    _ = _ := by simp

end XYSort.Blocks.Plan
end

-- Solutions.MixedCompress
section
namespace XYSort.Cross
open Finset Signed
variable {n M K : ℕ}
variable (P Q : Fin M → IndexPair n) (Φ : Input n → MixedCoord n M K → ℤ)
    (U : Finset (Source n K)) (G : Finset (Fin M))
theorem sum_coords {R : Type} [AddCommMonoid R] (i : Fin M)
    (ins : ∀ x u, u ∉ U → Φ x (.inl u) = 0)
    (gaps : ∀ x j, j ∉ G → Φ x (.inr j) = 0)
    (f : MixedCoord n M K → ℤ → R) (hzero : ∀ x, f x 0 = 0) :
    (∑ j : Fin U.card, f (.inl (coordOf U j)) (compactInputs P Q Φ U i j)) +
    (∑ j : G, f (.inr j) (compactGaps P Q Φ G i j)) =
      ∑ x, f x (row P Q Φ i x) := by
  let a := fun j => f (.inl j) (row P Q Φ i (.inl j))
  let b := fun j => f (.inr j) (row P Q Φ i (.inr j))
  have h₁ (j) (hj : j ∉ U) : a j = 0 := by
    have h (x) := ins x j hj
    simp [a,row,h,hzero]
  have h₂ (j) (_ : j ∈ univ) (hj : j ∉ G) : b j = 0 := by
    have h (x) := gaps x j hj
    simp [b,row,h,hzero]
  rw [Fintype.sum_sum_type]
  exact congrArg₂ (· + ·) (sum_compress U a h₁)
    ((sum_coe_sort G b).trans (sum_subset (subset_univ G) h₂))

theorem compact_mass (i : Fin M)
    (ins : ∀ x u, u ∉ U → Φ x (.inl u) = 0)
    (gaps : ∀ x j, j ∉ G → Φ x (.inr j) = 0) :
    Forest.mass (compactInputs P Q Φ U i) + Forest.mass (compactGaps P Q Φ G i) =
      Forest.mass (row P Q Φ i) :=
  sum_coords P Q Φ U G i ins gaps (fun _ z => z.natAbs) (fun _ => rfl)

theorem compact_identity (i : Fin M)
    (ins : ∀ x u, u ∉ U → Φ x (.inl u) = 0)
    (gaps : ∀ x j, j ∉ G → Φ x (.inr j) = 0)
    (a : Input n → ℝ) (w : Fin K → ℝ) :
    Forest.eval (Sum.elim a w ∘ coordOf U) (compactInputs P Q Φ U i) +
      Forest.eval (gap P Q a ∘ (Subtype.val : G → Fin M)) (compactGaps P Q Φ G i) =
      Forest.eval (mixedWeight P Q a w) (row P Q Φ i) :=
  sum_coords P Q Φ U G i ins gaps (fun x z => (z : ℝ) * mixedWeight P Q a w x) (by simp)

end XYSort.Cross
end

-- Solutions.ReplaySample
section
namespace XYSort.RAM
theorem Exec.deterministic_replay {n t : ℕ} {P : Program} {X Y : Fin n → ℝ}
    {tape : ℕ → Fin (radix P n)} {cmd : Cmd} {s z : Data}
    (e : Exec P X Y tape cmd s t z) (det : ClockDeterministic cmd)
    (other : ℕ → Fin (radix P n)) : Exec P X Y other cmd s t z := by
  induction e generalizing other with
  | skip => exact .skip
  | prim p => cases p <;> first | exact .prim _ | cases det
  | seq _ _ first second =>
    obtain ⟨da,db⟩ := (Bool.and_eq_true _ _).mp det
    exact .seq (first da other) (second db _)
  | ifTrue g _ ih =>
    simp only [ClockDeterministic,Cmd.clockDeterministic,Bool.and_eq_true] at det
    exact .ifTrue g (ih det.2.1 _)
  | ifFalse g _ ih =>
    simp only [ClockDeterministic,Cmd.clockDeterministic,Bool.and_eq_true] at det
    exact .ifFalse g (ih det.2.2 _)
  | whileFalse g => exact .whileFalse g
  | whileTrue g _ _ step loop =>
    have dc := ((Bool.and_eq_true _ _).mp det).2
    exact .whileTrue g (step dc _) (loop det _)

end XYSort.RAM
end

-- Solutions.LightRootRAM
section
namespace XYSort.RAM.Request
open MS
set_option exponentiation.threshold 1100
variable {n : ℕ} {U : Program} {s z : Data}
variable (U : Program) (X Y : Fin n → ℝ)
    (tape : ℕ → Fin (radix U n)) (s : Data)
theorem iterate (x y : ℕ) (body : Cmd) (c m : ℕ) (I : ℕ → Data → Prop) (init : I 0 s)
    (stop : ∀ z, I m z → ¬z.reg x≤z.reg y)
    (step : ∀ k<m, ∀ a, I k a → a.reg x≤a.reg y ∧ ∀ t, ∃ b,
      Exec U X Y t body a c b ∧ I (k+1) b) :
    ∃ z, Exec U X Y tape (.whileLE x y body) s ((1+c+1)*m+2) z ∧ I m z := by
  have loop (r i : ℕ) (e : i+r=m) (d : Data) (w : ℕ → Fin (radix U n)) (hd : I i d) :
      ∃ z, Exec U X Y w (.whileLE x y body) d ((1+c+1)*r+2) z ∧ I m z := by
    induction r generalizing i d w with
    | zero =>
      rw [Nat.add_zero] at e
      subst i
      exact ⟨d,.whileFalse (stop _ hd),hd⟩
    | succ r ih =>
      obtain ⟨go,run⟩ := step i (by omega) d hd
      obtain ⟨a,ea,ha⟩ := run (dropTape w 1)
      obtain ⟨b,eb,hb⟩ := ih (i+1) (by omega) a (dropTape w (1+c+1)) ha
      rw [Nat.mul_succ,show (1+c+1)*r+(1+c+1)+2=1+c+1+((1+c+1)*r+2) by omega]
      exact ⟨b,.whileTrue go ea eb,hb⟩
  exact loop m 0 (by omega) s tape init

end XYSort.RAM.Request
end

-- Solutions.FastTransform
section
namespace XYSort.Fast
open Finset
variable {R d : ℕ} {α : Type} [CommSemiring α]
def plate (M : Mat R α) (j : Fin d) (x : Vec R d → α) (i : Vec R d) :=
  ∑ t, M (i j) t * x (Function.update i j t)

def sweep (M : Mat R α) (x : Vec R d → α) : ℕ → Vec R d → α
  | 0 => x
  | j+1 => if h : j<d then plate M ⟨j,h⟩ (sweep M x j) else sweep M x j

def tensor (M : Mat R α) (x : Vec R d → α) := sweep M x d

private def entry (M : Mat R α) (l : ℕ) (i k : Vec R d) (j : Fin d) : α :=
  if j.val < l then M (i j) (k j) else if i j = k j then 1 else 0

private theorem digit_step (M : Mat R α) (j : Fin d) (i k : Vec R d) :
    ∑ t, M (i j) t * ∏ v, entry M j.val (Function.update i j t) k v =
    ∏ v, entry M (j.val+1) i k v := by
  have part (t : Fin R) : ∏ v, entry M j.val (Function.update i j t) k v =
      (if t=k j then 1 else 0) * ∏ v ∈ univ.erase j, entry M (j.val+1) i k v := by
    rw [← mul_prod_erase univ _ (mem_univ j)]
    congr 1
    · simp [entry]
    · apply prod_congr rfl
      intro v hv
      have ne : v ≠ j := (mem_erase.mp hv).1
      have n : v.val ≠ j.val := fun e => ne (Fin.ext e)
      simp only [entry, Function.update_of_ne ne,show v.val < j.val+1 ↔ v.val < j.val by omega]
  simp_rw [part, ← mul_assoc]
  rw [← sum_mul, ← mul_prod_erase univ _ (mem_univ j)]
  simp [entry]

theorem sweep_apply (M : Mat R α) (x : Vec R d → α) (l : ℕ) (bound : l ≤ d) (i : Vec R d) :
    sweep M x l i = ∑ k, (∏ v, entry M l i k v) * x k := by
  induction l generalizing i with
  | zero =>
    simp only [sweep, entry, Nat.not_lt_zero, if_false, prod_boole, mem_univ, forall_const,
      ← funext_iff, ite_mul, one_mul, zero_mul, sum_ite_eq, mem_univ, if_true]
  | succ l ih =>
    rw [sweep, dif_pos (show l < d from bound),plate]
    simp_rw [ih (Nat.le_of_succ_le bound),mul_sum,← mul_assoc]
    rw [sum_comm]
    apply sum_congr rfl
    intro k _
    rw [← sum_mul]
    exact congrArg (· * x k) (digit_step M ⟨l,bound⟩ i k)

theorem tensor_apply (M : Mat R α) (x : Vec R d → α) (i : Vec R d) :
    tensor M x i = ∑ k, (∏ v, M (i v) (k v)) * x k := by
  rw [tensor,sweep_apply _ _ _ le_rfl]
  simp only [entry,Fin.isLt,if_true]

def op (U V W : Mat R α) (x y : Vec R d → α) (j : Vec R d) :=
  tensor W (fun t => tensor U x t * tensor V y t) j

theorem op_expand (U V W : Mat R α) (x y : Vec R d → α) (j : Vec R d) :
    op U V W x y j =
      ∑ a, ∑ b, (∏ i, ∑ t, W (j i) t * U t (a i) * V t (b i)) * (x a * y b) := by
  simp only [op,tensor_apply,sum_mul,mul_sum]
  conv_rhs => rw [sum_comm]
  rw [sum_comm]
  refine sum_congr rfl fun a _ => ?_
  rw [sum_comm]
  refine sum_congr rfl fun b _ => ?_
  rw [Fintype.prod_sum (κ := fun _ : Fin d => Fin R),sum_mul]
  apply sum_congr rfl
  intro t _
  rw [prod_mul_distrib,prod_mul_distrib]
  ring

theorem op_map {β : Type} [CommSemiring β] (g : α →+* β)
    (U V W : Mat R α) (x y : Vec R d → α) (j : Vec R d) :
    g (op U V W x y j) = op (fun i k => g (U i k)) (fun i k => g (V i k))
      (fun i k => g (W i k)) (g ∘ x) (g ∘ y) j := by
  simp only [op_expand,map_sum,map_mul,map_prod,Function.comp_apply]

def address (i : Vec R d) := (finFunctionFinEquiv i).val

theorem address_lt (i : Vec R d) : address i < R^d := (finFunctionFinEquiv i).isLt

theorem address_digit (i : Vec R d) (j : Fin d) :
    address i / R^j.val % R = (i j).val := by
  change ((finFunctionFinEquiv.symm (finFunctionFinEquiv i)) j).val = _
  rw [Equiv.symm_apply_apply]

theorem address_update (i : Vec R d) (j : Fin d) (t : Fin R) :
    address (Function.update i j t) =
      address i - address i / R^j.val % R * R^j.val + t.val*R^j.val := by
  rw [address_digit]
  unfold address
  rw [finFunctionFinEquiv_apply,finFunctionFinEquiv_apply,
    ← add_sum_erase univ _ (mem_univ j),← add_sum_erase univ (fun v => (i v).val * R^v.val) (mem_univ j)]
  have part : ∑ v ∈ univ.erase j, (Function.update i j t v).val * R^v.val =
      ∑ v ∈ univ.erase j, (i v).val * R^v.val := by
    apply sum_congr rfl
    intro v hv
    rw [Function.update_of_ne (mem_erase.mp hv).1]
  rw [part,Function.update_self]
  omega

end XYSort.Fast
end

-- Solutions.FastConvolution
section
namespace XYSort.Fast
open Finset Matrix
variable {K d : ℕ}
theorem scale_pos (K : ℕ) : 0 < scale K := by
  apply Int.natAbs_pos.mpr
  apply Matrix.det_vandermonde_ne_zero_iff.mpr
  intro i j h
  exact Fin.ext (Int.natCast_inj.mp h)

theorem interpolate (i j a : Fin (2*K)) (h : i.val+j.val<2*K) :
    ∑ t, back K a t * forward K t i * forward K t j =
      if i.val+j.val=a.val then (scale K : ℤ) else 0 := by
  let b : Fin (2*K) := ⟨i.val+j.val,h⟩
  have mul (t : Fin (2*K)) : forward K t i * forward K t j = vand K t b := by
    change (points K t) ^ i.val * (points K t) ^ j.val = (points K t) ^ (i.val+j.val)
    rw [pow_add]
  simp_rw [mul_assoc,mul,back,mul_assoc]
  rw [← mul_sum, ← Matrix.mul_apply, Matrix.adjugate_mul, Matrix.smul_apply, Matrix.one_apply]
  by_cases he : a=b
  · rw [if_pos he,smul_eq_mul,mul_one,Int.sign_mul_self]
    rw [if_pos (show i.val+j.val=a.val from congrArg Fin.val he.symm)]
    rfl
  · rw [if_neg he,smul_eq_mul,mul_zero,mul_zero]
    exact (if_neg (fun e => he (Fin.ext e.symm))).symm

def exponent {R : ℕ} (K : ℕ) (a : Vec R d) := ∑ j, (a j).val * K^j.val

def Fits (K : ℕ) (a : Vec (2*K) d) := ∀ j, (a j).val < K

instance fitsDecidable (a : Vec (2*K) d) : Decidable (Fits K a) := by
  unfold Fits
  infer_instance

def source (K : ℕ) (x : ℕ) (a : Vec (2*K) d) :=
  if Fits K a then x / 2^(exponent K a) % 2 else 0

def coeff (K x y : ℕ) (j : Vec (2*K) d) :=
  ∑ a : Vec (2*K) d, ∑ b : Vec (2*K) d,
    if ∀ l, (a l).val + (b l).val = (j l).val then source K x a * source K y b else 0

theorem coeff_bound (K x y : ℕ) (j : Vec (2*K) d) :
    coeff K x y j ≤ ((2*K)^d)^2 := by
  have one (x : ℕ) (a : Vec (2*K) d) : source K x a ≤ 1 := by
    unfold source
    split
    · exact Nat.le_of_lt_succ (Nat.mod_lt _ (by decide))
    · decide
  unfold coeff
  refine (sum_le_sum (s := univ) (g := fun _ : Vec (2*K) d => ∑ _ : Vec (2*K) d, 1)
    (fun a _ => sum_le_sum fun b _ => ?_)).trans ?_
  · split
    · exact Nat.mul_le_mul (one _ _) (one _ _)
    · decide
  · simp [Vec,sq]

theorem coeff_expand (K x y : ℕ) (j : Vec (2*K) d) :
    op (forward K) (forward K) (back K)
      (fun a => (source K x a : ℤ)) (fun a => (source K y a : ℤ)) j =
      (↑(scale K)^d:ℤ) * (coeff K x y j : ℤ) := by
  rw [op_expand,coeff]
  simp only [Nat.cast_sum,mul_sum]
  refine sum_congr rfl fun a _ => sum_congr rfl fun b _ => ?_
  by_cases ha : Fits K a
  · by_cases hb : Fits K b
    · have h (l : Fin d) := interpolate (a l) (b l) (j l) (by
        have := ha l
        have := hb l
        omega)
      simp_rw [h]
      rw [prod_ite_zero]
      simp only [mem_univ,forall_const,prod_const,card_univ,Fintype.card_fin]
      split <;> simp
    · simp [source,hb]
  · simp [source,ha]

theorem restore (K x y : ℕ) (j : Vec (2*K) d) {R : ℕ} [NeZero R]
    (room : scale K ^ d * ((2*K)^d)^2 < R) :
    (op (fun i t => (forward K i t : ZMod R)) (fun i t => (forward K i t : ZMod R))
      (fun i t => (back K i t : ZMod R)) (fun a => (source K x a : ZMod R))
      (fun a => (source K y a : ZMod R)) j).val / (scale K ^ d) = coeff K x y j := by
  have h := congrArg (Int.castRingHom (ZMod R)) (coeff_expand K x y j)
  rw [op_map] at h
  simp only [Int.coe_castRingHom,Function.comp_def,Int.cast_natCast,Int.cast_pow,Int.cast_mul] at h
  have lim := (Nat.mul_le_mul_left (scale K ^ d) (coeff_bound K x y j)).trans_lt room
  rw [h,← Nat.cast_pow,← Nat.cast_mul,ZMod.val_natCast_of_lt lim]
  exact Nat.mul_div_cancel_left _ (Nat.pow_pos (scale_pos K))

end XYSort.Fast
end

-- Solutions.FastMultiply
section
namespace XYSort.Fast
open Finset
variable {K d : ℕ}
private theorem bit_sum (x u : ℕ) :
    ∑ i ∈ range u, (x / 2^i % 2)*2^i = x % 2^u := by
  induction u with
  | zero => simp [Nat.mod_one]
  | succ u ih =>
    rw [sum_range_succ,ih,pow_succ]
    have h := Nat.mod_add_div x (2^u)
    have g := Nat.mod_add_div (x / 2^u) 2
    have b := Nat.mod_add_div x (2^u*2)
    rw [← Nat.div_div_eq_div_mul] at b
    have p := congrArg (fun z => 2^u * z) g
    rw [Nat.mul_add,← Nat.mul_assoc,Nat.mul_comm (2^u)] at p
    omega

def inflate (a : Vec K d) : Vec (2*K) d := fun j => ⟨(a j).val,by have := (a j).isLt; omega⟩

theorem inflate_ok (a : Vec K d) : Fits K (inflate a) := fun j => (a j).isLt

theorem source_sum (K d x : ℕ) (h : x < 2^(K^d)) :
    ∑ a : Vec (2*K) d, source K x a * 2^(exponent K a) = x := by
  have he : ∑ a : Vec (2*K) d, source K x a * 2^(exponent K a) =
      ∑ a ∈ (univ : Finset (Vec (2*K) d)).filter (Fits K), (x / 2^(exponent K a) % 2) * 2^(exponent K a) := by
    simp [sum_filter,source,ite_mul]
  rw [he]
  conv_rhs => rw [← Nat.mod_eq_of_lt h,← bit_sum]
  apply sum_bij (fun a _ => exponent K a)
  · intro a ha
    have hm := (mem_filter.mp ha).2
    let a' : Vec K d := fun j => ⟨(a j).val,hm j⟩
    exact mem_range.mpr (address_lt a')
  · intro a ha b hb eq
    have hm := (mem_filter.mp ha).2
    have hn := (mem_filter.mp hb).2
    let a' : Vec K d := fun j => ⟨(a j).val,hm j⟩
    let b' : Vec K d := fun j => ⟨(b j).val,hn j⟩
    have h' : a'=b' := finFunctionFinEquiv.injective (Fin.ext eq)
    funext j
    exact Fin.ext (congrArg (@Fin.val K) (congrFun h' j))
  · intro i hi
    let t : Fin (K^d) := ⟨i,mem_range.mp hi⟩
    let a : Vec K d := finFunctionFinEquiv.symm t
    exact ⟨inflate a,mem_filter.mpr ⟨mem_univ _,inflate_ok a⟩,
      congrArg Fin.val (finFunctionFinEquiv.apply_symm_apply t)⟩
  · intro a _
    rfl

theorem coeff_sum (K d x y : ℕ) (hx : x < 2^(K^d)) (hy : y < 2^(K^d)) :
    ∑ j : Vec (2*K) d, coeff K x y j * 2^(exponent K j) = x*y := by
  conv_rhs => rw [← source_sum K d x hx,← source_sum K d y hy]
  simp only [coeff,sum_mul,mul_sum]
  rw [sum_comm]
  conv_rhs => rw [sum_comm]
  apply sum_congr rfl
  intro a _
  rw [sum_comm]
  apply sum_congr rfl
  intro b _
  by_cases ha : Fits K a
  · by_cases hb : Fits K b
    · let c : Vec (2*K) d := fun j => ⟨(a j).val+(b j).val,by
        have := ha j
        have := hb j
        omega⟩
      have hc : exponent K c = exponent K a + exponent K b := by
        simp only [exponent,c,Nat.add_mul,sum_add_distrib]
      rw [Fintype.sum_eq_single c]
      · rw [if_pos (by intro j; rfl),hc,pow_add]
        ring
      · intro t ht
        rw [if_neg (fun h => ht (funext fun j => Fin.ext (h j).symm)),zero_mul]
    · simp [source,hb]
  · simp [source,ha]

end XYSort.Fast
end

-- Solutions.FastMemory
section
namespace XYSort.RAM.FM
open XYSort.Fast MS
scoped instance nonzero (P : Program) (n : ℕ) : NeZero (radix P n) :=
  ⟨(radix_pos P n).ne'⟩

def At {R d : ℕ} (P : Program) (n : ℕ) (s : Data) (a : ℕ)
    (x : Vec R d → ZMod (radix P n)) :=
  ∀ i, s.mem (a+address i) = (x i).val

def Table {R : ℕ} (P : Program) (n : ℕ) (s : Data) (c : ℕ) (M : Mat R (ZMod (radix P n))) :=
  ∀ i j, s.mem (c+i.val*R+j.val) = (M i j).val

theorem addr_eq {R d i : ℕ} (hi : i < R^d) :
    address (finFunctionFinEquiv.symm (⟨i,hi⟩ : Fin (R^d))) = i := by
  unfold address
  rw [Equiv.apply_symm_apply]

theorem addr_inj {R d : ℕ} {i j : Vec R d} (h : address i = address j) : i=j :=
  finFunctionFinEquiv.injective (Fin.ext h)

theorem At.move {P : Program} {n R d a b m : ℕ} {s z : Data}
    {x : Vec R d → ZMod (radix P n)} (h : At P n s a x) (fr : Frame s z b m)
    (apart : Apart a (R^d) b m) : At P n z a x := by
  intro i
  have := address_lt i
  unfold Apart at apart
  rw [fr _ (by omega),h]

theorem Table.move {P : Program} {n R a b m : ℕ} {s z : Data}
    {M : Mat R (ZMod (radix P n))} (h : Table P n s a M) (fr : Frame s z b m)
    (apart : Apart a (R*R) b m) : Table P n z a M := by
  intro i j
  have hi := Nat.mul_le_mul_right R (show i.val+1≤R from i.isLt)
  rw [Nat.succ_mul] at hi
  have := j.isLt
  unfold Apart at apart
  rw [fr _ (by omega),h]

theorem base_keep {s z : Data} {n k : ℕ} (h : Base n s) (f : Stable s z k) : Base n z :=
  ⟨(f 0 (by omega)).trans h.1,(f 1 (by omega)).trans h.2.1,(f 9 (by omega)).trans h.2.2⟩

end XYSort.RAM.FM
end

-- Solutions.DivBorrow
section
namespace XYSort.RAM.DV
open MS
theorem Bits.move {s z : Data} {p a x b m : ℕ}
    (h : Bits s p a x) (fr : Frame s z b m) (sep : Apart a p b m) :
    Bits z p a x := by
  intro i hi
  unfold Apart at sep
  rw [fr _ (by omega),h _ hi]

def diff (p x y c : ℕ) := (x+2^p-(y+c))%2^p

def borrow (x y c : ℕ) := if x<y+c then 1 else 0

variable {p x y c j k : ℕ}
theorem diff_eq (hx : x<2^p) (hy : y<2^p) (hc : c≤1) :
    x+2^p*borrow x y c = y+diff p x y c+c := by
  unfold diff borrow
  split
  next lt =>
    rw [Nat.mod_eq_of_lt (by omega),Nat.mul_one]
    omega
  next ge =>
    rw [show x+2^p-(y+c) = x-(y+c)+2^p by omega,Nat.add_mod_right,
        Nat.mod_eq_of_lt (by omega),Nat.mul_zero]
    omega

def BorrowAt (p x y c j k : ℕ) :=
  k≤1 ∧ x/2^j+2^(p-j)*borrow x y c=y/2^j+diff p x y c/2^j+k

theorem borrow_next (hj : j<p) (h : BorrowAt p x y c j k) :
    let t := (x/2^j%2+2)-(y/2^j%2+k)
    t%2=diff p x y c/2^j%2 ∧ BorrowAt p x y c (j+1) (1-t/2) := by
  obtain ⟨hk,h⟩ := h
  rw [show p-j=p-(j+1)+1 by omega,pow_succ,Nat.mul_comm _ 2,Nat.mul_assoc] at h
  dsimp only [BorrowAt]
  rw [pow_succ,← Nat.div_div_eq_div_mul,← Nat.div_div_eq_div_mul,← Nat.div_div_eq_div_mul]
  omega

theorem borrow_last (hx : x<2^p) (hy : y<2^p) (h : BorrowAt p x y c p k) :
    k=borrow x y c := by
  have hd : diff p x y c < 2^p := Nat.mod_lt _ (by positivity)
  simpa [Nat.div_eq_of_lt hx,Nat.div_eq_of_lt hy,Nat.div_eq_of_lt hd] using h.2.symm

end XYSort.RAM.DV
end

-- Solutions.DivSubtract
section
namespace XYSort.RAM.DV
open MS
private theorem safe_sub {r a b : ℕ} (h : b≤a) (hi : a<r) :
    (a+r-b)%r=a-b := by
  rw [show a+r-b=a-b+r by omega,Nat.add_mod_right,Nat.mod_eq_of_lt (by omega)]

variable {n p a b e x y c : ℕ}
set_option maxHeartbeats 800000 in
theorem subtract_correct (P : Program) (X Y : Fin n → ℝ)
    (tape : ℕ → Fin (radix P n)) (s : Data)
    (hp : 0<p) (big : 3<radix P n)
    (ha : a+p < radix P n) (hb : b+p < radix P n) (he : e+p < radix P n)
    (base : Base n s) (rp : s.reg 35=p) (rc : s.reg 37=c)
    (ra : s.reg 39=a) (rb : s.reg 45=b) (re : s.reg 46=e)
    (sep₁ : e≤a ∨ a+p≤e) (sep₂ : e≤b ∨ b+p≤e)
    (hx : x<2^p) (hy : y<2^p) (hc : c≤1) (vx : Bits s p a x) (vy : Bits s p b y) :
    ∃ z, Exec P X Y tape subtract s (3+((12+3)*p+2)) z ∧ Stable s z 47 ∧
      Frame s z e p ∧ Bits z p e (diff p x y c) ∧ z.reg 37=borrow x y c := by
  let I := fun (j : ℕ) (w : Data) =>
    (∀ l, l<2 ∨ 6<l ∧ l≠37 → w.reg l=s.reg l) ∧ w.reg 4=2 ∧
    Frame s w e j ∧ Bits w j e (diff p x y c) ∧ BorrowAt p x y c j (w.reg 37)
  let z₀ := calculate P X Y tape s subInit
  have ez₀ : Exec P X Y tape (straight subInit) s 3 z₀ := straight_exec P X Y subInit tape s
  have sz₀ (l : ℕ) (h : l<2 ∨ 4<l) : z₀.reg l=s.reg l := by
    simp only [z₀,subInit,calculate,Prim.eval,Data.write,if_false,
      show l≠2 by omega,show l≠3 by omega,show l≠4 by omega]
  have z₀2 : z₀.reg 2=0 := by simp [z₀,subInit,calculate,Prim.eval,Data.write]
  have z₀3 : z₀.reg 3=0+p-1 := by
    simp (config := {decide := true}) only [z₀,subInit,calculate,Prim.eval,Data.write,Op.eval,
      if_true,if_false,rp,base.2.1,safe_sub hp (show p<radix P n by omega),zero_add]
  have start : I 0 z₀ := by
    refine ⟨fun l h => sz₀ l (by omega),Nat.mod_eq_of_lt (show 2<radix P n by omega),
      fun _ _ => rfl,fun _ h => absurd h (Nat.not_lt_zero _),?_⟩
    rw [sz₀ _ (by decide),rc]
    simpa [BorrowAt,hc] using diff_eq hx hy hc
  have step (j : ℕ) (hj : j<p) (w : Data) (τ : ℕ → Fin (radix P n))
      (cur : w.reg 2=0+j) (stop : w.reg 3=0+p-1) (unit : w.reg 1=1) (inv : I j w) :
      ∃ v, Exec P X Y τ (straight subOps) w 12 v ∧ v.reg 2=0+j ∧ v.reg 3=0+p-1 ∧
        v.reg 1=1 ∧ I (j+1) (v.write (radix P n) 2 (0+j+1)) := by
    obtain ⟨sw,w4,fw,bw,cw⟩ := inv
    let v := calculate P X Y τ w subOps
    have ev : Exec P X Y τ (straight subOps) w 12 v := straight_exec P X Y subOps τ w
    have sv (l : ℕ) (h : l≠5 ∧ l≠6 ∧ l≠37) : v.reg l=w.reg l := by
      simp only [v,subOps,calculate,Prim.eval,Data.write,Data.store,if_false,h.1,h.2.1,h.2.2]
    have w39 := (sw 39 (by decide)).trans ra
    have w45 := (sw 45 (by decide)).trans rb
    have w46 := (sw 46 (by decide)).trans re
    have w2 := cur.trans (zero_add j)
    have mx := (fw (a+j) (by omega)).trans (vx j hj)
    have my := (fw (b+j) (by omega)).trans (vy j hj)
    let t := (x/2^j%2+2)-(y/2^j%2+w.reg 37)
    have hc' := cw.1
    have t₁ : y/2^j%2+w.reg 37≤x/2^j%2+2 := by omega
    have t₂ : t≤3 := by unfold t; omega
    have vals : v.reg 37=1-t/2 ∧
        ∀ l, v.mem l=if l=e+j then t%2 else w.mem l := by
      have s₁ := safe_sub t₁ (show x/2^j%2+2<radix P n by omega)
      have s₂ := safe_sub (show t/2≤1 by omega) (show 1<radix P n by omega)
      unfold t at s₂ t₂ ⊢
      simp (config := {decide := true}) only [v,subOps,calculate,Prim.eval,Data.write,Data.store,
        Op.eval,if_true,if_false,w2,w4,w39,w45,w46,unit,mx,my,
        Nat.mod_eq_of_lt (show a+j<radix P n by omega),
        Nat.mod_eq_of_lt (show b+j<radix P n by omega),
        Nat.mod_eq_of_lt (show e+j<radix P n by omega),
        Nat.mod_eq_of_lt (show x/2^j%2<radix P n by omega),
        Nat.mod_eq_of_lt (show y/2^j%2<radix P n by omega),
        Nat.mod_eq_of_lt (show x/2^j%2+2<radix P n by omega),
        Nat.mod_eq_of_lt (show y/2^j%2+w.reg 37<radix P n by omega),
        s₁,s₂,Nat.mod_eq_of_lt (show ((x/2^j%2+2)-(y/2^j%2+w.reg 37))/2<radix P n by omega),
        Nat.mod_eq_of_lt (show ((x/2^j%2+2)-(y/2^j%2+w.reg 37))%2<radix P n by omega),
        forall_const,and_self]
    have more := borrow_next hj cw
    refine ⟨v,ev,(sv _ (by decide)).trans cur,(sv _ (by decide)).trans stop,
      (sv _ (by decide)).trans unit,?_,(sv _ (by decide)).trans w4,?_,?_,?_⟩
    · intro l hl
      exact (show (v.write (radix P n) 2 (0+j+1)).reg l=v.reg l from if_neg (by omega)).trans
        ((sv _ (by omega)).trans (sw _ hl))
    · intro l hl
      change v.mem l = _
      rw [vals.2,if_neg (by omega),fw _ (by omega)]
    · intro l hl
      change v.mem (e+l) = _
      rw [vals.2]
      split
      next eq => rw [show l=j by omega]; exact more.1
      next ne => exact bw _ (by omega)
    · change BorrowAt p x y c (j+1) (v.reg 37)
      rw [vals.1]
      exact more.2
  obtain ⟨z,ez,_,_,_,sz,_,fz,bz,cz⟩ :=
    exec_range (base:=0) (m:=p) (cur:=2) (last:=3) (one:=1) P X Y (dropTape tape 3)
      z₀ (straight subOps) I 12 (by decide) (by decide) (by omega) (by omega)
      z₀2 z₀3 ((sz₀ 1 (by decide)).trans base.2.1) start step
  exact ⟨z,.seq ez₀ ez,fun i hi => sz i (by omega),fz,bz,borrow_last hx hy cz⟩

end XYSort.RAM.DV
end

-- Solutions.DivNewton
section
namespace XYSort.DivNewton
def step (S y r : ℕ) := r * (2*S-y*r) / S

def iterate (S y seed : ℕ) : ℕ → ℕ
  | 0 => seed
  | j+1 => step S y (iterate S y seed j)

variable {S x y r seed u p a b : ℕ}
theorem residual (h : y*r≤S) :
    y*step S y r ≤ S ∧
    (S-y*step S y r)*S = (S-y*r)^2 + y*(r*(2*S-y*r)%S) := by
  have ident : y*(r*(2*S-y*r))+(S-y*r)^2 = S*S := by
    rw [show 2*S-y*r = S+(S-y*r) by omega]
    have t : y*r+(S-y*r)=S := by omega
    calc
      _ = y*r*S + (y*r+(S-y*r))*(S-y*r) := by ring
      _ = (y*r+(S-y*r))*S := by rw [t, Nat.mul_comm S (S-y*r)]; exact (Nat.add_mul ..).symm.trans (by rw [t])
      _ = _ := by rw [t]
  have eq := congrArg (fun z : ℕ => y*z) (Nat.mod_add_div (r*(2*S-y*r)) S)
  rw [Nat.mul_add, Nat.mul_comm S (_ / _),← Nat.mul_assoc] at eq
  have le : y*step S y r ≤ S := by
    by_cases hS : S=0
    · simp [step,hS]
    apply Nat.le_of_mul_le_mul_right _ (Nat.pos_of_ne_zero hS)
    unfold step
    omega
  refine ⟨le,?_⟩
  rw [Nat.sub_mul]
  unfold step
  omega

private theorem shrink (hS : 0<S) (h : y*r≤S) (cur : a*(S-y*r)≤S)
    (gain : 4*b ≤ 3*(a*a)) (room : 4*b*y≤S) :
    y*step S y r≤S ∧ b*(S-y*step S y r)≤S := by
  obtain ⟨bound,eq⟩ := residual h
  refine ⟨bound,Nat.le_of_mul_le_mul_right ?_ hS⟩
  rw [Nat.mul_assoc,eq]
  have h₁ := Nat.mul_le_mul_right ((S-y*r)^2) gain
  have h₂ := Nat.mul_le_mul cur cur
  have h₃ := Nat.mul_le_mul room (Nat.mod_lt (r*(2*S-y*r)) hS).le
  nlinarith only [h₁,h₂,h₃]

theorem half (hS : 0<S) (h : y*seed≤S) (ini : 2*(S-y*seed)≤S)
    (room : 8*y≤S) (j : ℕ) :
    y*iterate S y seed j≤S ∧ 2*(S-y*iterate S y seed j)≤S := by
  induction j with
  | zero => exact ⟨h,ini⟩
  | succ j ih => exact shrink hS ih.1 ih.2 (by decide) room

private theorem double_steps (hS : 0<S) (h : y*seed≤S) (ini : 2*(S-y*seed)≤S)
    (room : 16*2^u*y≤S) (j : ℕ) :
    y*iterate S y seed (2+j)≤S ∧
    (2*2^(min u (2^j)))*(S-y*iterate S y seed (2+j))≤S := by
  induction j with
  | zero =>
    have space : 16*y≤S := (Nat.mul_le_mul_right y
      (Nat.le_mul_of_pos_right 16 (by positivity))).trans room
    have fst := shrink (b:=3) hS h ini (by decide) (by omega)
    have snd := shrink (b:=4) hS fst.1 fst.2 (by decide) (by omega)
    have fac : 2*2^min u (2^0) ≤ 4 :=
      Nat.mul_le_mul_left 2 (Nat.pow_le_pow_right (by decide) (show min u (2^0)≤1 by omega))
    exact ⟨snd.1,(Nat.mul_le_mul_right _ fac).trans snd.2⟩
  | succ j ih =>
    apply shrink hS ih.1 ih.2
    · have le : min u (2^(j+1)) ≤ min u (2^j)+min u (2^j) := by
        rw [pow_succ]
        omega
      have ht := Nat.pow_le_pow_right (show 0<2 by decide) le
      rw [pow_add 2 (min u (2^j))] at ht
      nlinarith only [ht, Nat.zero_le (2^min u (2^j)*2^min u (2^j))]
    · apply le_trans _ room
      apply Nat.mul_le_mul_right
      have := Nat.pow_le_pow_right (show 0<2 by decide) (min_le_left u (2^(j+1)))
      omega

theorem estimate (hS : 0<S) (h : y*seed≤S) (ini : 2*(S-y*seed)≤S)
    (room : 16*2^u*y≤S) (j : ℕ) (depth : u≤2^j) (hx : x<2^u) :
    y*iterate S y seed (2+j)≤S ∧ x*(S-y*iterate S y seed (2+j))≤S := by
  obtain ⟨b,e⟩ := double_steps hS h ini room j
  rw [min_eq_left depth] at e
  exact ⟨b,(Nat.mul_le_mul_right _ (show x≤2*2^u by omega)).trans e⟩

theorem quotient_bounds (hS : 0<S) (hy : 0<y) (h : y*r≤S) (approx : x*(S-y*r)≤S) :
    (x*r/S)*y ≤ x ∧ x < (x*r/S+2)*y := by
  have eq := Nat.mod_add_div (x*r) S
  have e : x*S = x*(S-y*r) + y*(x*r%S) + (x*r/S)*y*S := by
    rw [Nat.mul_sub]
    have t := Nat.mul_le_mul_left x h
    nlinarith only [Nat.sub_add_cancel t,congrArg (fun z : ℕ => y*z) eq]
  constructor
  · apply Nat.le_of_mul_le_mul_right _ hS
    omega
  · apply Nat.lt_of_mul_lt_mul_right (a := S)
    have m := Nat.mul_lt_mul_of_pos_left (Nat.mod_lt (x*r) hS) hy
    have n : S ≤ y*S := Nat.le_mul_of_pos_left S hy
    nlinarith only [e,m,n,approx]

theorem corrected {q : ℕ} (h : q*y ≤ x) (h' : x < (q+2)*y) :
    x/y = (if y≤x-q*y then q+1 else q) ∧
    x%y = (if y≤x-q*y then x-q*y-y else x-q*y) := by
  have mod := Nat.mod_add_div x y
  rw [Nat.mul_comm y] at mod
  split
  next yes =>
    have e : x/y=q+1 := Nat.div_eq_of_lt_le (by rw [Nat.succ_mul]; omega) h'
    rw [e,Nat.succ_mul] at mod
    exact ⟨e,by omega⟩
  next no =>
    have e : x/y=q := Nat.div_eq_of_lt_le h (by rw [Nat.succ_mul]; omega)
    rw [e] at mod
    exact ⟨e,by omega⟩

def grid (p : ℕ) := 2^(p-1)

def start (p y : ℕ) := 2^(p-2-Nat.log 2 y)

def reciprocal (p y j : ℕ) := iterate (grid p) y (start p y) j

theorem grid_pos (p : ℕ) : 0 < grid p := Nat.pow_pos (by decide)

theorem grid_eq (hp : 0<p) : 2*grid p = 2^p := by
  unfold grid
  rw [Nat.mul_comm,← pow_succ,Nat.sub_add_cancel hp]

theorem start_ok (hy : 0<y) (yf : y<2^u) (hp : 2*u+5≤p) :
    y*start p y ≤ grid p ∧ 2*(grid p-y*start p y) ≤ grid p := by
  have h := Nat.log_lt_of_lt_pow hy.ne' yf
  have low := Nat.pow_log_le_self 2 hy.ne'
  have high := Nat.lt_pow_succ_log_self (b:=2) (by decide) y
  have one := Nat.mul_le_mul_right (start p y) low
  have two := Nat.mul_le_mul_right (start p y) high.le
  have e : 2^(Nat.log 2 y+1)*start p y = grid p := by
    unfold grid start
    rw [← pow_add,show Nat.log 2 y+1+(p-2-Nat.log 2 y)=p-1 by omega]
  rw [e] at two
  rw [pow_succ, Nat.mul_comm _ 2,Nat.mul_assoc] at e
  omega

theorem precision (yf : y<2^u) (hp : 2*u+5≤p) : 16*2^u*y≤grid p := by
  have le := Nat.pow_le_pow_right (show 0<2 by decide) (show 4+u+u≤p-1 by omega)
  rw [pow_add 2 (4+u),pow_add 2 4] at le
  exact (Nat.mul_le_mul_left _ yf.le).trans le

theorem rec_bounds (hy : 0<y) (yf : y<2^u) (hp : 2*u+5≤p) (j : ℕ) :
    reciprocal p y j < 2^p ∧ 0 < y*reciprocal p y j ∧ y*reciprocal p y j ≤ grid p := by
  obtain ⟨b,e⟩ := start_ok hy yf hp
  have t := precision yf hp
  have lo : 16*y≤grid p := (Nat.mul_le_mul_right y
    (Nat.le_mul_of_pos_right 16 (by positivity))).trans t
  have g := grid_pos p
  have eq := grid_eq (show 0<p by omega)
  obtain ⟨bound,er⟩ := half g b e (by omega) j
  unfold reciprocal
  have h := Nat.le_mul_of_pos_left (iterate (grid p) y (start p y) j) hy
  omega

theorem rec_next (y : ℕ) (hp : 2*u+5≤p) (j : ℕ) :
    reciprocal p y (j+1) =
      reciprocal p y j * (2^p - y*reciprocal p y j) / 2^(p-1) := by
  unfold reciprocal
  rw [iterate, step, grid_eq (by omega)]
  rfl

theorem divide (hy : 0<y) (xf : x<2^u) (yf : y<2^u) (hp : 2*u+5≤p)
    (j : ℕ) (depth : u≤2^j) :
    let q := x*reciprocal p y (2+j) / 2^(p-1)
    q*y≤x ∧ x < (q+2)*y ∧
    x/y = (if y≤x-q*y then q+1 else q) ∧
    x%y = (if y≤x-q*y then x-q*y-y else x-q*y) := by
  obtain ⟨b,e⟩ := start_ok hy yf hp
  obtain ⟨bound,er⟩ := estimate (grid_pos p) b e (precision yf hp) j depth xf
  obtain ⟨lo,hi⟩ := quotient_bounds (grid_pos p) hy bound er
  exact ⟨lo,hi,corrected lo hi⟩

theorem depth {K d : ℕ} (hp : 2*u+5 ≤ K^d) : u ≤ 2^(K*d) := by
  have h := Nat.pow_le_pow_left (@Nat.lt_two_pow_self K).le d
  rw [←pow_mul] at h
  omega

end XYSort.DivNewton
end

-- Solutions.FastPlate
section
namespace XYSort.RAM.FM
open XYSort.Fast MS Finset
variable {n R d a c : ℕ} (P : Program) (X Y : Fin n → ℝ)
  (tape : ℕ → Fin (radix P n)) (s : Data)
def dot {m : ℕ} (x y : Fin R → ZMod m) (u : ℕ) :=
  ∑ t : Fin R, if t.val < u then y t * x t else 0

theorem dot_succ {m : ℕ} (x y : Fin R → ZMod m) (u : Fin R) :
    dot x y (u.val+1) = dot x y u.val + y u * x u := by
  have split (t : Fin R) : (if t.val < u.val+1 then y t*x t else 0) =
      (if t.val < u.val then y t*x t else 0) + (if t=u then y t*x t else 0) := by
    by_cases h : t=u
    · subst t; simp
    · have ne : t.val ≠ u.val := fun e => h (Fin.ext e)
      simp [h,show t.val < u.val+1 ↔ t.val < u.val by omega]
  unfold dot
  simp_rw [split,sum_add_distrib]
  simp

def Hold (s z : Data) :=
  z.mem=s.mem ∧ ∀ j, j<7 ∨ j=9 ∨ j=10 ∨ 16<j → z.reg j=s.reg j

set_option maxHeartbeats 800000 in
theorem dot_correct {e : ℕ} (x y : Fin R → ZMod (radix P n))
    (hR : 0<R) (size : R<radix P n)
    (rr : s.reg 8=0) (rs : s.reg 10=R-1) (ru : s.reg 1=1) (rz : s.reg 7=0)
    (ra : s.reg 5=a) (rc : s.reg 6=c) (re : s.reg 27=e)
    (ha : ∀ t : Fin R, a+t.val*e < radix P n) (hc : c+R < radix P n)
    (hx : ∀ t : Fin R, s.mem (a+t.val*e)=(x t).val)
    (hy : ∀ t : Fin R, s.mem (c+t.val)=(y t).val) :
    ∃ z, Exec P X Y tape dotCmd s (10*R+2) z ∧ Hold s z ∧
      z.reg 7=(∑ t, y t*x t).val := by
  let I (u : ℕ) (v : Data) := Hold s v ∧ v.reg 7=(dot x y u).val
  have init : I 0 s := ⟨⟨rfl,fun _ _ => rfl⟩,by simp [dot,rz]⟩
  have step (u : ℕ) (hu : u<R) (v : Data) (w : ℕ → Fin (radix P n))
      (start : v.reg 8=0+u) (stop : v.reg 10=0+R-1) (one : v.reg 1=1) (inv : I u v) :
      ∃ z, Exec P X Y w (straight dotCode) v 7 z ∧ z.reg 8=0+u ∧
        z.reg 10=0+R-1 ∧ z.reg 1=1 ∧ I (u+1) (z.write (radix P n) 8 (0+u+1)) := by
    let t : Fin R := ⟨u,hu⟩
    obtain ⟨⟨mem,stay⟩,sum⟩ := inv
    let z := calculate P X Y w v dotCode
    have keep (j : ℕ) (hj : j<7 ∨ 7<j ∧ j<11 ∨ 16<j) : z.reg j=v.reg j := by
      simp only [z,calculate,dotCode,Prim.eval,Data.write,show j ≠ 7 by omega,
        show j ≠ 11 by omega,show j ≠ 12 by omega,show j ≠ 13 by omega,
        show j ≠ 14 by omega,show j ≠ 15 by omega,show j ≠ 16 by omega,if_false]
    refine ⟨z,straight_exec P X Y dotCode w v,(keep 8 (by decide)).trans start,
      (keep 10 (by decide)).trans stop,(keep 1 (by decide)).trans one,⟨mem,?_⟩,?_⟩
    · intro j hj
      exact (show (z.write _ 8 _).reg j = z.reg j from if_neg (by omega)).trans
        ((keep j (by omega)).trans (stay j hj))
    have sa : a+u*e < radix P n := ha t
    have se : u*e < radix P n := by omega
    have sc : c+u < radix P n := by omega
    have xm : s.mem (a+u*e)=(x t).val := hx t
    have ym : s.mem (c+u)=(y t).val := hy t
    have out : (dot x y (u+1)).val = ((dot x y u).val + ((y t).val * (x t).val % radix P n)) % radix P n :=
      (congrArg ZMod.val (dot_succ x y t)).trans (by rw [ZMod.val_add,ZMod.val_mul])
    simp (config := {decide:=true}) only [z,calculate,dotCode,Prim.eval,Data.write,Op.eval,
      if_false,if_true,start,zero_add,sum,stay 5 (by decide),stay 6 (by decide),
      stay 27 (by decide),ra,rc,re,mem,Nat.mod_eq_of_lt se,Nat.mod_eq_of_lt sa,
      Nat.mod_eq_of_lt sc,xm,ym,Nat.mod_eq_of_lt (x t).val_lt,Nat.mod_eq_of_lt (y t).val_lt,out]
  obtain ⟨z,run,_,_,_,keep,out⟩ := exec_range (cur:=8) (last:=10) (one:=1) (base:=0) (m:=R)
    P X Y tape s (straight dotCode) I 7 (by decide) (by decide) (by omega) (by omega)
      rr (by omega) ru init step
  refine ⟨z,run,keep,?_⟩
  simpa [dot, Fin.isLt] using out

end XYSort.RAM.FM
end

-- Solutions.FastCell
section
namespace XYSort.RAM.FM
open XYSort.Fast MS Finset
variable {n R d a c : ℕ} (P : Program) (X Y : Fin n → ℝ)
  (tape : ℕ → Fin (radix P n)) (s : Data)
set_option maxHeartbeats 800000 in
theorem cell_correct (i : Vec R d) (j : Fin d)
    {x : Vec R d → ZMod (radix P n)} {M : Mat R (ZMod (radix P n))}
    (base : Base n s) (ri : s.reg 2=address i)
    (ra : s.reg 22=a) (rr : s.reg 25=R) (rc : s.reg 26=c)
    (re : s.reg 27=R^j.val)
    (ha : a+R^d < radix P n) (hc : c+R*R < radix P n)
    (hx : At P n s a x) (hM : Table P n s c M) :
    ∃ z, Exec P X Y tape cell s (10+(10*R+2)) z ∧
      z.reg 2 = address i ∧ Stable s z 21 ∧ z.mem=s.mem ∧
      z.reg 7=(plate M j x i).val := by
  let v := calculate P X Y tape s prepareDot
  let A := a+(address i-(i j).val*R^j.val)
  let C := c+(i j).val*R
  have eq (t : Fin R) : A+t.val*R^j.val=a+address (Function.update i j t) := by
    rw [address_update,address_digit,← Nat.add_assoc]
  have off (t : Fin R) : A+t.val*R^j.val<radix P n := by
    rw [eq]; have := address_lt (Function.update i j t); omega
  have le := Nat.mul_le_mul_right (R^j.val) (Nat.mod_le (address i/R^j.val) R)
  rw [address_digit] at le
  have digit := le.trans (Nat.div_mul_le_self ..)
  have ai := address_lt i
  have di := Nat.div_le_self (address i) (R^j.val)
  have row := Nat.mul_le_mul_right R (show (i j).val+1≤R from (i j).isLt)
  rw [Nat.succ_mul] at row
  have hR := (i j).isLt
  have cc : C+R < radix P n := by unfold C; omega
  have keep (k : ℕ) (hk : k<3 ∨ k=9 ∨ 10<k) : v.reg k=s.reg k := by
    simp only [v,calculate,prepareDot,Prim.eval,Data.write,show k ≠ 3 by omega,
      show k ≠ 4 by omega,show k ≠ 5 by omega,show k ≠ 6 by omega,show k ≠ 7 by omega,
      show k ≠ 8 by omega,show k ≠ 10 by omega,if_false]
  have setup : v.reg 10=R-1 ∧ v.reg 5=A ∧ v.reg 6=C := by
    have part := off (i j)
    have mA : A < radix P n := by omega
    have mC : C < radix P n := by omega
    unfold A at mA
    unfold C at mC
    simp (config := {decide:=true}) only [v,calculate,prepareDot,Prim.eval,Data.write,Op.eval,
      if_false,if_true,ri,rr,re,rc,ra,base.2.1,A,C,
      Nat.mod_eq_of_lt (show address i / R^j.val < radix P n by omega),address_digit,
      Nat.mod_eq_of_lt (show (i j).val < radix P n by omega),
      Nat.mod_eq_of_lt (show (i j).val*R^j.val < radix P n by omega),
      Nat.mod_eq_of_lt (show (i j).val*R < radix P n by omega),
      show address i + radix P n - (i j).val*R^j.val =
        address i - (i j).val*R^j.val + radix P n by omega,
      show R + radix P n - 1 = R-1+radix P n by omega,Nat.add_mod_right,
      Nat.mod_eq_of_lt (show R-1 < radix P n by omega),
      Nat.mod_eq_of_lt (show address i-(i j).val*R^j.val < radix P n by omega),
      Nat.mod_eq_of_lt mA,Nat.mod_eq_of_lt mC,and_self]
  obtain ⟨z,run,⟨mem,k⟩,sum⟩ := dot_correct P X Y (dropTape tape 10) v
    (fun t => x (Function.update i j t)) (M (i j)) (by omega) (by omega)
    (by change 0%radix P n=0; simp) setup.1 base.2.1 (by change 0%radix P n=0; simp)
    setup.2.1 setup.2.2 re off cc
    (fun t => by rw [eq]; exact hx _) (fun t => hM _ _)
  refine ⟨z,.seq (straight_exec P X Y prepareDot tape s) run,
    (k 2 (by decide)).trans ri,?_,mem,sum⟩
  intro l hl
  exact (k l (by omega)).trans (keep l (by omega))

end XYSort.RAM.FM
end

-- Solutions.FastLayer
section
namespace XYSort.RAM.FM
open XYSort.Fast MS Count
variable {n R d a b c : ℕ} (P : Program) (X Y : Fin n → ℝ)
  (tape : ℕ → Fin (radix P n)) (s : Data)
theorem pass_correct (f : Cmd) (cost dst : ℕ)
    (y : Vec R d → ZMod (radix P n))
    (base : Base n s) (reg : 21<dst) (rb : s.reg dst=b) (rl : s.reg 24=R^d)
    (hb : b+R^d < radix P n)
    (compute : ∀ (i : Vec R d) (v : Data) (w : ℕ → Fin (radix P n)),
      v.reg 2=address i → Stable s v 21 → Frame s v b (R^d) →
      ∃ z, Exec P X Y w f v cost z ∧ z.reg 2 = address i ∧ Stable v z 21 ∧
        z.mem=v.mem ∧ z.reg 7=(y i).val) :
    ∃ z, Exec P X Y tape (pass dst f) s ((cost+2+3)*R^d+3) z ∧
      Stable s z 21 ∧ Frame s z b (R^d) ∧ At P n z b y := by
  let I (i : ℕ) (mem : ℕ → ℕ) :=
    (∀ j, j < b+i ∨ b+R^d ≤ j → mem j = s.mem j) ∧
    (∀ l, i ≤ address l → mem (b+address l) = (y l).val)
  have init : I (R^d) s.mem :=
    ⟨fun _ _ => rfl,fun l hl => False.elim ((address_lt l).not_ge hl)⟩
  have step (i : ℕ) (hi : i < R^d) (v : Data) (u : ℕ → Fin (radix P n))
      (vi : v.reg 2 = i) (keep : Stable s v 21) (inv : I (i+1) v.mem) :
      ∃ z, Exec P X Y u (.seq f (straight (send dst))) v (cost+2) z ∧ z.reg 2 = i ∧
        Stable v z 21 ∧ I i z.mem := by
    let l : Vec R d := finFunctionFinEquiv.symm ⟨i,hi⟩
    have al : address l = i := addr_eq hi
    obtain ⟨p,run,pi,stay,mem,out⟩ :=
      compute l v u (vi.trans al.symm) keep (fun j hj => inv.1 j (by omega))
    let z := calculate P X Y (dropTape u cost) p (send dst)
    have write (j : ℕ) : z.mem j =
        if j = b+i then (y l).val else v.mem j := by
      simp (config := {decide := true}) only [z,send,calculate,Prim.eval,Data.store,Data.write,
        Op.eval,if_false,if_true,(stay dst (by omega)).trans ((keep dst (by omega)).trans rb),
        pi,al,Nat.mod_eq_of_lt (show b+i < radix P n by omega),out,mem]
    refine ⟨z,.seq run (straight_exec P X Y (send dst) _ p),pi.trans al,?_,?_,?_⟩
    · intro j hj
      exact (show z.reg j=p.reg j from if_neg (by omega)).trans (stay j hj)
    · intro j hj
      rw [write,if_neg (by omega),inv.1 _ (by omega)]
    · intro m hm
      rw [write]
      split
      · rename_i e
        rw [show m = l from addr_inj (by omega)]
      · exact inv.2 m (by omega)
  obtain ⟨z,run,keep,frame,arr⟩ := exec_descend P X Y tape s 24 (R^d)
    (.seq f (straight (send dst))) (cost+2) I base.2.1 base.2.2 rl (by omega) init step
  exact ⟨z,run,keep,frame,fun l => arr l (Nat.zero_le _)⟩

def layerCost (R d : ℕ) := ((10+(10*R+2)+2+3)*R^d+3)+((2+2+3)*R^d+3)

theorem layer_correct (j : Fin d)
    {x : Vec R d → ZMod (radix P n)} {M : Mat R (ZMod (radix P n))}
    (base : Base n s)
    (ra : s.reg 22=a) (rb : s.reg 23=b) (rl : s.reg 24=R^d)
    (rr : s.reg 25=R) (rc : s.reg 26=c) (re : s.reg 27=R^j.val)
    (ha : a+R^d < radix P n) (hb : b+R^d < radix P n) (hc : c+R*R < radix P n)
    (sep : Apart a (R^d) b (R^d)) (tab : Apart c (R*R) b (R^d))
    (hx : At P n s a x) (hM : Table P n s c M) :
    ∃ z, Exec P X Y tape layer s (layerCost R d) z ∧ Stable s z 21 ∧
      (∀ k, (k<a ∨ a+R^d≤k) → (k<b ∨ b+R^d≤k) → z.mem k=s.mem k) ∧
      At P n z a (plate M j x) := by
  obtain ⟨v, run, stay, fr, out⟩ := pass_correct P X Y tape s cell (10+(10*R+2)) 23
    (plate M j x) base (by decide) rb rl hb
    (fun i v w vi keep fr => cell_correct P X Y w v i j (base_keep base keep) vi
      ((keep 22 (by decide)).trans ra) ((keep 25 (by decide)).trans rr)
      ((keep 26 (by decide)).trans rc) ((keep 27 (by decide)).trans re)
      ha hc (hx.move fr sep) (hM.move fr tab))
  obtain ⟨z, run', stay', fr', out'⟩ := pass_correct P X Y
    (dropTape tape ((10+(10*R+2)+2+3)*R^d+3)) v (straight copy) 2 22
    (plate M j x) (base_keep base stay) (by decide) ((stay 22 (by decide)).trans ra)
    ((stay 24 (by decide)).trans rl) ha (by
      intro i p w vi keep fp
      let q := calculate P X Y w p copy
      refine ⟨q,straight_exec P X Y copy w p,vi,?_,rfl,?_⟩
      · intro k hk
        simp only [q,calculate,copy,Prim.eval,Data.write,show k ≠ 3 by omega,
          show k ≠ 7 by omega,if_false]
      have := address_lt i
      have m := (fp (b+address i) (by unfold Apart at sep; omega)).trans (out i)
      simp (config := {decide:=true}) only [q,calculate,copy,Prim.eval,Data.write,Op.eval,
        if_false,if_true,(keep 23 (by decide)).trans ((stay 23 (by decide)).trans rb),
        vi,Nat.mod_eq_of_lt (show b+address i<radix P n by omega),m,
        Nat.mod_eq_of_lt (plate M j x i).val_lt])
  exact ⟨z,.seq run run',fun i hi => (stay' i hi).trans (stay i hi),
    fun k ka kb => (fr' k ka).trans (fr k kb),out'⟩

end XYSort.RAM.FM
end

-- Solutions.FastTensor
section
namespace XYSort.RAM.FM
open XYSort.Fast MS
variable {n R d a b c : ℕ} (P : Program) (X Y : Fin n → ℝ)
  (tape : ℕ → Fin (radix P n)) (s : Data)
def tensorCost (R d : ℕ) := 3+((layerCost R d+1+3)*d+2)

theorem tensor_correct
    {x : Vec R d → ZMod (radix P n)} {M : Mat R (ZMod (radix P n))}
    (base : Base n s)
    (ra : s.reg 22=a) (rb : s.reg 23=b) (rl : s.reg 24=R^d)
    (rr : s.reg 25=R) (rc : s.reg 26=c) (rd : s.reg 29=d)
    (hr : 0<R) (hd : 0<d) (fit : d<radix P n)
    (ha : a+R^d < radix P n) (hb : b+R^d < radix P n) (hc : c+R*R < radix P n)
    (sep : Apart a (R^d) b (R^d)) (tab : Apart c (R*R) b (R^d))
    (hx : At P n s a x) (hM : Table P n s c M)
    (ta : Apart c (R*R) a (R^d)) :
    ∃ z, Exec P X Y tape tensorCmd s (tensorCost R d) z ∧ Stable s z 29 ∧
      (∀ k, (k<a ∨ a+R^d≤k) → (k<b ∨ b+R^d≤k) → z.mem k=s.mem k) ∧
      At P n z a (tensor M x) := by
  let I (u : ℕ) (v : Data) :=
    (∀ k, k<2 ∨ k=9 ∨ (21<k ∧ k≤26) ∨ 29<k → v.reg k=s.reg k) ∧
    (∀ k, (k<a ∨ a+R^d≤k) → (k<b ∨ b+R^d≤k) → v.mem k=s.mem k) ∧
    v.reg 27=R^u ∧ Table P n v c M ∧ At P n v a (sweep M x u)
  let v := calculate P X Y tape s initTensor
  have init : I 0 v := by
    refine ⟨?_,fun _ _ _ => rfl,?_,hM,hx⟩
    · intro k hk
      simp only [v,calculate,initTensor,Prim.eval,Data.write,show k ≠ 27 by omega,
        show k ≠ 28 by omega,show k ≠ 29 by omega,if_false]
    · exact (Nat.mod_eq_of_lt (show 1<radix P n by omega)).trans (pow_zero R).symm
  have stop : v.reg 29=0+d-1 := by
    change (s.reg 29+radix P n-s.reg 1)%radix P n=_
    rw [rd,base.2.1,show d+radix P n-1=d-1+radix P n by omega,Nat.add_mod_right,
      Nat.mod_eq_of_lt (by omega),zero_add]
  have step (i : ℕ) (hi : i<d) (p : Data) (w : ℕ → Fin (radix P n))
      (st : p.reg 28=0+i) (sp : p.reg 29=0+d-1) (unit : p.reg 1=1)
      (inv : I i p) :
      ∃ q, Exec P X Y w tensorBody p (layerCost R d+1) q ∧
        q.reg 28=0+i ∧ q.reg 29=0+d-1 ∧ q.reg 1=1 ∧
        I (i+1) (q.write (radix P n) 28 (0+i+1)) := by
    obtain ⟨keep,frame,re,tbl,arr⟩ := inv
    have bp : Base n p := ⟨(keep 0 (by decide)).trans base.1,unit,
      (keep 9 (by decide)).trans base.2.2⟩
    have pr := (keep 25 (by decide)).trans rr
    obtain ⟨r,run,stay,fr,out⟩ := layer_correct P X Y w p ⟨i,hi⟩ bp
      ((keep 22 (by decide)).trans ra) ((keep 23 (by decide)).trans rb)
      ((keep 24 (by decide)).trans rl) pr ((keep 26 (by decide)).trans rc) re
      ha hb hc sep tab arr tbl
    let q := r.write (radix P n) 27 (r.reg 27*r.reg 25)
    have eq : Exec P X Y (dropTape w (layerCost R d)) (.bin 27 .mul 27 25) r 1 q := .prim _
    refine ⟨q,.seq run eq,(stay 28 (by decide)).trans st,(stay 29 (by decide)).trans sp,
      (stay 1 (by decide)).trans unit,?_,fun k ka kb => (fr k ka kb).trans (frame k ka kb),
      ?_,?_,?_⟩
    · intro k hk
      exact (show (q.write _ 28 _).reg k=q.reg k from if_neg (by omega)).trans
        ((show q.reg k=r.reg k from if_neg (by omega)).trans
          ((stay k (by omega)).trans (keep k hk)))
    · change (r.reg 27*r.reg 25)%radix P n=_
      have le := Nat.pow_le_pow_right hr (show i+1≤d from hi)
      rw [stay 27 (by decide),stay 25 (by decide),pr,re,← pow_succ,Nat.mod_eq_of_lt (by omega)]
    · intro l j
      have row := Nat.mul_le_mul_right R (show l.val+1≤R from l.isLt)
      rw [Nat.succ_mul] at row
      have := j.isLt
      unfold Apart at ta tab
      exact (fr (c+l.val*R+j.val) (by omega) (by omega)).trans (tbl _ _)
    · rw [XYSort.Fast.sweep,dif_pos hi]
      exact out
  obtain ⟨z,run,_,_,_,keep,frame,_,_,arr⟩ := exec_range (cur:=28) (last:=29) (one:=1)
    (base:=0) (m:=d) P X Y (dropTape tape 3) v tensorBody I (layerCost R d+1)
    (by decide) (by decide) (by omega) (by omega) (by change 0%radix P n=0; simp)
    stop base.2.1 init step
  exact ⟨z,.seq (straight_exec P X Y initTensor tape s) run,
    fun k hk => keep k (by omega),frame,arr⟩

end XYSort.RAM.FM
end

-- Solutions.FastPoint
section
namespace XYSort.RAM.FM
open XYSort.Fast MS Count
theorem pointwise_correct {n R d a b : ℕ} (P : Program) (X Y : Fin n → ℝ)
    (tape : ℕ → Fin (radix P n)) (s : Data) {x y : Vec R d → ZMod (radix P n)}
    (base : Base n s) (ra : s.reg 22 = a) (rb : s.reg 23 = b) (rl : s.reg 24 = R^d)
    (ha : a+R^d < radix P n) (hb : b+R^d < radix P n) (sep : Apart a (R^d) b (R^d))
    (hx : At P n s a x) (hy : At P n s b y) :
    ∃ t ≤ 20*R^d+3, ∃ z, Exec P X Y tape pointwise s t z ∧ Stable s z 21 ∧
      Frame s z a (R^d) ∧ At P n z a (fun i => x i * y i) := by
  let I (i : ℕ) (mem : ℕ → ℕ) :=
    (∀ j, j < a+i ∨ a+R^d ≤ j → mem j = s.mem j) ∧
    (∀ l, i ≤ address l → mem (a+address l) = (x l * y l).val)
  have init : I (R^d) s.mem :=
    ⟨fun _ _ => rfl,fun l hl => False.elim ((address_lt l).not_ge hl)⟩
  have step (i : ℕ) (hi : i < R^d) (v : Data) (u : ℕ → Fin (radix P n))
      (vi : v.reg 2 = i) (keep : Stable s v 21) (inv : I (i+1) v.mem) :
      ∃ z, Exec P X Y u (straight point) v 6 z ∧ z.reg 2 = i ∧
        Stable v z 21 ∧ I i z.mem := by
    let l : Vec R d := finFunctionFinEquiv.symm ⟨i,hi⟩
    have al : address l = i := addr_eq hi
    have vx := (inv.1 (a+i) (by omega)).trans (by simpa only [al] using hx l :
      s.mem (a+i) = (x l).val)
    have vy := (inv.1 (b+i) (by unfold Apart at sep; omega)).trans (by simpa only [al] using hy l :
      s.mem (b+i) = (y l).val)
    let z := calculate P X Y u v point
    have write (j : ℕ) : z.mem j =
        if j = a+i then (x l * y l).val else v.mem j := by
      simp (config := {decide := true}) only [z,point,calculate,Prim.eval,Data.store,Data.write,
        Op.eval,if_false,if_true,(keep 22 (by decide)).trans ra,(keep 23 (by decide)).trans rb,
        vi,Nat.mod_eq_of_lt (show a+i < radix P n by omega),
        Nat.mod_eq_of_lt (show b+i < radix P n by omega),vx,vy,
        Nat.mod_eq_of_lt (ZMod.val_lt (x l)),Nat.mod_eq_of_lt (ZMod.val_lt (y l)), ZMod.val_mul]
    refine ⟨z,straight_exec P X Y point u v,vi,?_,?_,?_⟩
    · intro j hj
      simp only [z,point,calculate,Prim.eval,Data.store,Data.write,show j ≠ 3 by omega,
        show j ≠ 4 by omega,show j ≠ 5 by omega,show j ≠ 6 by omega,if_false]
    · intro j hj
      rw [write,if_neg (by omega),inv.1 _ (by omega)]
    · intro m hm
      rw [write]
      split
      · rename_i e
        rw [show m = l from addr_inj (by omega)]
      · exact inv.2 m (by omega)
  obtain ⟨z,run,keep,frame,arr⟩ := exec_descend P X Y tape s 24 (R^d)
    (straight point) 6 I base.2.1 base.2.2 rl (by omega) init step
  exact ⟨_,by omega,z,run,keep,frame,fun l => arr l (Nat.zero_le _)⟩

end XYSort.RAM.FM
end

-- Solutions.FastDispatch
section
namespace XYSort.RAM.FM
open XYSort.Fast MS
variable {n R d a b c : ℕ} (P : Program) (X Y : Fin n → ℝ)
  (tape : ℕ → Fin (radix P n)) (s : Data)
theorem dispatch_correct {src mat : ℕ}
    {x : Vec R d → ZMod (radix P n)} {M : Mat R (ZMod (radix P n))}
    (hs : 29<src) (hm : 29<mat)
    (base : Base n s)
    (ra : s.reg src=a) (rb : s.reg 32=b) (rl : s.reg 33=R^d)
    (rr : s.reg 34=R) (rc : s.reg mat=c) (rd : s.reg 35=d)
    (hr : 0<R) (hd : 0<d) (fit : d<radix P n)
    (ha : a+R^d < radix P n) (hb : b+R^d < radix P n) (hc : c+R*R < radix P n)
    (sep : Apart a (R^d) b (R^d)) (tab : Apart c (R*R) b (R^d))
    (hx : At P n s a x) (hM : Table P n s c M)
    (ta : Apart c (R*R) a (R^d)) :
    ∃ z, Exec P X Y tape (dispatch src mat) s (6+tensorCost R d) z ∧ Stable s z 29 ∧
      (∀ k, (k<a ∨ a+R^d≤k) → (k<b ∨ b+R^d≤k) → z.mem k=s.mem k) ∧
      At P n z a (tensor M x) := by
  let p := calculate P X Y tape s (dispatchCode src mat)
  have keep : Stable s p 29 := by
    intro i hi
    simp only [p,calculate,dispatchCode,Prim.eval,Data.write,show i ≠ 22 by omega,
      show i ≠ 23 by omega,show i ≠ 24 by omega,show i ≠ 25 by omega,show i ≠ 26 by omega,
      show i ≠ 29 by omega,if_false]
  have rfit : R≤R^d := Nat.le_self_pow (show d≠0 by omega) R
  have regs : p.reg 22=a ∧ p.reg 23=b ∧ p.reg 24=R^d ∧ p.reg 25=R ∧
      p.reg 26=c ∧ p.reg 29=d := by
    simp (config := {decide := true}) only [p,calculate,dispatchCode,Prim.eval,Data.write,Op.eval,
      if_false,if_true,ra,rb,rl,rr,rd,rc,base.2.2,Nat.add_zero,show mat≠22 by omega,
      show mat≠23 by omega,show mat≠24 by omega,show mat≠25 by omega,
      Nat.mod_eq_of_lt (show a<radix P n by omega),Nat.mod_eq_of_lt (show b<radix P n by omega),
      Nat.mod_eq_of_lt (show R^d<radix P n by omega),Nat.mod_eq_of_lt (show R<radix P n by omega),
      Nat.mod_eq_of_lt (show c<radix P n by omega),Nat.mod_eq_of_lt fit,and_self]
  obtain ⟨pa,pb,pl,pr,pc,pd⟩ := regs
  obtain ⟨z,run,stay,frame,out⟩ := tensor_correct P X Y (dropTape tape 6) p
    (base_keep base keep) pa pb pl pr pc pd hr hd fit ha hb hc sep tab hx hM ta
  exact ⟨z,.seq (straight_exec P X Y (dispatchCode src mat) tape s) run,
    fun i hi => (stay i hi).trans (keep i hi),frame,out⟩

theorem runPoint_correct {x y : Vec R d → ZMod (radix P n)}
    (base : Base n s) (ra : s.reg 30=a) (rb : s.reg 31=b) (rl : s.reg 33=R^d)
    (ha : a+R^d < radix P n) (hb : b+R^d < radix P n) (sep : Apart a (R^d) b (R^d))
    (hx : At P n s a x) (hy : At P n s b y) :
    ∃ t ≤ 20*R^d+6, ∃ z, Exec P X Y tape runPoint s t z ∧ Stable s z 29 ∧
      Frame s z a (R^d) ∧ At P n z a (fun i => x i * y i) := by
  let p := calculate P X Y tape s pointCode
  have keep : Stable s p 29 := by
    intro i hi
    simp only [p,calculate,pointCode,Prim.eval,Data.write,show i ≠ 22 by omega,
      show i ≠ 23 by omega,show i ≠ 24 by omega,if_false]
  have regs : p.reg 22=a ∧ p.reg 23=b ∧ p.reg 24=R^d := by
    simp (config := {decide := true}) only [p,calculate,pointCode,Prim.eval,Data.write,Op.eval,
      if_false,if_true,ra,rb,rl,base.2.2,Nat.add_zero,
      Nat.mod_eq_of_lt (show a<radix P n by omega),Nat.mod_eq_of_lt (show b<radix P n by omega),
      Nat.mod_eq_of_lt (show R^d<radix P n by omega),and_self]
  obtain ⟨t,ht,z,run,stay,frame,out⟩ := pointwise_correct P X Y (dropTape tape 3) p
    (base_keep base keep) regs.1 regs.2.1 regs.2.2 ha hb sep hx hy
  exact ⟨3+t,by omega,z,.seq (straight_exec P X Y pointCode tape s) run,
    fun i hi => (stay i (by omega)).trans (keep i hi),frame,out⟩

end XYSort.RAM.FM
end

-- Solutions.FastKernel
section
namespace XYSort.RAM.FM
open XYSort.Fast MS
variable {n R d a u v w : ℕ} (P : Program) (X Y : Fin n → ℝ)
  (tape : ℕ → Fin (radix P n)) (s : Data)
theorem kernel_cost {q : ℕ} (hr : 0 < R) (hq : q ≤ 20*R^d+6) :
    (6+tensorCost R d)+((6+tensorCost R d)+(q+(6+tensorCost R d))) ≤
      (30*R+200)*(d+1)*R^d := by
  have hn : 1 ≤ R^d := Nat.pow_pos hr
  have hdn := Nat.mul_le_mul_left d hn
  rw [Nat.mul_one,Nat.mul_comm d] at hdn
  rw [tensorCost,layerCost]
  ring_nf
  omega

theorem kernel_correct
    {x y : Vec R d → ZMod (radix P n)}
    {U V W : Mat R (ZMod (radix P n))}
    (base : Base n s)
    (ra : s.reg 30=a) (rb : s.reg 31=a+R^d) (rc : s.reg 32=a+2*R^d)
    (rl : s.reg 33=R^d) (rr : s.reg 34=R) (rd : s.reg 35=d)
    (ru : s.reg 36=u) (rv : s.reg 37=v) (rw : s.reg 38=w)
    (hr : 0<R) (hd : 0<d) (fit : d<radix P n)
    (ha : a+3*R^d < radix P n)
    (hu : u+R*R < radix P n) (hv : v+R*R < radix P n) (hw : w+R*R < radix P n)
    (su : Apart u (R*R) a (3*R^d)) (sv : Apart v (R*R) a (3*R^d))
    (sw : Apart w (R*R) a (3*R^d))
    (hx : At P n s a x) (hy : At P n s (a+R^d) y)
    (tU : Table P n s u U) (tV : Table P n s v V) (tW : Table P n s w W) :
    ∃ t ≤ (30*R+200)*(d+1)*R^d, ∃ z, Exec P X Y tape kernel s t z ∧
      Stable s z 29 ∧ Frame s z a (3*R^d) ∧ At P n z a (op U V W x y) := by
  unfold Apart at su sv sw
  have ha' : a+R^d < radix P n := by omega
  have hb' : (a+R^d)+R^d < radix P n := by omega
  have hc' : (a+2*R^d)+R^d < radix P n := by omega
  obtain ⟨p,r₁,k₁,f₁,o₁⟩ := dispatch_correct P X Y tape s (src:=30) (mat:=36)
    (by decide) (by decide) base ra rc rl rr ru rd hr hd fit ha' hc' hu
    (.inl (by omega)) (by unfold Apart; omega) hx tU (by unfold Apart; omega)
  have s₁ : Frame s p a (3*R^d) := fun i hi => f₁ i (by omega) (by omega)
  have y₁ : At P n p (a+R^d) y := by
    intro i
    have := address_lt i
    exact (f₁ _ (by omega) (by omega)).trans (hy i)
  let w₁ := dropTape tape (6+tensorCost R d)
  obtain ⟨q,r₂,k₂,f₂,o₂⟩ := dispatch_correct P X Y w₁ p (src:=31) (mat:=37)
    (by decide) (by decide) (base_keep base k₁) ((k₁ 31 (by decide)).trans rb)
    ((k₁ 32 (by decide)).trans rc) ((k₁ 33 (by decide)).trans rl) ((k₁ 34 (by decide)).trans rr)
    ((k₁ 37 (by decide)).trans rv) ((k₁ 35 (by decide)).trans rd) hr hd fit hb' hc' hv
    (.inl (by omega)) (by unfold Apart; omega) y₁ (tV.move s₁ sv) (by unfold Apart; omega)
  have s₂ : Frame s q a (3*R^d) :=
    fun i hi => (f₂ i (by omega) (by omega)).trans (s₁ i hi)
  have g₂ : Stable s q 29 := fun i hi => (k₂ i hi).trans (k₁ i hi)
  have x₂ : At P n q a (tensor U x) := by
    intro i
    have := address_lt i
    exact (f₂ _ (by omega) (by omega)).trans (o₁ i)
  let w₂ := dropTape w₁ (6+tensorCost R d)
  obtain ⟨t,ht,r,r₃,k₃,f₃,o₃⟩ := runPoint_correct P X Y w₂ q (base_keep base g₂)
    ((g₂ 30 (by decide)).trans ra) ((g₂ 31 (by decide)).trans rb)
    ((g₂ 33 (by decide)).trans rl) ha' hb' (.inl le_rfl) x₂ o₂
  have s₃ : Frame s r a (3*R^d) :=
    fun i hi => (f₃ i (by omega)).trans (s₂ i hi)
  have g₃ : Stable s r 29 := fun i hi => (k₃ i hi).trans (g₂ i hi)
  obtain ⟨z,r₄,k₄,f₄,o₄⟩ := dispatch_correct P X Y (dropTape w₂ t) r (src:=30) (mat:=38)
    (by decide) (by decide) (base_keep base g₃) ((g₃ 30 (by decide)).trans ra)
    ((g₃ 32 (by decide)).trans rc) ((g₃ 33 (by decide)).trans rl) ((g₃ 34 (by decide)).trans rr)
    ((g₃ 38 (by decide)).trans rw) ((g₃ 35 (by decide)).trans rd) hr hd fit ha' hc' hw
    (.inl (by omega)) (by unfold Apart; omega) o₃ (tW.move s₃ sw) (by unfold Apart; omega)
  exact ⟨_,kernel_cost hr ht,z,.seq r₁ (.seq r₂ (.seq r₃ r₄)),
    fun i hi => (k₄ i hi).trans (g₃ i hi),
    fun i hi => (f₄ i (by omega) (by omega)).trans (s₃ i hi),o₄⟩

end XYSort.RAM.FM
end

-- Solutions.FastInstall
section
namespace XYSort.RAM.FM
open XYSort.Fast MS
variable {n R a : ℕ}
private theorem installList_props (M : Mat R ℤ) (is : List (Fin R × Fin R)) :
    ClockSafe (installList M is) ∧ ClockDeterministic (installList M is) := by
  induction is with
  | nil => exact ⟨rfl,rfl⟩
  | cons p is ih =>
    rcases p with ⟨i,j⟩
    unfold ClockSafe ClockDeterministic at *
    rw [installList,Cmd.clockSafe,Cmd.clockDeterministic,ih.1,ih.2]
    exact ⟨rfl,rfl⟩

theorem install_det (M : Mat R ℤ) : ClockDeterministic (install M) :=
  (installList_props M _).2

private theorem signed_word {r : ℕ} [NeZero r] (x : ℤ) :
    (x.toNat%r+r-(-x).toNat%r)%r = (x : ZMod r).val := by
  have hr : (-x).toNat%r ≤ x.toNat%r+r :=
    (Nat.mod_lt _ (NeZero.pos r)).le.trans (Nat.le_add_left _ _)
  rw [← ZMod.val_natCast,Nat.cast_sub hr,Nat.cast_add,ZMod.natCast_mod,ZMod.natCast_mod,
    ZMod.natCast_self,add_zero]
  have e : (x.toNat:ℤ) - ((-x).toNat:ℤ) = x := by omega
  exact congrArg ZMod.val (by simpa only [Int.cast_sub,Int.cast_natCast] using congrArg (fun z : ℤ => (z : ZMod r)) e)

private theorem matrix_off (i j : Fin R) :
    i.val*R+j.val < R*R := by
  have le := Nat.mul_le_mul_right R (show i.val+1≤R from i.isLt)
  rw [Nat.succ_mul] at le
  omega

private theorem matrix_inj {i j k l : Fin R}
    (h : a+i.val*R+j.val = a+(k.val*R+l.val)) : (i,j)=(k,l) := by
  have e : i.val=k.val := by
    rcases lt_trichotomy i.val k.val with lt|eq|gt
    · have le := Nat.mul_le_mul_right R (show i.val+1≤k.val from lt)
      rw [Nat.succ_mul] at le
      omega
    · exact eq
    · have le := Nat.mul_le_mul_right R (show k.val+1 ≤ i.val from gt)
      rw [Nat.succ_mul] at le
      omega
  rw [e] at h
  exact Prod.ext (Fin.ext e) (Fin.ext (by change j.val=l.val; omega))

private theorem installList_correct (P : Program) (X Y : Fin n → ℝ)
    (tape : ℕ → Fin (radix P n)) (s : Data) (M : Mat R ℤ) (is : List (Fin R × Fin R))
    (ra : s.reg 22=a) (ha : a+R*R < radix P n) :
    ∃ z, Exec P X Y tape (installList M is) s (6*is.length) z ∧ Stable s z 21 ∧
      Frame s z a (R*R) ∧ ∀ i j : Fin R, z.mem (a+i.val*R+j.val) =
        if (i,j)∈is then (M i j : ZMod (radix P n)).val else s.mem (a+i.val*R+j.val) := by
  induction is with
  | nil =>
    rw [installList,List.length_nil,mul_zero]
    exact ⟨s,.skip,fun _ _ => rfl,fun _ _ => rfl,fun _ _ => if_neg (by simp) |>.symm⟩
  | cons p is ih =>
    obtain ⟨k,l⟩ := p
    obtain ⟨w,ew,sw,fw,tw⟩ := ih
    let z := calculate P X Y (dropTape tape (6*is.length)) w
      (installOps (k.val*R+l.val) (M k l))
    have ez : Exec P X Y (dropTape tape (6*is.length))
        (straight (installOps (k.val*R+l.val) (M k l))) w 6 z :=
      straight_exec P X Y _ _ _
    have off := matrix_off k l
    have w22 := (sw 22 (by decide)).trans ra
    have writes (m : ℕ) : z.mem m = if m=a+(k.val*R+l.val) then
        (M k l : ZMod (radix P n)).val else w.mem m := by
      simp (config := {decide := true}) only [z,installOps,calculate,Prim.eval,Data.store,
        Data.write,Op.eval,if_true,if_false,w22,
        Nat.mod_eq_of_lt (show k.val*R+l.val<radix P n by omega),
        Nat.mod_eq_of_lt (show a+(k.val*R+l.val)<radix P n by omega),signed_word]
    rw [List.length_cons,Nat.mul_succ,installList]
    refine ⟨z,.seq ew ez,?_,?_,?_⟩
    · intro m hm
      simp only [z,installOps,calculate,Prim.eval,Data.write,Data.store,if_false,
        show m≠2 by omega,show m≠3 by omega,sw m hm]
    · intro m hm
      rw [writes,if_neg (by omega),fw _ hm]
    · intro i j
      simp only [writes,List.mem_cons]
      by_cases e : (i,j)=(k,l)
      · obtain ⟨rfl,rfl⟩ := Prod.mk.inj e
        rw [if_pos (by omega),if_pos (Or.inl rfl)]
      · simp only [if_neg (fun eq => e (matrix_inj eq)),or_iff_right e,tw]

theorem install_correct (P : Program) (X Y : Fin n → ℝ)
    (tape : ℕ → Fin (radix P n)) (s : Data) (M : Mat R ℤ) (_base : Base n s)
    (ra : s.reg 22=a) (ha : a+R*R < radix P n) :
    ∃ t ≤ 10*R*R+1, ∃ z, Exec P X Y tape (install M) s t z ∧ Stable s z 21 ∧
      Frame s z a (R*R) ∧ Table P n z a (fun i j => (M i j : ZMod (radix P n))) := by
  obtain ⟨z,ez,sz,fz,tz⟩ := installList_correct P X Y tape s M Finset.univ.toList ra ha
  refine ⟨_,?_,z,ez,sz,fz,?_⟩
  · simp only [Finset.length_toList, Finset.card_univ,Fintype.card_prod,Fintype.card_fin,
      Nat.mul_assoc]
    omega
  · intro i j
    simpa using tz i j

end XYSort.RAM.FM
end

-- Solutions.FastExponent
section
namespace XYSort.RAM.FM
open XYSort.Fast MS Finset
variable {n K d : ℕ}
private def digit (K x j : ℕ) := x/(2*K)^j%(2*K)

private def digPrefix (K x h : ℕ) := ∑ j ∈ range h, digit K x j * K^j

private def flag (K x : ℕ) : ℕ → ℕ
  | 0 => 1
  | h+1 => if K ≤ digit K x h then 0 else flag K x h

private theorem flag_eq (K x h : ℕ) :
    flag K x h = if ∀ j : Fin h, digit K x j.val < K then 1 else 0 := by
  induction h with
  | zero => simp [flag]
  | succ h ih =>
    have iff : (∀ j : Fin (h+1), digit K x j.val < K) ↔
        (∀ j : Fin h, digit K x j.val < K) ∧ digit K x h < K := by
      constructor
      · intro H
        exact ⟨fun j => H j.castSucc,H (Fin.last h)⟩
      rintro ⟨g,w⟩ j
      by_cases e : j.val=h
      · rw [e]; exact w
      · exact g ⟨j.val,by omega⟩
    simp only [flag,ih,iff]
    split_ifs <;> grind

private theorem flag_full (i : Vec (2*K) d) :
    flag K (address i) d = (if Fits K i then 1 else 0) := by
  rw [flag_eq]
  simp only [digit,address_digit,Fits]

private theorem prefix_full (i : Vec (2*K) d) :
    digPrefix K (address i) d = exponent K i := by
  rw [digPrefix,← Fin.sum_univ_eq_sum_range (fun j => digit K (address i) j*K^j)]
  simp only [digit,address_digit,exponent]

private theorem prefix_next (K x j : ℕ) :
    digPrefix K x (j+1) = digPrefix K x j + digit K x j*K^j := sum_range_succ _ _

private theorem prefix_lt (x h : ℕ) (hk : 2≤K) :
    digPrefix K x h < (2*K)^h := by
  induction h with
  | zero => simp [digPrefix]
  | succ j ih =>
    have dg : digit K x j < 2*K := Nat.mod_lt _ (by omega)
    have le := Nat.mul_le_mul_right ((2*K)^j) dg
    rw [Nat.succ_mul, Nat.mul_comm (2*K) (_^_)] at le
    have sub := Nat.mul_le_mul_left (digit K x j) (Nat.pow_le_pow_left (show K≤2*K by omega) j)
    rw [prefix_next,pow_succ]
    omega

theorem axis_room {R : ℕ} (hk : 2≤K) (space : 4*((2*K)^d)^3+2<R) :
    (2*K)^d+1<R ∧ d+1<R ∧ 1<R := by
  have le : (2*K)^d ≤ ((2*K)^d)^3 := Nat.le_self_pow (by decide) _
  have lt : d < (2*K)^d := Nat.lt_two_pow_self.trans_le
    (Nat.pow_le_pow_left (by omega) _)
  omega

theorem exponent_correct (P : Program) (X Y : Fin n → ℝ)
    (tape : ℕ → Fin (radix P n)) (s : Data) (i : Vec (2*K) d)
    (hk : 2≤K) (space : 4*((2*K)^d)^3+2<radix P n)
    (base : Base n s) (ri : s.reg 20=address i)
    (r25 : s.reg 25=2*K) (r26 : s.reg 26=K) (r27 : s.reg 27=d) :
    ∃ u ≤ 30*(d+1), ∃ z, Exec P X Y tape exponentCmd s u z ∧ z.mem=s.mem ∧ Stable s z 19 ∧
      z.reg 2=exponent K i ∧ z.reg 3=(if Fits K i then 1 else 0) := by
  obtain ⟨size,hd,one⟩ := axis_room hk space
  let x := address i
  have addr : x < radix P n := (address_lt i).trans (by omega)
  let I := fun (j : ℕ) (w : Data) =>
    w.mem=s.mem ∧ Stable s w 19 ∧ w.reg 2=digPrefix K x j ∧
    w.reg 3=flag K x j ∧ w.reg 5=K^j ∧ w.reg 6=(2*K)^j
  let y := calculate P X Y tape s expInit
  have ey : Exec P X Y tape (straight expInit) s 5 y := straight_exec P X Y expInit tape s
  have sy (l : ℕ) (hl : l<2 ∨ 6<l) : y.reg l = s.reg l := by
    simp only [y,expInit,calculate,Prim.eval,Data.write,if_false,
      show l≠2 by omega,show l≠3 by omega,show l≠4 by omega,show l≠5 by omega,show l≠6 by omega]
  have start : I 0 y := by
    refine ⟨rfl,fun j hj => sy j (by omega),?_,?_,?_,?_⟩ <;>
      simp (config := {decide := true}) [y,expInit,calculate,Prim.eval,Data.write,digPrefix,flag,
        Nat.mod_eq_of_lt one]
  have step (j : ℕ) (hj : j<d) (w : Data) (τ : ℕ → Fin (radix P n))
      (cur : w.reg 4=1+j) (stop : w.reg 27=1+d-1) (unit : w.reg 1=1) (inv : I j w) :
      ∃ b, Exec P X Y τ expStep w 8 b ∧ b.reg 4=1+j ∧ b.reg 27=1+d-1 ∧ b.reg 1=1 ∧
        I (j+1) (b.write (radix P n) 4 (1+j+1)) := by
    obtain ⟨mw,sw,w2,w3,w5,w6⟩ := inv
    let v := calculate P X Y τ w expOps
    have ev : Exec P X Y τ (straight expOps) w 6 v := straight_exec P X Y expOps τ w
    have sv (l : ℕ) (hl : l<2 ∨ l=3 ∨ l=4 ∨ 8<l) : v.reg l=w.reg l := by
      simp only [v,expOps,calculate,Prim.eval,Data.write,if_false,show l≠2 by omega,
        show l≠5 by omega,show l≠6 by omega,show l≠7 by omega,show l≠8 by omega]
    have quot : x/(2*K)^j < radix P n := (Nat.div_le_self _ _).trans_lt addr
    have dg : digit K x j < radix P n := (Nat.mod_le _ _).trans_lt quot
    have bp : (2*K)^(j+1)<radix P n :=
      (Nat.pow_le_pow_right (by omega) hj).trans_lt (by omega)
    have kp : K^(j+1)<radix P n :=
      (Nat.pow_le_pow_left (show K≤2*K by omega) _).trans_lt bp
    have ph := (prefix_lt x (j+1) hk).trans bp
    have high : digPrefix K x j + digit K x j*K^j <radix P n := (prefix_next K x j) ▸ ph
    have mul : digit K x j*K^j<radix P n := by omega
    have vals : v.reg 2=digPrefix K x (j+1) ∧ v.reg 5=K^(j+1) ∧ v.reg 6=(2*K)^(j+1) ∧
        v.reg 7=digit K x j := by
      have h20 : w.reg 20=x := (sw 20 (by decide)).trans ri
      have h25 := (sw 25 (by decide)).trans r25
      have h26 := (sw 26 (by decide)).trans r26
      rw [pow_succ] at bp kp
      unfold digit at dg high mul
      simp (config := {decide := true}) only [v,expOps,calculate,Prim.eval,Data.write,Op.eval,
        if_false,if_true,w2,w5,w6,h20,h25,h26,Nat.mod_eq_of_lt quot,Nat.mod_eq_of_lt dg,
        Nat.mod_eq_of_lt mul,Nat.mod_eq_of_lt high,Nat.mod_eq_of_lt bp,Nat.mod_eq_of_lt kp,
        prefix_next,digit,pow_succ,and_self]
    have v26 := (sv 26 (by decide)).trans ((sw 26 (by decide)).trans r26)
    have choose : ∃ b, Exec P X Y (dropTape τ 6) expFlag v 2 b ∧ b.mem=v.mem ∧
        (∀ l, l≠3 → b.reg l=v.reg l) ∧ b.reg 3=flag K x (j+1) := by
      rw [flag]
      split
      next yes =>
        have le : v.reg 26≤v.reg 7 := by rw [v26,vals.2.2.2]; exact yes
        refine ⟨_,.ifTrue le (.prim _),rfl,fun _ h => if_neg h,Nat.zero_mod _⟩
      next no =>
        have gt : ¬ v.reg 26≤v.reg 7 := by rw [v26,vals.2.2.2]; exact no
        exact ⟨v,.ifFalse gt .skip,rfl,fun _ _ => rfl,(sv _ (by decide)).trans w3⟩
    obtain ⟨b,eb,mb,sb,b3⟩ := choose
    refine ⟨b,.seq ev eb,?_,?_,?_,mb.trans mw,?_,?_,?_,?_,?_⟩
    · rw [sb _ (by decide),sv _ (by decide),cur]
    · rw [sb _ (by decide),sv _ (by decide),stop]
    · rw [sb _ (by decide),sv _ (by decide),unit]
    · intro l hl
      exact (show (b.write (radix P n) 4 (1+j+1)).reg l=b.reg l from if_neg (by omega)).trans
        ((sb l (by omega)).trans ((sv l (by omega)).trans (sw l hl)))
    · exact (sb _ (by decide)).trans vals.1
    · exact b3
    · exact (sb _ (by decide)).trans vals.2.1
    · exact (sb _ (by decide)).trans vals.2.2.1
  obtain ⟨z,ez,_,_,_,mz,sz,z2,z3,_⟩ := exec_range (base:=1) (m:=d) (cur:=4) (last:=27) (one:=1)
    P X Y (dropTape tape 5) y expStep I 8 (by decide) (by decide)
    (by omega) (by omega) (Nat.mod_eq_of_lt one) ((sy 27 (by decide)).trans (by omega))
    ((sy 1 (by decide)).trans base.2.1) start step
  exact ⟨_,by omega,z,.seq ey ez,mz,sz,z2.trans (prefix_full i),z3.trans (flag_full i)⟩

end XYSort.RAM.FM
end

-- Solutions.FastPad
section
namespace XYSort.RAM.FM
open XYSort.Fast MS
variable {n K d : ℕ}
theorem fits_exponent_lt {i : Vec (2*K) d} (h : Fits K i) :
    exponent K i < K^d := by
  let j : Vec K d := fun l => ⟨(i l).val,h l⟩
  have e : address j=exponent K i := by
    unfold address
    rw [finFunctionFinEquiv_apply]
    rfl
  exact e ▸ address_lt j

private theorem padRead_correct (P : Program) (X Y : Fin n → ℝ)
    (tape : ℕ → Fin (radix P n)) (s : Data) (a x : ℕ) (i : Vec (2*K) d)
    (af : a+K^d<radix P n)
    (r2 : s.reg 2=exponent K i) (r3 : s.reg 3=(if Fits K i then 1 else 0))
    (r9 : s.reg 9=0) (ra : s.reg 22=a)
    (src : ∀ j<K^d, s.mem (a+j)=x/2^j%2) :
    ∃ u ≤ 4, ∃ z, Exec P X Y tape padRead s u z ∧ z.mem=s.mem ∧ Stable s z 19 ∧
      z.reg 2 = ((source K x i : ZMod (radix P n))).val := by
  by_cases h : Fits K i
  · have gt : ¬s.reg 3≤s.reg 9 := by rw [r3,if_pos h,r9]; decide
    let z := calculate P X Y (dropTape tape 1) s padLoad
    have ex : Exec P X Y (dropTape tape 1) (straight padLoad) s 2 z :=
      straight_exec P X Y padLoad _ _
    refine ⟨4,le_rfl,z,.ifFalse gt ex,rfl,?_,?_⟩
    · intro l hl
      simp only [z,padLoad,calculate,Prim.eval,Data.write,if_false,show l≠2 by omega]
    have bound := fits_exponent_lt h
    simp (config := {decide := true}) only [z,padLoad,calculate,Prim.eval,Data.write,Op.eval,
      if_true,r2,ra,Nat.mod_eq_of_lt (show a+exponent K i < radix P n by omega),
      src _ bound,source,if_pos h,ZMod.val_natCast]
  · have le : s.reg 3≤s.reg 9 := by rw [r3,if_neg h,r9]
    refine ⟨2,by decide,_,.ifTrue le (.prim _),rfl,fun l hl => if_neg (by omega),?_⟩
    change 0 % radix P n = _
    simp [source,h]

set_option maxHeartbeats 800000 in
theorem pad_correct (P : Program) (X Y : Fin n → ℝ)
    (tape : ℕ → Fin (radix P n)) (s : Data) (a b x : ℕ)
    (hk : 2≤K) (space : 4*((2*K)^d)^3+2<radix P n)
    (af : a+K^d<radix P n) (bf : b+(2*K)^d<radix P n)
    (sep : Apart a (K^d) b ((2*K)^d)) (base : Base n s)
    (ra : s.reg 22=a) (rb : s.reg 23=b) (r24 : s.reg 24=(2*K)^d)
    (r25 : s.reg 25=2*K) (r26 : s.reg 26=K) (r27 : s.reg 27=d)
    (src : ∀ j<K^d, s.mem (a+j)=x/2^j%2) :
    ∃ u ≤ 60*(d+1)*((2*K)^d), ∃ z, Exec P X Y tape padCmd s u z ∧ Stable s z 29 ∧
      Frame s z b ((2*K)^d) ∧
      At P n z b (fun i : Vec (2*K) d => (source K x i : ZMod (radix P n))) := by
  have pos : 0 < (2*K)^d := by positivity
  let I := fun (j : ℕ) (w : Data) =>
    Stable s w 21 ∧ Frame s w b ((2*K)^d) ∧
    ∀ i : Vec (2*K) d, address i < j →
      w.mem (b+address i) = ((source K x i : ZMod (radix P n))).val
  let y := calculate P X Y tape s padInit
  have ey : Exec P X Y tape (straight padInit) s 2 y := straight_exec P X Y padInit tape s
  have sy : Stable s y 21 := by
    intro l hl
    simp only [y,padInit,calculate,Prim.eval,Data.write,if_false,show l≠20 by omega,
      show l≠21 by omega]
  have y20 : y.reg 20=0 := by simp [y,padInit,calculate,Prim.eval,Data.write]
  have y21 : y.reg 21=0+(2*K)^d-1 := by
    simp (config := {decide := true}) only [y,padInit,calculate,Prim.eval,Data.write,Op.eval,
      if_true,if_false,r24,base.2.1,show (2*K)^d+radix P n-1 = (2*K)^d-1+radix P n by omega,
      Nat.add_mod_right, Nat.mod_eq_of_lt (show (2*K)^d-1<radix P n by omega),zero_add]
  have start : I 0 y := ⟨sy,fun _ _ => rfl,fun _ h => absurd h (Nat.not_lt_zero _)⟩
  have step (j : ℕ) (hj : j<(2*K)^d) (w : Data) (τ : ℕ → Fin (radix P n))
      (cur : w.reg 20=0+j) (stop : w.reg 21=0+(2*K)^d-1) (unit : w.reg 1=1)
      (inv : I j w) :
      ∃ t z, Exec P X Y τ padStep w t z ∧ 0≤t ∧ t≤30*(d+1)+6 ∧
        z.reg 20=0+j ∧ z.reg 21=0+(2*K)^d-1 ∧ z.reg 1=1 ∧
        I (j+1) (z.write (radix P n) 20 (0+j+1)) := by
    obtain ⟨sw,mw,atw⟩ := inv
    let i : Vec (2*K) d := finFunctionFinEquiv.symm (⟨j,hj⟩ : Fin ((2*K)^d))
    have hi : address i=j := addr_eq hj
    obtain ⟨u,hu,v,ev,mv,sv,v2,v3⟩ := exponent_correct P X Y τ w i hk space
      (base_keep base sw) (cur.trans (by omega)) ((sw _ (by decide)).trans r25)
      ((sw _ (by decide)).trans r26) ((sw _ (by decide)).trans r27)
    have srcv (l : ℕ) (hl : l<K^d) : v.mem (a+l)=x/2^l%2 := by
      unfold Apart at sep
      rw [mv,mw _ (by omega),src _ hl]
    obtain ⟨p,hp,r,er,mr,sr,r2⟩ := padRead_correct P X Y (dropTape τ u) v a x i af v2 v3
      (base_keep (base_keep base sw) sv).2.2
      ((sv _ (by decide)).trans ((sw _ (by decide)).trans ra)) srcv
    have rwreg : Stable w r 19 := fun l h => (sr _ h).trans (sv _ h)
    let z := calculate P X Y (dropTape τ (u+p)) r padWrite
    have ez : Exec P X Y (dropTape τ (u+p)) (straight padWrite) r 2 z :=
      straight_exec P X Y padWrite _ _
    have sz : Stable w z 19 := by
      intro l hl
      simp only [z,padWrite,calculate,Prim.eval,Data.write,Data.store,if_false,show l≠4 by omega,
        rwreg l hl]
    have r23 := (rwreg 23 (by decide)).trans ((sw _ (by decide)).trans rb)
    have r20 : r.reg 20=j := (rwreg _ (by decide)).trans (cur.trans (zero_add _))
    have writes (l : ℕ) : z.mem l =
        if l=b+j then ((source K x i : ZMod (radix P n))).val else w.mem l := by
      simp (config := {decide := true}) only [z,padWrite,calculate,Prim.eval,Data.write,Data.store,
        Op.eval,if_true,if_false,r20,r23,r2,Nat.mod_eq_of_lt (show b+j<radix P n by omega),mr,mv]
    refine ⟨u+p+2,z,.seq (.seq ev er) ez,Nat.zero_le _,by omega,
      (sz _ (by decide)).trans cur,(sz _ (by decide)).trans stop,
      (sz _ (by decide)).trans unit,?_,?_,?_⟩
    · intro l hl
      exact (show (z.write (radix P n) 20 (0+j+1)).reg l=z.reg l from if_neg (by omega)).trans
        ((sz _ (by omega)).trans (sw _ hl))
    · intro l hl
      change z.mem l = _
      rw [writes,if_neg (by omega),mw _ hl]
    · intro k h
      change z.mem (b+address k) = _
      rw [writes]
      split
      next e => rw [addr_inj (show address i=address k by omega)]
      next e => exact atw _ (by omega)
  obtain ⟨t,z,ez,_,bound,_,_,_,sz,mz,atz⟩ := exec_range_bounds
    (base:=0) (m:=(2*K)^d) (cur:=20) (last:=21) (one:=1)
    P X Y (dropTape tape 2) y padStep I (fun _ => 0) (fun _ => 30*(d+1)+6)
    (by decide) (by decide) (by omega) (by omega) y20 y21
    ((sy _ (by decide)).trans base.2.1) start step
  refine ⟨2+t,?_,z,.seq ey ez,fun l h => sz l (by omega),mz,fun i => atz i (address_lt i)⟩
  rw [rangeCost_const] at bound
  have le := Nat.mul_le_mul_right ((2*K)^d)
    (show 30*(d+1)+6+3+4≤60*(d+1) by omega)
  rw [Nat.add_mul] at le
  omega

end XYSort.RAM.FM
end

-- Solutions.FastBuckets
section
namespace XYSort.Fast
open Finset
def bucket (K d x y i r : ℕ) :=
  ∑ j : Vec (2*K) d, if address j < i ∧ exponent K j = r then coeff K x y j else 0

theorem bucket_zero (K d x y r : ℕ) : bucket K d x y 0 r = 0 := by simp [bucket]

theorem bucket_le (K d x y i r : ℕ) : bucket K d x y i r ≤ ((2*K)^d)^3 := by
  unfold bucket
  refine (sum_le_sum (s := univ) (g := fun _ : Vec (2*K) d => ((2*K)^d)^2)
    (fun j _ => ?_)).trans ?_
  · split
    · exact coeff_bound K x y j
    · exact Nat.zero_le _
  · simp [Vec,show ∀ t : ℕ, t^3 = t*t^2 from fun t => by ring]

theorem bucket_succ {K d : ℕ} (x y r : ℕ) (j : Vec (2*K) d) :
    bucket K d x y (address j+1) r = bucket K d x y (address j) r +
      (if exponent K j = r then coeff K x y j else 0) := by
  let w (l : Vec (2*K) d) := if l = j then
      (if exponent K j = r then coeff K x y j else 0) else 0
  have hw : ∑ l, w l = (if exponent K j = r then coeff K x y j else 0) := by simp [w]
  unfold bucket
  conv_rhs => rw [← hw,← sum_add_distrib]
  apply sum_congr rfl
  intro l _
  by_cases he : l=j
  · simp [w,he]
  · have hn : address l ≠ address j := fun h => he (RAM.FM.addr_inj h)
    simp only [w,if_neg he,add_zero,show address l < address j+1 ↔ address l < address j by omega]

theorem bucket_sum {K d x y : ℕ} (hx : x < 2^(K^d)) (hy : y < 2^(K^d)) :
    ∑ r ∈ range (2*K^d), bucket K d x y ((2*K)^d) r * 2^r = x*y := by
  have hp : x*y < 2^(2*K^d) := by
    rw [two_mul,pow_add]
    exact Nat.mul_lt_mul_of_lt_of_lt hx hy
  conv_rhs => rw [← coeff_sum K d x y hx hy]
  simp only [bucket,sum_mul,address_lt,true_and,ite_mul,zero_mul]
  rw [sum_comm]
  apply sum_congr rfl
  intro j _
  simp only [sum_ite_eq,mem_range]
  split
  · rfl
  · rename_i h
    by_cases e : coeff K x y j = 0
    · rw [e,zero_mul]
    · have hb : coeff K x y j * 2^exponent K j ≤ x*y := by
        rw [← coeff_sum K d x y hx hy]
        exact single_le_sum (f := fun j : Vec (2*K) d => coeff K x y j * 2^exponent K j)
          (fun _ _ => Nat.zero_le _) (mem_univ _)
      have hm : 2^(2*K^d) ≤ 2^exponent K j :=
        Nat.pow_le_pow_right (by decide) (Nat.le_of_not_gt h)
      have hh : 2^exponent K j ≤ coeff K x y j * 2^exponent K j :=
        Nat.le_mul_of_pos_left _ (by omega)
      omega

def tailValue (f : ℕ → ℕ) (m i : ℕ) :=
  ∑ k ∈ range (m-i), f (i+k) * 2^k

theorem tailValue_succ (f : ℕ → ℕ) {m i : ℕ} (hi : i < m) :
    tailValue f m i = f i + tailValue f m (i+1) * 2 := by
  unfold tailValue
  rw [show m-i=m-(i+1)+1 by omega,sum_range_succ',add_comm,sum_mul]
  simp only [add_zero,pow_zero,mul_one,pow_succ,← mul_assoc]
  congr 1
  apply sum_congr rfl
  intro k _
  rw [show i+(k+1) = i+1+k by omega]

theorem tailValue_step {f : ℕ → ℕ} {m i c v : ℕ} (hi : i<m)
    (h : v / 2^i = c + tailValue f m i) :
    (c + f i) % 2 = v / 2^i % 2 ∧ v / 2^(i+1) = (c + f i) / 2 + tailValue f m (i+1) := by
  rw [tailValue_succ f hi,← add_assoc] at h
  rw [pow_succ,← Nat.div_div_eq_div_mul,h]
  omega

end XYSort.Fast
end

-- Solutions.FastScatter
section
namespace XYSort.RAM.FM
open XYSort.Fast MS
private theorem scatterOne_ok {n K d a b x y : ℕ} (P : Program) (X Y : Fin n → ℝ)
    (tape : ℕ → Fin (radix P n)) (s : Data) (j : Vec (2*K) d)
    (space : 4*((2*K)^d)^3+2 < radix P n)
    (re : s.reg 2 = exponent K j) (ri : s.reg 20 = address j)
    (ra : s.reg 22 = a) (rb : s.reg 23 = b)
    (r28 : s.reg 28 = scale K ^ d) (r29 : s.reg 29 = 2*K^d)
    (ha : a+(2*K)^d < radix P n) (hb : b+2*K^d < radix P n)
    (val : s.mem (a+address j) < radix P n)
    (read : s.mem (a+address j) / scale K ^ d = coeff K x y j)
    (tab : ∀ r < 2*K^d, s.mem (b+r) = Fast.bucket K d x y (address j) r) :
    ∃ u ≤ 9, ∃ z, Exec P X Y tape scatterOne s u z ∧ Stable s z 19 ∧ Frame s z b (2*K^d) ∧
      ∀ r < 2*K^d, z.mem (b+r) = Fast.bucket K d x y (address j+1) r := by
  by_cases hl : 2*K^d ≤ exponent K j
  · refine ⟨1,by decide,s,.ifTrue (by omega) .skip,fun _ _ => rfl,fun _ _ => rfl,?_⟩
    intro r hr
    rw [bucket_succ,if_neg (by omega),add_zero,tab r hr]
  · let z := calculate P X Y (dropTape tape 1) s addHere
    have fit : a+address j < radix P n := by have := address_lt j; omega
    have fit' : b+exponent K j < radix P n := by omega
    have ht := tab (exponent K j) (by omega)
    have hlim := bucket_le K d x y (address j+1) (exponent K j)
    rw [bucket_succ,if_pos rfl] at hlim
    have hprev : s.mem (b+exponent K j) < radix P n := by omega
    have hc : coeff K x y j < radix P n := by omega
    have hs : s.mem (b+exponent K j) + coeff K x y j < radix P n := by omega
    have update (i : ℕ) : z.mem i = if i=b+exponent K j then
        s.mem (b+exponent K j) + coeff K x y j else s.mem i := by
      simp (config := {decide := true}) only [z,addHere,calculate,Prim.eval,Data.store,Data.write,
        Op.eval,if_false,if_true,ra,rb,re,ri,r28,Nat.mod_eq_of_lt fit,Nat.mod_eq_of_lt val,
        read,Nat.mod_eq_of_lt hc,Nat.mod_eq_of_lt fit',Nat.mod_eq_of_lt hprev,Nat.mod_eq_of_lt hs]
    refine ⟨9,le_rfl,z,.ifFalse (by omega) (straight_exec P X Y addHere (dropTape tape 1) s),?_,?_,?_⟩
    · intro k hk
      simp only [z,addHere,calculate,Prim.eval,Data.store,Data.write,show k ≠ 3 by omega,
        show k ≠ 4 by omega,show k ≠ 5 by omega,if_false]
    · intro i hi
      rw [update,if_neg (by omega)]
    · intro r hr
      rw [update,bucket_succ]
      by_cases e : exponent K j = r
      · subst r
        rw [if_pos rfl,if_pos rfl,ht]
      · rw [if_neg e,if_neg (by omega),add_zero,tab r hr]

theorem scatter_correct {n K d a b x y : ℕ} (P : Program) (X Y : Fin n → ℝ)
    (tape : ℕ → Fin (radix P n)) (s : Data) {v : Vec (2*K) d → ZMod (radix P n)}
    (hk : 2≤K) (space : 4*((2*K)^d)^3+2<radix P n) (base : Base n s)
    (ra : s.reg 22 = a) (rb : s.reg 23 = b) (rl : s.reg 24 = (2*K)^d)
    (r25 : s.reg 25=2*K) (r26 : s.reg 26=K) (r27 : s.reg 27=d)
    (r28 : s.reg 28=scale K ^ d) (r29 : s.reg 29=2*K^d)
    (ha : a+(2*K)^d < radix P n) (hb : b+2*K^d < radix P n)
    (sep : Apart a ((2*K)^d) b (2*K^d)) (hv : At P n s a v)
    (hc : ∀ j, (v j).val / scale K ^ d = coeff K x y j)
    (empty : ∀ r < 2*K^d, s.mem (b+r) = 0) :
    ∃ t ≤ (30*(d+1)+12)*(2*K)^d + 4, ∃ z, Exec P X Y tape scatter s t z ∧
      Stable s z 21 ∧ Frame s z b (2*K^d) ∧
      ∀ r < 2*K^d, z.mem (b+r) = Fast.bucket K d x y ((2*K)^d) r := by
  let p := calculate P X Y tape s initScatter
  have first : Exec P X Y tape (straight initScatter) s 2 p := straight_exec P X Y _ _ _
  have stable : Stable s p 21 := by
    intro j hj
    simp only [p,initScatter,calculate,Prim.eval,Data.write,show j ≠ 20 by omega,
      show j ≠ 21 by omega,if_false]
  have hpos : 0 < (2*K)^d := Nat.pow_pos (by omega)
  have dec : ((2*K)^d+radix P n-1) % radix P n = (2*K)^d-1 := by
    rw [show (2*K)^d+radix P n-1 = radix P n+((2*K)^d-1) by omega,Nat.add_mod_left,
      Nat.mod_eq_of_lt (by omega)]
  have pp : p.reg 20=0 ∧ p.reg 21=(2*K)^d-1 := by
    simp (config := {decide := true}) only [p,initScatter,calculate,Prim.eval,Data.write,Op.eval,
      if_false,if_true,base.2.1,base.2.2,rl,add_zero,dec,Nat.zero_mod,and_self]
  let I (i : ℕ) (q : Data) := Stable s q 21 ∧ Frame s q b (2*K^d) ∧
    ∀ r < 2*K^d, q.mem (b+r) = Fast.bucket K d x y i r
  have init : I 0 p := by
    refine ⟨stable,fun _ _ => rfl,?_⟩
    intro r hr
    rw [bucket_zero]
    exact empty r hr
  have next (i : ℕ) (hi : i<(2*K)^d) (q : Data) (w : ℕ → Fin (radix P n))
      (q20 : q.reg 20=0+i) (q21 : q.reg 21=0+(2*K)^d-1) (q1 : q.reg 1=1) (inv : I i q) :
      ∃ t z, Exec P X Y w scatterBody q t z ∧ 0 ≤ t ∧ t ≤ 30*(d+1)+9 ∧
        z.reg 20=0+i ∧ z.reg 21=0+(2*K)^d-1 ∧ z.reg 1=1 ∧
        I (i+1) (z.write (radix P n) 20 (0+i+1)) := by
    obtain ⟨keep,frame,tab⟩ := inv
    let j : Vec (2*K) d := finFunctionFinEquiv.symm ⟨i,hi⟩
    have aj : address j=i := addr_eq hi
    obtain ⟨t,ht,w',ex,mem,km,re,_⟩ :=
      exponent_correct P X Y w q j hk space (base_keep base keep) (by omega)
        ((keep 25 (by decide)).trans r25) ((keep 26 (by decide)).trans r26)
        ((keep 27 (by decide)).trans r27)
    have ks : Stable s w' 21 := fun k h => (km k (by omega)).trans (keep k h)
    have read : w'.mem (a+address j) = (v j).val := by
      rw [mem]
      exact At.move hv frame sep j
    obtain ⟨u,hu,z,act,zk,zf,zt⟩ := scatterOne_ok P X Y (dropTape w t) w' j
      (x := x) (y := y) space re ((km 20 (by decide)).trans (by omega))
      ((ks 22 (by decide)).trans ra) ((ks 23 (by decide)).trans rb)
      ((ks 28 (by decide)).trans r28) ((ks 29 (by decide)).trans r29)
      ha hb (by rw [read]; exact ZMod.val_lt _) (by rw [read]; exact hc j)
      (by rw [mem,aj]; exact tab)
    have kq : Stable q z 19 := fun k h => (zk k h).trans (km k h)
    refine ⟨_,z,.seq ex act,Nat.zero_le _,by omega,(kq 20 (by decide)).trans q20,
      (kq 21 (by decide)).trans q21,(kq 1 (by decide)).trans q1,?_,?_,?_⟩
    · intro k h
      simp only [Data.write,if_neg (show k ≠ 20 by omega)]
      exact (kq k (by omega)).trans (keep k h)
    · intro k h
      change z.mem k = s.mem k
      rw [zf k h,mem,frame k h]
    · rw [aj] at zt
      exact zt
  obtain ⟨t,z,run,_,bound,_,_,_,keep,frame,arr⟩ :=
    exec_range_bounds P X Y (dropTape tape 2) p scatterBody I (fun _ => 0) (fun _ => 30*(d+1)+9)
      (cur := 20) (last := 21) (one := 1) (base := 0) (m := (2*K)^d)
      (by decide) (by decide) (by omega) (by omega) pp.1 (by rw [zero_add]; exact pp.2)
      ((stable 1 (by decide)).trans base.2.1) init next
  rw [rangeCost_const,Nat.add_assoc (30*(d+1)) 9 3] at bound
  change t ≤ (30*(d+1)+12)*(2*K)^d + 2 at bound
  exact ⟨2+t,by omega,z,.seq first run,keep,frame,arr⟩

end XYSort.RAM.FM
end

-- Solutions.FastCarry
section
namespace XYSort.RAM.FM
open XYSort.Fast MS Count Finset
theorem empty_correct {n b m : ℕ} (P : Program) (X Y : Fin n → ℝ)
    (tape : ℕ → Fin (radix P n)) (s : Data) (base : Base n s)
    (rb : s.reg 23 = b) (rm : s.reg 29 = m) (fit : b+m < radix P n) :
    ∃ z, Exec P X Y tape emptyOut s (5*m+3) z ∧ Stable s z 21 ∧
      Frame s z b m ∧ ∀ i < m, z.mem (b+i) = 0 := by
  let I (i : ℕ) (mem : ℕ → ℕ) :=
    (∀ j, j < b ∨ b+m ≤ j → mem j = s.mem j) ∧
    (∀ j, i ≤ j → j < m → mem (b+j) = 0)
  have init : I m s.mem := ⟨fun _ _ => rfl,fun _ _ _ => by omega⟩
  let ps : List Prim := [.bin 3 .add 23 2,.store 3 9]
  have step (i : ℕ) (hi : i < m) (v : Data) (u : ℕ → Fin (radix P n))
      (vi : v.reg 2 = i) (keep : Stable s v 21) (inv : I (i+1) v.mem) :
      ∃ z, Exec P X Y u (straight ps) v 2 z ∧ z.reg 2 = i ∧
        Stable v z 21 ∧ I i z.mem := by
    let z := calculate P X Y u v ps
    have write (j : ℕ) : z.mem j = if j = b+i then 0 else v.mem j := by
      simp (config := {decide := true}) only [z,ps,calculate,Prim.eval,Data.store,Data.write,
        Op.eval,if_false,if_true,(keep 23 (by decide)).trans rb,(keep 9 (by decide)).trans base.2.2,
        vi,Nat.mod_eq_of_lt (show b+i < radix P n by omega)]
    refine ⟨z,straight_exec P X Y ps u v,vi,?_,?_,?_⟩
    · intro j hj
      exact if_neg (by omega)
    · intro j hj
      rw [write,if_neg (by omega),inv.1 _ hj]
    · intro j hj h
      rw [write]
      split
      · rfl
      · exact inv.2 j (by omega) h
  obtain ⟨z,run,keep,frame,arr⟩ := exec_descend P X Y tape s 29 m
    (straight ps) 2 I base.2.1 base.2.2 rm (by omega) init step
  exact ⟨z,run,keep,frame,fun i hi => arr i (Nat.zero_le _) hi⟩

theorem carry_correct {n b m v L : ℕ} (P : Program) (X Y : Fin n → ℝ)
    (tape : ℕ → Fin (radix P n)) (s : Data) (f : ℕ → ℕ) (base : Base n s)
    (rb : s.reg 23 = b) (rm : s.reg 29 = m) (pos : 0 < m) (fit : b+m < radix P n)
    (space : 2*L+2 < radix P n) (bound : ∀ i, f i ≤ L)
    (total : ∑ i ∈ range m, f i * 2^i = v) (tab : ∀ i < m, s.mem (b+i) = f i) :
    ∃ z, Exec P X Y tape carry s (5+(8*m+2)) z ∧ Stable s z 21 ∧
      Frame s z b m ∧ ∀ i < m, z.mem (b+i) = v/2^i%2 := by
  let a := calculate P X Y tape s startCarry
  have first : Exec P X Y tape (straight startCarry) s 5 a := straight_exec P X Y _ _ _
  have stable : Stable s a 21 := by
    intro j hj
    simp only [a,startCarry,calculate,Prim.eval,Data.write,show j ≠ 2 by omega,show j ≠ 3 by omega,
      show j ≠ 4 by omega,show j ≠ 7 by omega,if_false]
  have dec : (b+m+radix P n-1) % radix P n = b+m-1 := by
    rw [show b+m+radix P n-1 = radix P n+(b+m-1) by omega,Nat.add_mod_left,
      Nat.mod_eq_of_lt (by omega)]
  have h2 : 2 < radix P n := by omega
  have aa : a.reg 2=b ∧ a.reg 3=b+m-1 ∧ a.reg 4=0 ∧ a.reg 7=2 := by
    simp (config := {decide := true}) only [a,startCarry,calculate,Prim.eval,Data.write,Op.eval,
      if_false,if_true,base.2.1,base.2.2,rb,rm,add_zero,Nat.mod_eq_of_lt (show b<radix P n by omega),
      Nat.mod_eq_of_lt fit,dec,show 1+1=2 by rfl,Nat.mod_eq_of_lt h2,Nat.zero_mod,and_self]
  let I (i : ℕ) (p : Data) := Stable s p 21 ∧ Frame s p b i ∧ p.reg 7=2 ∧
    p.reg 4 ≤ L ∧ v/2^i=p.reg 4 + tailValue f m i ∧
    ∀ j < i, p.mem (b+j) = v/2^j%2
  have init : I 0 a := by
    refine ⟨stable,fun _ _ => rfl,aa.2.2.2,by rw [aa.2.2.1]; omega,?_,fun _ h => by omega⟩
    simp [tailValue,aa.2.2.1,total]
  have next (i : ℕ) (hi : i<m) (p : Data) (w : ℕ → Fin (radix P n))
      (p2 : p.reg 2=b+i) (p3 : p.reg 3=b+m-1) (p1 : p.reg 1=1) (inv : I i p) :
      ∃ z, Exec P X Y w (straight carryOne) p 5 z ∧ z.reg 2=b+i ∧ z.reg 3=b+m-1 ∧
        z.reg 1=1 ∧ I (i+1) (z.write (radix P n) 2 (b+i+1)) := by
    obtain ⟨keep,frame,p7,p4,eq,bits⟩ := inv
    have read : p.mem (b+i) = f i := (frame _ (Or.inr le_rfl)).trans (tab i hi)
    have fi := bound i
    have hval : f i < radix P n := by omega
    have hsum : p.reg 4 + f i < radix P n := by omega
    have hdiv : (p.reg 4 + f i) / 2 < radix P n := by omega
    have hmod : v/2^i % 2 < radix P n := by omega
    obtain ⟨bit,cont⟩ := tailValue_step hi eq
    let z := calculate P X Y w p carryOne
    have update : z.reg 4 = (p.reg 4 + f i)/2 ∧
        ∀ j, z.mem j = if j = b+i then v/2^i%2 else p.mem j := by
      simp (config := {decide := true}) only [z,carryOne,calculate,Prim.eval,Data.write,Op.eval,
        Data.store,if_false,if_true,p2,p7,read,Nat.mod_eq_of_lt hval,Nat.mod_eq_of_lt hsum,
        Nat.mod_eq_of_lt hdiv,Nat.mod_eq_of_lt hmod,bit,forall_const, and_self]
    refine ⟨z,straight_exec P X Y carryOne w p,p2,p3,p1,?_,?_,p7,?_,?_,?_⟩
    · intro j hj
      simp only [z,carryOne,calculate,Prim.eval,Data.write,Data.store,show j ≠ 2 by omega,
        show j ≠ 4 by omega,show j ≠ 5 by omega,show j ≠ 6 by omega,if_false,keep j hj]
    · intro j hj
      change z.mem j = s.mem j
      rw [update.2,if_neg (by omega),frame _ (by omega)]
    · change z.reg 4 ≤ L
      rw [update.1]; omega
    · change _ = z.reg 4 + _
      rw [update.1,cont]
    · intro j hj
      change z.mem (b+j) = _
      rw [update.2]
      split
      · rw [show j=i by omega]
      · exact bits j (by omega)
  obtain ⟨z,run,_,_,_,keep,frame,_,_,_,arr⟩ :=
    exec_range P X Y (dropTape tape 5) a (straight carryOne) I 5 (cur := 2) (last := 3)
      (one := 1) (base := b) (m := m) (by decide) (by decide) (by omega) fit
      aa.1 aa.2.1 ((stable 1 (by decide)).trans base.2.1) init next
  exact ⟨z,.seq first run,keep,frame,arr⟩

end XYSort.RAM.FM
end

-- Solutions.FastRepack
section
namespace XYSort.RAM.FM
open XYSort.Fast MS
theorem repack_correct {n K d a b x y : ℕ} (P : Program) (X Y : Fin n → ℝ)
    (tape : ℕ → Fin (radix P n)) (s : Data) {v : Vec (2*K) d → ZMod (radix P n)}
    (hk : 2≤K) (space : 4*((2*K)^d)^3+2<radix P n) (base : Base n s)
    (ra : s.reg 22 = a) (rb : s.reg 23 = b) (rl : s.reg 24 = (2*K)^d)
    (r25 : s.reg 25=2*K) (r26 : s.reg 26=K) (r27 : s.reg 27=d)
    (r28 : s.reg 28=scale K ^ d) (r29 : s.reg 29=2*K^d)
    (ha : a+(2*K)^d < radix P n) (hb : b+2*K^d < radix P n)
    (sep : Apart a ((2*K)^d) b (2*K^d))
    (hx : x < 2^(K^d)) (hy : y < 2^(K^d)) (hv : At P n s a v)
    (hc : ∀ j, (v j).val / scale K ^ d = coeff K x y j) :
    ∃ t ≤ 100*(d+1)*(2*K)^d, ∃ z, Exec P X Y tape repack s t z ∧ Stable s z 21 ∧
      Frame s z b (2*K^d) ∧ ∀ i < 2*K^d, z.mem (b+i) = x*y/2^i%2 := by
  have hp : 0 < K^d := Nat.pow_pos (by omega)
  obtain ⟨p,first,pk,pf,zeros⟩ := empty_correct P X Y tape s base rb r29 hb
  let w := dropTape tape (5*(2*K^d)+3)
  obtain ⟨u,hu,q,second,qk,qf,buckets⟩ :=
    scatter_correct P X Y w p hk space (base_keep base pk)
      ((pk 22 (by decide)).trans ra) ((pk 23 (by decide)).trans rb)
      ((pk 24 (by decide)).trans rl) ((pk 25 (by decide)).trans r25)
      ((pk 26 (by decide)).trans r26) ((pk 27 (by decide)).trans r27)
      ((pk 28 (by decide)).trans r28) ((pk 29 (by decide)).trans r29)
      ha hb sep (hv.move pf sep) hc zeros
  have ks : Stable s q 21 := fun i h => (qk i h).trans (pk i h)
  obtain ⟨z,last,zk,zf,bits⟩ :=
    carry_correct P X Y (dropTape w u) q (Fast.bucket K d x y ((2*K)^d)) (base_keep base ks)
      ((ks 23 (by decide)).trans rb) ((ks 29 (by decide)).trans r29) (by omega) hb
      (L := ((2*K)^d)^3) (by omega) (bucket_le _ _ _ _ _) (bucket_sum hx hy) buckets
  refine ⟨_,?_,z,.seq first (.seq second last),fun i h => (zk i h).trans (ks i h),
    fun i h => (zf i h).trans ((qf i h).trans (pf i h)),bits⟩
  have h1 := Nat.pow_le_pow_left (show K≤2*K by omega) d
  have h2 : (2*K)^d ≤ (d+1)*(2*K)^d := Nat.le_mul_of_pos_left _ (by omega)
  rw [Nat.add_mul, Nat.mul_assoc 30] at hu
  rw [Nat.mul_assoc 100]
  omega

end XYSort.RAM.FM
end

-- Solutions.FastPrepare
section
namespace XYSort.RAM.FM
open XYSort.Fast MS
variable {n K d a b x y : ℕ} (P : Program) (X Y : Fin n → ℝ)
  (tape : ℕ → Fin (radix P n)) (s : Data)
theorem runPad_correct {src dst : ℕ} (hs : 38<src) (hd : 29<dst)
    (base : Base n s) (ra : s.reg src=a) (rb : s.reg dst=b)
    (rl : s.reg 33=(2*K)^d) (rr : s.reg 34=2*K) (rd : s.reg 35=d) (rk : s.reg 47=K)
    (hk : 2≤K) (dd : 0<d) (space : 4*((2*K)^d)^3+2<radix P n)
    (af : a+K^d<radix P n) (bf : b+(2*K)^d<radix P n)
    (sep : Apart a (K^d) b ((2*K)^d)) (bits : ∀ j<K^d, s.mem (a+j)=x/2^j%2) :
    ∃ u ≤ 70*(d+1)*((2*K)^d), ∃ z, Exec P X Y tape (runPad src dst) s u z ∧
      Stable s z 29 ∧ Frame s z b ((2*K)^d) ∧
      At P n z b (fun i : Vec (2*K) d => (source K x i : ZMod (radix P n))) := by
  let p := calculate P X Y tape s (padArgs src dst)
  have keep : Stable s p 29 := by
    intro i hi
    simp only [p,calculate,padArgs,Prim.eval,Data.write,show i ≠ 22 by omega,
      show i ≠ 23 by omega,show i ≠ 24 by omega,show i ≠ 25 by omega,show i ≠ 26 by omega,
      show i ≠ 27 by omega,if_false]
  obtain ⟨size,df,_⟩ := axis_room hk space
  have le := Nat.le_self_pow (show d≠0 by omega) (2*K)
  have regs : p.reg 22=a ∧ p.reg 23=b ∧ p.reg 24=(2*K)^d ∧ p.reg 25=2*K ∧
      p.reg 26=K ∧ p.reg 27=d := by
    simp (config := {decide := true}) only [p,calculate,padArgs,Prim.eval,Data.write,Op.eval,
      if_false,if_true,ra,rb,rl,rr,rd,rk,base.2.2,Nat.add_zero,show dst≠22 by omega,
      Nat.mod_eq_of_lt (show a<radix P n by omega),Nat.mod_eq_of_lt (show b<radix P n by omega),
      Nat.mod_eq_of_lt (show (2*K)^d<radix P n by omega),Nat.mod_eq_of_lt (show 2*K<radix P n by omega),
      Nat.mod_eq_of_lt (show K<radix P n by omega),Nat.mod_eq_of_lt (show d<radix P n by omega),and_self]
  obtain ⟨pa,pb,pl,pr,pk,pd⟩ := regs
  obtain ⟨u,hu,z,run,stay,frame,out⟩ := pad_correct P X Y (dropTape tape 6) p a b x
    hk space af bf sep (base_keep base keep) pa pb pl pr pk pd bits
  refine ⟨6+u,?_,z,.seq (straight_exec P X Y (padArgs src dst) tape s) run,
    fun i hi => (stay i hi).trans (keep i hi),frame,out⟩
  have h : 0 < (d+1)*(2*K)^d := Nat.mul_pos (by omega) (by omega)
  rw [Nat.mul_assoc 60] at hu
  rw [Nat.mul_assoc 70]; omega

theorem runRepack_correct {v : Vec (2*K) d → ZMod (radix P n)}
    (hk : 2≤K) (dd : 0<d) (space : 4*((2*K)^d)^3+2<radix P n)
    (scale_fit : scale K^d < radix P n) (base : Base n s)
    (ra : s.reg 30 = a) (rb : s.reg 46 = b) (rl : s.reg 33 = (2*K)^d)
    (r25 : s.reg 34=2*K) (r26 : s.reg 47=K) (r27 : s.reg 35=d)
    (r28 : s.reg 43=scale K ^ d) (r29 : s.reg 44=2*K^d)
    (ha : a+(2*K)^d < radix P n) (hb : b+2*K^d < radix P n)
    (sep : Apart a ((2*K)^d) b (2*K^d))
    (hx : x < 2^(K^d)) (hy : y < 2^(K^d)) (hv : At P n s a v)
    (hc : ∀ j, (v j).val / scale K ^ d = coeff K x y j) :
    ∃ t ≤ 110*(d+1)*(2*K)^d, ∃ z, Exec P X Y tape runRepack s t z ∧ Stable s z 29 ∧
      Frame s z b (2*K^d) ∧ ∀ i < 2*K^d, z.mem (b+i) = x*y/2^i%2 := by
  let p := calculate P X Y tape s repackArgs
  have keep : Stable s p 29 := by
    intro i hi
    simp only [p,calculate,repackArgs,Prim.eval,Data.write,show i ≠ 22 by omega,
      show i ≠ 23 by omega,show i ≠ 24 by omega,show i ≠ 25 by omega,show i ≠ 26 by omega,
      show i ≠ 27 by omega,show i ≠ 28 by omega,show i ≠ 29 by omega,if_false]
  obtain ⟨size,df,_⟩ := axis_room hk space
  have le := Nat.le_self_pow (show d≠0 by omega) (2*K)
  have regs : p.reg 22=a ∧ p.reg 23=b ∧ p.reg 24=(2*K)^d ∧ p.reg 25=2*K ∧
      p.reg 26=K ∧ p.reg 27=d ∧ p.reg 28=scale K^d ∧ p.reg 29=2*K^d := by
    simp (config := {decide := true}) only [p,calculate,repackArgs,Prim.eval,Data.write,Op.eval,
      if_false,if_true,ra,rb,rl,r25,r26,r27,r28,r29,base.2.2,Nat.add_zero,
      Nat.mod_eq_of_lt (show a<radix P n by omega),Nat.mod_eq_of_lt (show b<radix P n by omega),
      Nat.mod_eq_of_lt (show (2*K)^d<radix P n by omega),Nat.mod_eq_of_lt (show 2*K<radix P n by omega),
      Nat.mod_eq_of_lt (show K<radix P n by omega),Nat.mod_eq_of_lt (show d<radix P n by omega),
      Nat.mod_eq_of_lt scale_fit,Nat.mod_eq_of_lt (show 2*K^d<radix P n by omega),and_self]
  obtain ⟨pa,pb,pl,pr,pk,pd,ps,pm⟩ := regs
  obtain ⟨u,hu,z,run,stay,frame,out⟩ := repack_correct P X Y (dropTape tape 8) p
    hk space (base_keep base keep) pa pb pl pr pk pd ps pm ha hb sep hx hy hv hc
  refine ⟨8+u,?_,z,.seq (straight_exec P X Y repackArgs tape s) run,
    fun i hi => (stay i (by omega)).trans (keep i hi),frame,out⟩
  have h : 0 < (d+1)*(2*K)^d := Nat.mul_pos (by omega) (by omega)
  rw [Nat.mul_assoc 100] at hu
  rw [Nat.mul_assoc 110]; omega

end XYSort.RAM.FM
end

-- Solutions.FastSpec
section
namespace XYSort.RAM.FM
open XYSort.Fast MS
def DisjointMul (K d a u b c e : ℕ) : Prop :=
  Apart a (3*(2*K)^d) u (2*((2*K)*(2*K))) ∧
  Apart a (3*(2*K)^d) b (K^d) ∧ Apart a (3*(2*K)^d) c (K^d) ∧
  Apart a (3*(2*K)^d) e (2*K^d) ∧
  Apart u (2*((2*K)*(2*K))) b (K^d) ∧ Apart u (2*((2*K)*(2*K))) c (K^d)

def MulSpec (K : ℕ) (cmd : Cmd) : Prop :=
  ∀ {n d a u x y b c e : ℕ} (P : Program) (X Y : Fin n → ℝ)
    (tape : ℕ → Fin (radix P n)) (s : Data),
    2≤K → 0<d → 4*((2*K)^d)^3+2<radix P n →
    scale K ^ d * ((2*K)^d)^2 < radix P n →
    a+3*(2*K)^d < radix P n → u+2*((2*K)*(2*K)) < radix P n →
    b+K^d < radix P n → c+K^d < radix P n → e+2*K^d < radix P n →
    Base n s → s.reg 30=a → s.reg 35=d → s.reg 36=u →
    s.reg 39=b → s.reg 45=c → s.reg 46=e →
    DisjointMul K d a u b c e → x < 2^(K^d) → y < 2^(K^d) →
    (∀ j<K^d, s.mem (b+j)=x/2^j%2) → (∀ j<K^d, s.mem (c+j)=y/2^j%2) →
    ∃ t ≤ (100*K*K+1000)*(d+1)*(2*K)^d, ∃ z,
      Exec P X Y tape cmd s t z ∧ Stable s z 47 ∧
      (∀ k, (k<a ∨ a+3*(2*K)^d≤k) → (k<u ∨ u+2*((2*K)*(2*K))≤k) →
        (k<e ∨ e+2*K^d≤k) → z.mem k=s.mem k) ∧
      ∀ i < 2*K^d, z.mem (e+i) = x*y/2^i%2

end XYSort.RAM.FM
end

-- Solutions.FastPair
section
namespace XYSort.RAM.FM
open XYSort.Fast MS
variable {n R K d a u x y b c : ℕ} (P : Program) (X Y : Fin n → ℝ)
  (tape : ℕ → Fin (radix P n)) (s : Data)
theorem tables_det (K : ℕ) : ClockDeterministic (tables K) := by
  unfold ClockDeterministic tables put
  simp only [Cmd.clockDeterministic,show (install (forward K)).clockDeterministic=true
    from install_det _,show (install (back K)).clockDeterministic=true from install_det _]
  rfl

theorem put_correct {src : ℕ} (M : Mat R ℤ)
    (base : Base n s) (ra : s.reg src=a) (ha : a+R*R < radix P n) :
    ∃ t ≤ 10*R*R+2, ∃ z, Exec P X Y tape (put src M) s t z ∧ Stable s z 29 ∧
      Frame s z a (R*R) ∧ Table P n z a (fun i j => (M i j : ZMod (radix P n))) := by
  let p := s.write (radix P n) 22 (s.reg src+s.reg 9)
  have ex : Exec P X Y tape (.bin 22 .add src 9) s 1 p := .prim _
  have k : Stable s p 29 := fun i hi => if_neg (by omega)
  have reg : p.reg 22=a := by
    change (s.reg src+s.reg 9)%radix P n=_
    rw [ra,base.2.2,Nat.add_zero,Nat.mod_eq_of_lt (by omega)]
  obtain ⟨t,ht,z,run,keep,fr,out⟩ := install_correct P X Y (dropTape tape 1) p M
    (base_keep base k) reg ha
  exact ⟨1+t,by omega,z,.seq ex run,fun i hi => (keep i (by omega)).trans (k i hi),fr,out⟩

theorem tables_correct {K : ℕ}
    (base : Base n s) (ru : s.reg 36=u) (rw : s.reg 38=u+(2*K)*(2*K))
    (hu : u+2*((2*K)*(2*K)) < radix P n) :
    ∃ t ≤ 80*K*K+4, ∃ z, Exec P X Y tape (tables K) s t z ∧ Stable s z 29 ∧
      Frame s z u (2*((2*K)*(2*K))) ∧
      Table P n z u (fun i j => (forward K i j : ZMod (radix P n))) ∧
      Table P n z (u+(2*K)*(2*K)) (fun i j => (back K i j : ZMod (radix P n))) := by
  obtain ⟨t,ht,p,r₁,k₁,f₁,o₁⟩ := put_correct P X Y tape s (forward K) base ru (by omega)
  obtain ⟨l,hl,z,r₂,k₂,f₂,o₂⟩ := put_correct P X Y (dropTape tape t) p (back K)
    (base_keep base k₁) ((k₁ 38 (by decide)).trans rw) (by omega)
  refine ⟨t+l,?_,z,.seq r₁ r₂,fun i hi => (k₂ i hi).trans (k₁ i hi),
    fun i hi => (f₂ i (by omega)).trans (f₁ i (by omega)),o₁.move f₂ (.inl le_rfl),o₂⟩
  rw [show 80*K*K+4=(10*(2*K)*(2*K)+2)+(10*(2*K)*(2*K)+2) by ring]
  exact Nat.add_le_add ht hl

theorem pads_correct
    (hk : 2≤K) (dd : 0<d) (space : 4*((2*K)^d)^3+2<radix P n)
    (ha : a+3*(2*K)^d < radix P n) (hb : b+K^d < radix P n) (hc : c+K^d < radix P n)
    (base : Base n s) (ra : s.reg 30=a) (ra' : s.reg 31=a+(2*K)^d)
    (rl : s.reg 33=(2*K)^d) (rr : s.reg 34=2*K) (rd : s.reg 35=d)
    (rb : s.reg 39=b) (rc : s.reg 45=c) (rk : s.reg 47=K)
    (ab : Apart a (3*(2*K)^d) b (K^d)) (ac : Apart a (3*(2*K)^d) c (K^d))
    (vx : ∀ j<K^d, s.mem (b+j)=x/2^j%2) (vy : ∀ j<K^d, s.mem (c+j)=y/2^j%2) :
    ∃ t ≤ 140*(d+1)*(2*K)^d, ∃ z, Exec P X Y tape pads s t z ∧ Stable s z 29 ∧
      Frame s z a (3*(2*K)^d) ∧
      At P n z a (fun i : Vec (2*K) d => (source K x i : ZMod (radix P n))) ∧
      At P n z (a+(2*K)^d) (fun i : Vec (2*K) d => (source K y i : ZMod (radix P n))) := by
  unfold Apart at ab ac
  obtain ⟨t,ht,p,r₁,k₁,f₁,o₁⟩ := runPad_correct P X Y tape s (src:=39) (dst:=30)
    (by decide) (by decide) base rb ra rl rr rd rk hk dd space hb (by omega)
    (by unfold Apart; omega) vx
  obtain ⟨l,hl,z,r₂,k₂,f₂,o₂⟩ := runPad_correct P X Y (dropTape tape t) p (src:=45) (dst:=31)
    (by decide) (by decide) (base_keep base k₁) ((k₁ 45 (by decide)).trans rc)
    ((k₁ 31 (by decide)).trans ra') ((k₁ 33 (by decide)).trans rl)
    ((k₁ 34 (by decide)).trans rr) ((k₁ 35 (by decide)).trans rd)
    ((k₁ 47 (by decide)).trans rk) hk dd space hc (by omega) (by unfold Apart; omega)
    (x:=y) (fun j hj => (f₁ (c+j) (by omega)).trans (vy j hj))
  refine ⟨t+l,?_,z,.seq r₁ r₂,fun i hi => (k₂ i hi).trans (k₁ i hi),
    fun i hi => (f₂ i (by omega)).trans (f₁ i (by omega)),o₁.move f₂ (.inl le_rfl),o₂⟩
  rw [show 140*(d+1)*(2*K)^d=70*(d+1)*(2*K)^d+70*(d+1)*(2*K)^d by ring]
  exact Nat.add_le_add ht hl

end XYSort.RAM.FM
end

-- Solutions.FastBody
section
namespace XYSort.RAM.FM
open XYSort.Fast MS
theorem body_det : ClockDeterministic body := rfl

theorem body_correct {n K d a u x y b c e : ℕ} (P : Program) (X Y : Fin n → ℝ)
    (tape : ℕ → Fin (radix P n)) (s : Data)
    (hk : 2≤K) (dd : 0<d) (space : 4*((2*K)^d)^3+2<radix P n)
    (room : scale K ^ d * ((2*K)^d)^2 < radix P n)
    (ha : a+3*(2*K)^d < radix P n) (hu : u+2*((2*K)*(2*K)) < radix P n)
    (hb : b+K^d < radix P n) (hc : c+K^d < radix P n) (he : e+2*K^d < radix P n)
    (base : Base n s) (ra : s.reg 30=a) (rd : s.reg 35=d) (ru : s.reg 36=u)
    (rb : s.reg 39=b) (rc : s.reg 45=c) (re : s.reg 46=e)
    (r31 : s.reg 31=a+(2*K)^d) (r32 : s.reg 32=a+2*(2*K)^d)
    (r33 : s.reg 33=(2*K)^d) (r34 : s.reg 34=2*K)
    (r37 : s.reg 37=u) (r38 : s.reg 38=u+(2*K)*(2*K))
    (r43 : s.reg 43=scale K^d) (r44 : s.reg 44=2*K^d) (r47 : s.reg 47=K)
    (tU : Table P n s u (fun i j => (forward K i j : ZMod (radix P n))))
    (tW : Table P n s (u+(2*K)*(2*K)) (fun i j => (back K i j : ZMod (radix P n))))
    (sep : DisjointMul K d a u b c e)
    (hx : x < 2^(K^d)) (hy : y < 2^(K^d))
    (vx : ∀ j<K^d, s.mem (b+j)=x/2^j%2) (vy : ∀ j<K^d, s.mem (c+j)=y/2^j%2) :
    ∃ t ≤ (60*K+450)*(d+1)*(2*K)^d, ∃ z,
      Exec P X Y tape body s t z ∧ Stable s z 29 ∧
      (∀ k, (k<a ∨ a+3*(2*K)^d≤k) → (k<e ∨ e+2*K^d≤k) → z.mem k=s.mem k) ∧
      ∀ i < 2*K^d, z.mem (e+i) = x*y/2^i%2 := by
  obtain ⟨au,ab,ac,ae,_⟩ := sep
  obtain ⟨t,ht,p,r₁,k₁,f₁,v₁,v₂⟩ := pads_correct P X Y tape s hk dd space ha hb hc
    base ra r31 r33 r34 rd rb rc r47 ab ac vx vy
  have U : Apart u ((2*K)*(2*K)) a (3*(2*K)^d) := by unfold Apart at *; omega
  have W : Apart (u+(2*K)*(2*K)) ((2*K)*(2*K)) a (3*(2*K)^d) := by unfold Apart at *; omega
  have af : u+(2*K)*(2*K) < radix P n := by omega
  have fit : d < radix P n := Nat.lt_of_succ_lt (axis_room hk space).2.1
  obtain ⟨l,hl,q,r₂,k₂,f₂,arr⟩ := kernel_correct P X Y (dropTape tape t) p
    (base_keep base k₁) ((k₁ 30 (by decide)).trans ra) ((k₁ 31 (by decide)).trans r31)
    ((k₁ 32 (by decide)).trans r32) ((k₁ 33 (by decide)).trans r33)
    ((k₁ 34 (by decide)).trans r34) ((k₁ 35 (by decide)).trans rd)
    ((k₁ 36 (by decide)).trans ru) ((k₁ 37 (by decide)).trans r37) ((k₁ 38 (by decide)).trans r38)
    (by omega) dd fit ha af af (by omega) U U W v₁ v₂ (tU.move f₁ U) (tU.move f₁ U) (tW.move f₁ W)
  have g : Stable s q 29 := fun i hi => (k₂ i hi).trans (k₁ i hi)
  have sf : scale K ^ d < radix P n := (Nat.le_mul_of_pos_right _ (by positivity)).trans_lt room
  obtain ⟨m,hm,z,r₃,k₃,f₃,out⟩ := runRepack_correct P X Y (dropTape (dropTape tape t) l) q
    hk dd space sf (base_keep base g) ((g 30 (by decide)).trans ra) ((g 46 (by decide)).trans re)
    ((g 33 (by decide)).trans r33) ((g 34 (by decide)).trans r34) ((g 47 (by decide)).trans r47)
    ((g 35 (by decide)).trans rd) ((g 43 (by decide)).trans r43) ((g 44 (by decide)).trans r44)
    (by omega) he (by unfold Apart at *; omega) hx hy arr (fun j => restore K x y j room)
  refine ⟨t+(l+m),?_,z,.seq r₁ (.seq r₂ r₃),fun i hi => (k₃ i hi).trans (g i hi),
    fun i ai ei => (f₃ i ei).trans ((f₂ i ai).trans (f₁ i ai)),out⟩
  exact (Nat.add_le_add ht (Nat.add_le_add hl hm)).trans_eq (by ring)

end XYSort.RAM.FM
end

-- Solutions.FastInitialize
section
namespace XYSort.RAM.FM
open XYSort.Fast MS
theorem initialize_det (K : ℕ) : ClockDeterministic (initParams K) := by rfl

private def Fixed (i : ℕ) : Prop :=
  i<2 ∨ 4 < i ∧ i≠33 ∧ i≠34 ∧ i≠43 ∧ i≠47

set_option maxHeartbeats 1200000 in
theorem initialize_correct {n K d a u : ℕ} (P : Program) (X Y : Fin n → ℝ)
    (tape : ℕ → Fin (radix P n)) (s : Data)
    (hk : 2≤K) (dd : 0<d) (space : 4*((2*K)^d)^3+2<radix P n)
    (room : scale K ^ d * ((2*K)^d)^2 < radix P n)
    (ha : a+3*(2*K)^d < radix P n) (hu : u+2*((2*K)*(2*K)) < radix P n)
    (base : Base n s) (ra : s.reg 30=a) (rd : s.reg 35=d) (ru : s.reg 36=u) :
    ∃ t ≤ 100*(d+1), ∃ z, Exec P X Y tape (initParams K) s t z ∧ Stable s z 47 ∧
      (∀ i, 30 ≤ i → i≠31 → i≠32 → i≠33 → i≠34 → i≠37 → i≠38 → i≠43 → i≠44 → i≠47 →
        z.reg i=s.reg i) ∧ z.mem=s.mem ∧
      z.reg 31=a+(2*K)^d ∧ z.reg 32=a+2*(2*K)^d ∧ z.reg 33=(2*K)^d ∧ z.reg 34=2*K ∧
      z.reg 37=u ∧ z.reg 38=u+(2*K)*(2*K) ∧ z.reg 43=scale K^d ∧ z.reg 44=2*K^d ∧
      z.reg 47=K := by
  obtain ⟨size,hd,one⟩ := axis_room hk space
  have sfit : scale K ^ d < radix P n := (Nat.le_mul_of_pos_right _ (by positivity)).trans_lt room
  have rfit : 2*K < radix P n := (Nat.le_self_pow dd.ne' _).trans_lt (show (2*K)^d < _ by omega)
  have kfit : K < radix P n := by omega
  have scfit : scale K < radix P n := (Nat.le_self_pow dd.ne' _).trans_lt sfit
  let I := fun (j : ℕ) (w : Data) => w.mem=s.mem ∧ (∀ i, Fixed i → w.reg i=s.reg i) ∧
    w.reg 3=scale K ∧ w.reg 4=K^j ∧ w.reg 33=(2*K)^j ∧ w.reg 34=2*K ∧
    w.reg 43=scale K^j ∧ w.reg 47=K
  let y := calculate P X Y tape s (initPowers K)
  have ey : Exec P X Y tape (straight (initPowers K)) s 7 y := straight_exec P X Y _ _ _
  have sy (i : ℕ) (h : Fixed i) : y.reg i=s.reg i := by
    unfold Fixed at h
    simp only [y,initPowers,calculate,Prim.eval,Data.write,if_false,
      show i≠2 by omega,show i≠3 by omega,show i≠4 by omega,show i≠33 by omega,
      show i≠34 by omega,show i≠43 by omega,show i≠47 by omega]
  have start : I 0 y := by
    refine ⟨rfl,sy,?_⟩
    simp (config := {decide := true}) only [y,initPowers,calculate,Prim.eval,Data.write,
      if_false,if_true,pow_zero,Nat.mod_eq_of_lt one,Nat.mod_eq_of_lt rfit,
      Nat.mod_eq_of_lt kfit,Nat.mod_eq_of_lt scfit,and_self]
  have step (j : ℕ) (hj : j<d) (w : Data) (τ : ℕ → Fin (radix P n))
      (cur : w.reg 2=1+j) (stop : w.reg 35=1+d-1) (unit : w.reg 1=1) (inv : I j w) :
      ∃ v, Exec P X Y τ (straight powerStep) w 3 v ∧ v.reg 2=1+j ∧ v.reg 35=1+d-1 ∧
        v.reg 1=1 ∧ I (j+1) (v.write (radix P n) 2 (1+j+1)) := by
    obtain ⟨mw,sw,w3,w4,w33,w34,w43,w47⟩ := inv
    let v := calculate P X Y τ w powerStep
    have ev : Exec P X Y τ (straight powerStep) w 3 v := straight_exec P X Y powerStep τ w
    have sv (i : ℕ) (h : Fixed i) : v.reg i=w.reg i := by
      unfold Fixed at h
      simp only [v,powerStep,calculate,Prim.eval,Data.write,if_false,show i≠4 by omega,
        show i≠33 by omega,show i≠43 by omega]
    have bp : (2*K)^(j+1)<radix P n :=
      (Nat.pow_le_pow_right (by omega) hj).trans_lt (by omega)
    have kp : K^(j+1)<radix P n :=
      (Nat.pow_le_pow_left (show K≤2*K by omega) _).trans_lt bp
    have sp : scale K^(j+1)<radix P n :=
      (Nat.pow_le_pow_right (scale_pos K) hj).trans_lt sfit
    rw [pow_succ] at bp kp sp
    refine ⟨v,ev,cur,stop,unit,mw,?_,?_⟩
    · intro i hi
      exact (show (v.write (radix P n) 2 (1+j+1)).reg i=v.reg i from
        if_neg (by unfold Fixed at hi; omega)).trans ((sv _ hi).trans (sw _ hi))
    simp (config := {decide := true}) only [v,powerStep,calculate,Prim.eval,Data.write,Op.eval,
      if_false,if_true,w3,w4,w33,w34,w43,w47,Nat.mod_eq_of_lt bp,Nat.mod_eq_of_lt kp,
      Nat.mod_eq_of_lt sp,pow_succ,and_self]
  obtain ⟨v,ev,_,_,_,mv,sv,_,v4,v33,v34,v43,v47⟩ :=
    exec_range (base:=1) (m:=d) (cur:=2) (last:=35) (one:=1) P X Y
      (dropTape tape 7) y (straight powerStep) I 3 (by decide) (by decide)
      (by omega) (by omega) (Nat.mod_eq_of_lt one)
      ((sy _ (by unfold Fixed; omega)).trans (by omega))
      ((sy _ (by unfold Fixed; omega)).trans base.2.1) start step
  let τ := dropTape (dropTape tape 7) ((3+3)*d+2)
  let z := calculate P X Y τ v initOffsets
  have ez : Exec P X Y τ (straight initOffsets) v 6 z := straight_exec P X Y initOffsets τ v
  have sz (i : ℕ) (hi : Fixed i) (h31 : i≠31) (h32 : i≠32) (h37 : i≠37)
      (h38 : i≠38) (h44 : i≠44) : z.reg i=s.reg i := by
    simp only [z,initOffsets,calculate,Prim.eval,Data.write,if_false,h31,h32,h37,h38,h44,sv i hi]
  refine ⟨_,by omega,z,.seq ey (.seq ev ez),?_,?_,mv,?_⟩
  · intro i hi
    apply sz <;> first | (unfold Fixed; omega) | omega
  · intro i hi h31 h32 h33 h34 h37 h38 h43 h44 h47
    exact sz _ (by unfold Fixed; omega) h31 h32 h37 h38 h44
  have v30 := (sv 30 (by unfold Fixed; omega)).trans ra
  have v36 := (sv 36 (by unfold Fixed; omega)).trans ru
  have v9 := (sv 9 (by unfold Fixed; omega)).trans base.2.2
  have kp := Nat.pow_le_pow_left (show K≤2*K by omega) d
  simp (config := {decide := true}) only [z,initOffsets,calculate,Prim.eval,Data.write,Op.eval,
    if_false,if_true,v4,v33,v34,v43,v47,v30,v36,v9,Nat.add_zero,
    Nat.mod_eq_of_lt (show a+(2*K)^d<radix P n by omega),
    Nat.mod_eq_of_lt (show a+(2*K)^d+(2*K)^d<radix P n by omega),
    Nat.mod_eq_of_lt (show u<radix P n by omega),
    Nat.mod_eq_of_lt (show (2*K)*(2*K)<radix P n by omega),
    Nat.mod_eq_of_lt (show u+(2*K)*(2*K)<radix P n by omega),
    Nat.mod_eq_of_lt (show K^d+K^d<radix P n by omega),true_and,and_true]
  omega

end XYSort.RAM.FM
end

-- Solutions.FastProduct
section
namespace XYSort.RAM.FM
open XYSort.Fast MS
theorem multiply_det (K : ℕ) : ClockDeterministic (multiply K) := by
  have i := initialize_det K
  have t := tables_det K
  have b := body_det
  unfold ClockDeterministic at *
  rw [multiply,Cmd.clockDeterministic,Cmd.clockDeterministic,i,t,b]
  rfl

theorem multiply_cost {K d i j l : ℕ} (hk : 2≤K) (hi : i ≤ 100*(d+1)) (hj : j ≤ 80*K*K+4)
    (hl : l ≤ (60*K+450)*(d+1)*(2*K)^d) :
    i+(j+l) ≤ (100*K*K+1000)*(d+1)*(2*K)^d := by
  have hp : 0<(2*K)^d := by positivity
  have ih := hi.trans (Nat.le_mul_of_pos_right _ hp)
  have jh := (hj.trans (Nat.le_mul_of_pos_right _ (Nat.succ_pos d))).trans
    (Nat.le_mul_of_pos_right _ hp)
  apply (Nat.add_le_add ih (Nat.add_le_add jh hl)).trans
  simp only [← Nat.add_mul]
  apply Nat.mul_le_mul_right
  apply Nat.mul_le_mul_right
  have h : 3*K ≤ K*K+2 := by
    obtain ⟨v,rfl⟩ := Nat.exists_eq_add_of_le hk
    ring_nf
    omega
  simp only [Nat.mul_assoc]
  omega

theorem multiply_correct (K : ℕ) : MulSpec K (multiply K) := by
  intro n d a u x y b c e P X Y tape s hk dd space room ha hu hb hc he base ra rd ru rb rc re
    sep hx hy vx vy
  obtain ⟨i,hi,p,r₁,k₁,g,f₁,r31,r32,r33,r34,r37,r38,r43,r44,r47⟩ :=
    initialize_correct P X Y tape s hk dd space room ha hu base ra rd ru
  have ku := (g 36 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide)).trans ru
  obtain ⟨j,hj,q,r₂,k₂,f₂,o₂,t₂⟩ :=
    tables_correct P X Y (dropTape tape i) p (base_keep base k₁) ku r38 hu
  have same (m : ℕ) (hm : m=30 ∨ m=35 ∨ m=36 ∨ m=39 ∨ m=45 ∨ m=46) : q.reg m=s.reg m :=
    (k₂ m (by omega)).trans (g m (by omega) (by omega) (by omega) (by omega) (by omega)
      (by omega) (by omega) (by omega) (by omega) (by omega))
  have stable : Stable s q 47 := fun m hm => (k₂ m (by omega)).trans (k₁ m hm)
  have ub := sep.2.2.2.2.1
  have uc := sep.2.2.2.2.2
  unfold Apart at ub uc
  obtain ⟨l,hl,z,r₃,k₃,f₃,out⟩ := body_correct P X Y (dropTape (dropTape tape i) j) q
    hk dd space room ha hu hb hc he (base_keep base stable)
    ((same 30 (by decide)).trans ra) ((same 35 (by decide)).trans rd)
    ((same 36 (by decide)).trans ru) ((same 39 (by decide)).trans rb)
    ((same 45 (by decide)).trans rc) ((same 46 (by decide)).trans re)
    ((k₂ 31 (by decide)).trans r31) ((k₂ 32 (by decide)).trans r32)
    ((k₂ 33 (by decide)).trans r33) ((k₂ 34 (by decide)).trans r34)
    ((k₂ 37 (by decide)).trans r37) ((k₂ 38 (by decide)).trans r38)
    ((k₂ 43 (by decide)).trans r43) ((k₂ 44 (by decide)).trans r44)
    ((k₂ 47 (by decide)).trans r47) o₂ t₂ sep hx hy
    (fun m hm => (f₂ (b+m) (by omega)).trans (by rw [f₁]; exact vx m hm))
    (fun m hm => (f₂ (c+m) (by omega)).trans (by rw [f₁]; exact vy m hm))
  exact ⟨_,multiply_cost hk hi hj hl,z,.seq r₁ (.seq r₂ r₃),
    fun m hm => (k₃ m (by omega)).trans (stable m hm),
    fun m ma mu me => (f₃ m ma me).trans ((f₂ m mu).trans (congrFun f₁ m)),out⟩

end XYSort.RAM.FM
end

-- Solutions.DivLayout
section
namespace XYSort.RAM.DV
open MS XYSort.Fast
def Layout.p (L : Layout) := L.K^L.d

def Layout.stop (L : Layout) := L.m+2*((2*L.K)*(2*L.K))

def Layout.work (L : Layout) := (100*L.K*L.K+1000)*(L.d+1)*(2*L.K)^L.d

def Layout.budget (L : Layout) := L.work+100*L.p+100

structure Fits (L : Layout) (r : ℕ) : Prop where
  hk : 2≤L.K
  hd : 0<L.d
  space : 4*((2*L.K)^L.d)^3+2<r
  room : scale L.K ^ L.d * ((2*L.K)^L.d)^2 < r
  bx : L.b+L.p ≤ L.e
  by' : L.c+L.p ≤ L.e
  mem : L.e+8*L.p ≤ L.a
  tab : L.a+3*(2*L.K)^L.d ≤ L.m
  fit : L.stop < r

def Slot.addr (L : Layout) : Slot → ℕ
  | .x => L.b | .y => L.c | .q => L.e | .rem => L.e+L.p | .zeros => L.e+2*L.p
  | .lo => L.e+3*L.p | .hi => L.e+4*L.p-1 | .tmp => L.e+5*L.p
  | .reci => L.e+6*L.p-1 | .test => L.e+7*L.p

theorem Slot.reg_hi (i : Slot) : 47 < i.reg := by cases i <;> decide

structure Ready (L : Layout) (n : ℕ) (s : Data) : Prop where
  base : Base n s
  a : s.reg 48 = L.a
  m : s.reg 49 = L.m
  d : s.reg 50 = L.d
  p : s.reg 51 = L.p
  slot : ∀ i : Slot, s.reg i.reg=i.addr L

structure Keep (L : Layout) (s z : Data) : Prop where
  reg : Stable s z 47
  mem : Frame s z L.e (L.stop-L.e)

def Write (L : Layout) (s z : Data) (i len : ℕ) :=
  ∀ j, j<L.a → (j < i ∨ i+len≤j) → z.mem j=s.mem j

def Has (L : Layout) (s : Data) (i : Slot) (x : ℕ) := Bits s L.p (i.addr L) x

variable {L : Layout} {r n : ℕ} {s z w : Data} {x i m : ℕ} {j : Slot}
theorem Fits.pos (f : Fits L r) : 0<L.p := Nat.pow_pos (by have := f.hk; omega)

theorem Fits.cap (f : Fits L r) : L.a<r ∧ L.m<r ∧ L.e+8*L.p<r ∧ 3<r := by
  have := f.fit
  have := f.mem
  have := f.tab
  have := f.pos
  unfold Layout.stop at *
  omega

theorem Fits.lim (f : Fits L r) (j : Slot) : j.addr L+L.p ≤ L.a := by
  have := f.bx
  have := f.by'
  have := f.mem
  cases j <;> simp only [Slot.addr] <;> omega

theorem Ready.move (h : Ready L n s) (k : Stable s z 47) : Ready L n z :=
  ⟨FM.base_keep h.base k,(k 48 (by decide)).trans h.a,(k 49 (by decide)).trans h.m,
    (k 50 (by decide)).trans h.d,(k 51 (by decide)).trans h.p,
    fun j => (k j.reg (.inr (.inr j.reg_hi))).trans (h.slot j)⟩

theorem Keep.trans (h : Keep L s w) (g : Keep L w z) : Keep L s z :=
  ⟨fun i hi => (g.reg i hi).trans (h.reg i hi),fun i hi => (g.mem i hi).trans (h.mem i hi)⟩

theorem Has.move (h : Has L s j x) (f : Fits L r) (w : Write L s z i m)
    (sep : Apart (j.addr L) L.p i m) : Has L z j x := by
  intro k hk
  have := f.lim j
  unfold Apart at sep
  rw [w _ (by omega) (by omega),h _ hk]

theorem Has.input (h : Has L s j x) (k : Keep L s z)
    (low : j.addr L+L.p≤L.e) : Has L z j x := by
  intro l hl
  rw [k.mem _ (by omega),h l hl]

theorem shifted {a p x : ℕ} (h : Bits s (2*p) a x) (hp : 0<p) :
    Bits s p (a+p-1) (x/2^(p-1)) := by
  intro i hi
  rw [show a+p-1+i=a+(p-1+i) by omega,h _ (by omega),pow_add,Nat.div_div_eq_div_mul]

theorem low_bits {a p x : ℕ} (h : Bits s (2*p) a x) : Bits s p a x :=
  fun i hi => h i (by omega)

end XYSort.RAM.DV
end

-- Solutions.DivCalls
section
namespace XYSort.RAM.DV
open MS
variable {n x y c : ℕ} {L : Layout} (P : Program) (X Y : Fin n → ℝ)
  (tape : ℕ → Fin (radix P n)) (s : Data) (i j o : Slot)
theorem prod_correct (f : Fits L (radix P n)) (h : Ready L n s)
    (lo : L.e≤o.addr L) (hi : o.addr L+2*L.p≤L.a)
    (hx : x<2^L.p) (hy : y<2^L.p) (vx : Has L s i x) (vy : Has L s j y) :
    ∃ t ≤ L.budget, ∃ z, Exec P X Y tape (prod L.K i j o) s t z ∧
      Keep L s z ∧ Write L s z (o.addr L) (2*L.p) ∧ Bits z (2*L.p) (o.addr L) (x*y) := by
  let w := calculate P X Y tape s (mulArgs i j o)
  have ew : Exec P X Y tape (straight (mulArgs i j o)) s 6 w := straight_exec P X Y _ _ _
  have sw : Stable s w 47 := by
    intro k hk
    simp only [w,mulArgs,calculate,Prim.eval,Data.write,if_false,show k≠30 by omega,
      show k≠35 by omega,show k≠36 by omega,show k≠39 by omega,show k≠45 by omega,show k≠46 by omega]
  have cap := f.cap
  have tab := f.tab
  have mem := f.mem
  have fit := f.fit
  have limi := f.lim i
  have limj := f.lim j
  have hd := (FM.axis_room f.hk f.space).2.1
  have args : w.reg 30=L.a ∧ w.reg 35=L.d ∧ w.reg 36=L.m ∧ w.reg 39=i.addr L ∧
      w.reg 45=j.addr L ∧ w.reg 46=o.addr L := by
    have ih := i.reg_hi
    have jh := j.reg_hi
    have oh := o.reg_hi
    simp (config := {decide := true}) only [w,mulArgs,calculate,Prim.eval,Data.write,Op.eval,
      if_false,if_true,h.a,h.m,h.d,h.base.2.2,h.slot,Nat.add_zero,
      show i.reg≠30 by omega,show i.reg≠35 by omega,show i.reg≠36 by omega,
      show j.reg≠30 by omega,show j.reg≠35 by omega,show j.reg≠36 by omega,show j.reg≠39 by omega,
      show o.reg≠30 by omega,show o.reg≠35 by omega,show o.reg≠36 by omega,show o.reg≠39 by omega,
      show o.reg≠45 by omega,Nat.mod_eq_of_lt cap.1,Nat.mod_eq_of_lt cap.2.1,
      Nat.mod_eq_of_lt (show L.d<radix P n by omega),
      Nat.mod_eq_of_lt (show i.addr L<radix P n by omega),
      Nat.mod_eq_of_lt (show j.addr L<radix P n by omega),
      Nat.mod_eq_of_lt (show o.addr L<radix P n by omega),and_self]
  obtain ⟨wa,wd,wm,wi,wj,wo⟩ := args
  have sep : FM.DisjointMul L.K L.d L.a L.m (i.addr L) (j.addr L) (o.addr L) :=
    ⟨.inl tab,.inr limi,.inr limj,.inr hi,.inr (limi.trans (by omega)),.inr (limj.trans (by omega))⟩
  obtain ⟨t,ht,z,ez,sz,fz,bz⟩ :=
    FM.multiply_correct L.K P X Y (dropTape tape 6) w f.hk f.hd f.space f.room
      (tab.trans_lt cap.2.1) fit (limi.trans_lt cap.1) (limj.trans_lt cap.1) (hi.trans_lt cap.1)
      (FM.base_keep h.base sw) wa wd wm wi wj wo sep hx hy vx vy
  change t ≤ L.work at ht
  change ∀ k, (k<L.a ∨ L.a+3*(2*L.K)^L.d≤k) → (k<L.m ∨ L.stop≤k) →
    (k<o.addr L ∨ o.addr L+2*L.p≤k) → z.mem k=s.mem k at fz
  have st : L.m≤L.stop := Nat.le_add_right _ _
  refine ⟨6+t,by unfold Layout.budget; omega,z,.seq ew ez,
    ⟨fun k hk => (sz k hk).trans (sw k hk),?_⟩,?_,bz⟩
  · exact fun k hk => fz k (by omega) (by omega) (by omega)
  · exact fun k hk g => fz k (.inl hk) (.inl (by omega)) g

theorem minus_correct (f : Fits L (radix P n)) (h : Ready L n s)
    (lo : L.e≤o.addr L) (sep₁ : o.addr L ≤ i.addr L ∨ i.addr L+L.p≤o.addr L)
    (sep₂ : o.addr L ≤ j.addr L ∨ j.addr L+L.p≤o.addr L)
    (hx : x<2^L.p) (hy : y<2^L.p) (hc : c≤1) (vx : Has L s i x) (vy : Has L s j y) :
    ∃ t ≤ L.budget, ∃ z, Exec P X Y tape (minus i j o c) s t z ∧
      Keep L s z ∧ Write L s z (o.addr L) L.p ∧ Has L z o (diff L.p x y c) ∧
      z.reg 37=borrow x y c := by
  let w := calculate P X Y tape s (subArgs i j o c)
  have ew : Exec P X Y tape (straight (subArgs i j o c)) s 5 w := straight_exec P X Y _ _ _
  have sw : Stable s w 47 := by
    intro k hk
    simp only [w,subArgs,calculate,Prim.eval,Data.write,if_false,
      show k≠35 by omega,show k≠37 by omega,show k≠39 by omega,show k≠45 by omega,show k≠46 by omega]
  have cap := f.cap
  have tab := f.tab
  have mem := f.mem
  have limi := f.lim i
  have limj := f.lim j
  have limo := f.lim o
  have args : w.reg 35=L.p ∧ w.reg 37=c ∧ w.reg 39=i.addr L ∧
      w.reg 45=j.addr L ∧ w.reg 46=o.addr L := by
    have ih := i.reg_hi
    have jh := j.reg_hi
    have oh := o.reg_hi
    simp (config := {decide := true}) only [w,subArgs,calculate,Prim.eval,Data.write,Op.eval,
      if_false,if_true,h.p,h.base.2.2,h.slot,Nat.add_zero,
      show i.reg≠35 by omega,show i.reg≠37 by omega,
      show j.reg≠35 by omega,show j.reg≠37 by omega,show j.reg≠39 by omega,
      show o.reg≠35 by omega,show o.reg≠37 by omega,show o.reg≠39 by omega,
      show o.reg≠45 by omega,Nat.mod_eq_of_lt (show c<radix P n by omega),
      Nat.mod_eq_of_lt (show L.p<radix P n by omega),
      Nat.mod_eq_of_lt (show i.addr L<radix P n by omega),
      Nat.mod_eq_of_lt (show j.addr L<radix P n by omega),
      Nat.mod_eq_of_lt (show o.addr L<radix P n by omega),and_self]
  obtain ⟨wp,wc,wi,wj,wo⟩ := args
  obtain ⟨z,ez,sz,fz,bz,cz⟩ := subtract_correct P X Y (dropTape tape 5) w
    f.pos cap.2.2.2 (limi.trans_lt cap.1) (limj.trans_lt cap.1) (limo.trans_lt cap.1)
    (FM.base_keep h.base sw) wp wc wi wj wo sep₁ sep₂ hx hy hc vx vy
  have st : L.m≤L.stop := Nat.le_add_right _ _
  refine ⟨_,by unfold Layout.budget; omega,z,.seq ew ez,
    ⟨fun k hk => (sz k hk).trans (sw k hk),?_⟩,fun k _ => fz k,bz,cz⟩
  exact fun k hk => fz k (by omega)

end XYSort.RAM.DV
end

-- Solutions.DivIter
section
namespace XYSort.RAM.DV
open MS XYSort.DivNewton
theorem prod_det (K : ℕ) (i j o : Slot) : ClockDeterministic (prod K i j o) := by
  have h := FM.multiply_det K
  have good (v : Slot) : clockOrdinary v.reg=true := by cases v <;> rfl
  unfold ClockDeterministic at *
  rw [prod,Cmd.clockDeterministic,h]
  simp only [mulArgs,straight,Cmd.clockDeterministic,Prim.clockDeterministic,good]
  rfl

theorem update_det (K : ℕ) : ClockDeterministic (update K) := by
  have h := prod_det K .y .reci .lo
  have k := prod_det K .reci .lo .tmp
  unfold ClockDeterministic at *
  rw [update,Cmd.clockDeterministic,Cmd.clockDeterministic,h,k]
  rfl

variable {L : Layout} {n y u : ℕ}
  (P : Program) (X Y : Fin n → ℝ) (tape : ℕ → Fin (radix P n)) (s : Data)
theorem update_correct (j : ℕ) (f : Fits L (radix P n)) (s₀ : Ready L n s)
    (hy : 0<y) (yf : y<2^u) (hp : 2*u+5≤L.p)
    (vy : Has L s .y y) (vz : Has L s .zeros 0) (vr : Has L s .reci (reciprocal L.p y j)) :
    ∃ t ≤ 3*L.budget, ∃ z, Exec P X Y tape (update L.K) s t z ∧
      Keep L s z ∧ Has L z .zeros 0 ∧ Has L z .reci (reciprocal L.p y (j+1)) := by
  obtain ⟨rf,pos,bd⟩ := rec_bounds hy yf hp j
  have yb := yf.trans_le (Nat.pow_le_pow_right (show 0<2 by decide) (show u≤L.p by omega))
  have mem := f.mem
  have grid := grid_eq f.pos
  have fit : y*reciprocal L.p y j < 2^L.p := by omega
  obtain ⟨t,ht,w,ew,kw,fw,pw⟩ := prod_correct P X Y tape s .y .reci .lo f s₀
    (by simp [Slot.addr]) (by simp only [Slot.addr]; omega) yb rf vy vr
  have wz := vz.move f fw (by simp only [Apart,Slot.addr]; omega)
  have wr := vr.move f fw (by simp only [Apart,Slot.addr]; omega)
  let τ := dropTape tape t
  obtain ⟨l,hl,v,ev,kv,fv,bv,_⟩ := minus_correct P X Y τ w .zeros .lo .lo f
    (s₀.move kw.reg) (by simp [Slot.addr]) (by simp only [Slot.addr]; omega)
    (Or.inl le_rfl) (by positivity) fit (by decide : 0≤1) wz (low_bits pw)
  have d : diff L.p 0 (y*reciprocal L.p y j) 0 = 2^L.p - y*reciprocal L.p y j := by
    simp only [diff,zero_add,add_zero,Nat.mod_eq_of_lt
      (show 2^L.p-y*reciprocal L.p y j<2^L.p by omega)]
  rw [d] at bv
  have vz' := wz.move f fv (by simp only [Apart,Slot.addr]; omega)
  have vr' := wr.move f fv (by simp only [Apart,Slot.addr]; omega)
  obtain ⟨m,hm,z,ez,kz,fz,pz⟩ := prod_correct P X Y (dropTape τ l) v .reci .lo .tmp f
    (s₀.move (kw.trans kv).reg) (by simp [Slot.addr]) (by simp only [Slot.addr]; omega)
    rf (show 2^L.p-y*reciprocal L.p y j<2^L.p by omega) vr' bv
  refine ⟨t+(l+m),by omega,z,.seq ew (.seq ev ez),kw.trans (kv.trans kz),
    vz'.move f fz (by simp only [Apart,Slot.addr]; omega),?_⟩
  rw [rec_next y hp]
  have a := shifted pz f.pos
  rw [show Slot.tmp.addr L+L.p-1=Slot.reci.addr L by simp only [Slot.addr]; omega] at a
  exact a

theorem iterate_det (K : ℕ) : ClockDeterministic (iterateCmd K) := by
  have h := update_det K
  unfold ClockDeterministic at *
  rw [iterateCmd,rangeLoop,Cmd.clockDeterministic,Cmd.clockDeterministic,h]
  rfl

theorem iterate_correct (f : Fits L (radix P n)) (s₀ : Ready L n s)
    (hy : 0<y) (yf : y<2^u) (hp : 2*u+5≤L.p)
    (vy : Has L s .y y) (vz : Has L s .zeros 0) (vr : Has L s .reci (DivNewton.start L.p y))
    (cur : s.reg 62=1) (last : s.reg 63=2+L.K*L.d) (time : 1+(2+L.K*L.d)<radix P n) :
    ∃ t ≤ (3*L.budget+3)*(2+L.K*L.d)+2, ∃ z, Exec P X Y tape (iterateCmd L.K) s t z ∧
      Ready L n z ∧ Stable s z 63 ∧ Frame s z L.e (L.stop-L.e) ∧
      Has L z .zeros 0 ∧ Has L z .reci (reciprocal L.p y (2+L.K*L.d)) := by
  let I := fun (j : ℕ) (w : Data) => Ready L n w ∧ Stable s w 63 ∧ Frame s w L.e (L.stop-L.e) ∧
    Has L w .zeros 0 ∧ Has L w .reci (reciprocal L.p y j)
  have init : I 0 s := ⟨s₀,fun _ _ => rfl,fun _ _ => rfl,vz,vr⟩
  have body (j : ℕ) (_hj : j<2+L.K*L.d) (w : Data) (τ : ℕ → Fin (radix P n))
      (c : w.reg 62=1+j) (l : w.reg 63=1+(2+L.K*L.d)-1) (one : w.reg 1=1) (inv : I j w) :
      ∃ t v, Exec P X Y τ (update L.K) w t v ∧ 0≤t ∧ t≤3*L.budget ∧
        v.reg 62=1+j ∧ v.reg 63=1+(2+L.K*L.d)-1 ∧ v.reg 1=1 ∧
        I (j+1) (v.write (radix P n) 62 (1+j+1)) := by
    obtain ⟨rw',sw,fw,wz,wr⟩ := inv
    have wy : Has L w .y y := Bits.move vy fw (.inl f.by')
    obtain ⟨t,ht,v,ev,kv,zz,rr⟩ := update_correct P X Y τ w j f rw' hy yf hp wy wz wr
    have rv := rw'.move kv.reg
    refine ⟨t,v,ev,Nat.zero_le _,ht,(kv.reg _ (by decide)).trans c,
      (kv.reg _ (by decide)).trans l,(kv.reg _ (by decide)).trans one,⟨rv.base,rv.a,rv.m,rv.d,rv.p,?_⟩,
      ?_,fun i h => (kv.mem i h).trans (fw i h),zz,rr⟩
    · intro i
      have ne : i.reg≠62 := by cases i <;> decide
      simp only [Data.write,if_neg ne,rv.slot]
    · intro i h
      exact (show (v.write (radix P n) 62 (1+j+1)).reg i=v.reg i from if_neg (by omega)).trans
        ((kv.reg _ (by omega)).trans (sw _ h))
  obtain ⟨t,z,ez,_,bound,_,_,_,post⟩ := exec_range_bounds
    (base:=1) (m:=2+L.K*L.d) (cur:=62) (last:=63) (one:=1)
    P X Y tape s (update L.K) I (fun _ => 0) (fun _ => 3*L.budget)
    (by decide) (by decide) (by omega) time cur (by omega) s₀.base.2.1 init body
  rw [rangeCost_const] at bound
  exact ⟨t,bound,z,ez,post⟩

end XYSort.RAM.DV
end

-- Solutions.DivCorrect
section
namespace XYSort.RAM.DV
open MS XYSort.DivNewton
private theorem reduced {p x y : ℕ} (hx : x<2^p) (h : y≤x) :
    diff p x y 0=x-y := by
  unfold diff
  rw [Nat.add_zero,show x+2^p-y=x-y+2^p by omega,Nat.add_mod_right,Nat.mod_eq_of_lt (by omega)]

private theorem copied {p x : ℕ} (hx : x<2^p) : diff p x 0 0=x := reduced hx (Nat.zero_le _)

variable {L : Layout} {n x y q u : ℕ}
  (P : Program) (X Y : Fin n → ℝ) (tape : ℕ → Fin (radix P n)) (s : Data)
theorem correction_correct (f : Fits L (radix P n)) (s₀ : Ready L n s)
    (hy : 0<y) (xf : x<2^L.p) (lo : q*y≤x) (hi : x<(q+2)*y)
    (vz : Has L s .zeros 0) (vq : Has L s .hi q) (vr : Has L s .rem (x-q*y))
    (vt : Has L s .test (diff L.p (x-q*y) y 0)) (cb : s.reg 37=borrow (x-q*y) y 0) :
    ∃ t ≤ 3*L.budget+2, ∃ z, Exec P X Y tape correction s t z ∧
      Keep L s z ∧ Has L z .q (x/y) ∧ Has L z .rem (x%y) := by
  have hp := f.pos
  have qx := (Nat.le_mul_of_pos_right q hy).trans lo
  have qf := qx.trans_lt xf
  have zz : 0<2^L.p := by positivity
  obtain ⟨div,mod⟩ := corrected lo hi
  by_cases h : y≤x-q*y
  · rw [if_pos h] at div mod
    have test : s.reg 37≤s.reg 9 := by rw [cb,s₀.base.2.2,borrow,if_neg (by omega)]
    have qq : q+1<2^L.p := by
      rw [←div]
      exact (Nat.div_le_self _ _).trans_lt xf
    have raw : diff L.p 0 q 1 = 2^L.p-(q+1) := by
      unfold diff
      rw [Nat.zero_add,Nat.mod_eq_of_lt (by omega)]
    have flip : diff L.p 0 (diff L.p 0 q 1) 0 = q+1 := by
      rw [raw]
      unfold diff
      rw [Nat.zero_add, Nat.add_zero, Nat.sub_sub_self qq.le,Nat.mod_eq_of_lt qq]
    have fit : x-q*y<2^L.p := by omega
    rw [reduced fit h] at vt
    obtain ⟨t,ht,w,ew,kw,fw,rw',_⟩ := minus_correct P X Y (dropTape tape 1) s
      .test .zeros .rem f s₀ (by simp [Slot.addr]) (by simp only [Slot.addr]; omega)
      (by simp only [Slot.addr]; omega) (show x-q*y-y<2^L.p by omega) zz (by decide : 0≤1) vt vz
    rw [copied (show x-q*y-y<2^L.p by omega)] at rw'
    have wz := vz.move f fw (by simp only [Slot.addr,Apart]; omega)
    have wq := vq.move f fw (by simp only [Slot.addr,Apart]; omega)
    let τ := dropTape (dropTape tape 1) t
    obtain ⟨l,hl,v,ev,kv,fv,neg,_⟩ := minus_correct P X Y τ w .zeros .hi .test f
      (s₀.move kw.reg) (by simp [Slot.addr]) (by simp only [Slot.addr]; omega)
      (by simp only [Slot.addr]; omega) zz qf (le_rfl : 1≤1) wz wq
    have vr' := rw'.move f fv (by simp only [Slot.addr,Apart]; omega)
    have vz' := wz.move f fv (by simp only [Slot.addr,Apart]; omega)
    obtain ⟨m,hm,z,ez,kz,fz,qz,_⟩ := minus_correct P X Y (dropTape τ l) v .zeros .test .q f
      (s₀.move (kw.trans kv).reg) le_rfl (by simp only [Slot.addr]; omega)
      (by simp only [Slot.addr]; omega) zz (show diff L.p 0 q 1<2^L.p by rw [raw]; omega)
      (by decide : 0≤1) vz' neg
    rw [flip,←div] at qz
    rw [←mod] at vr'
    exact ⟨1+(t+(l+m)),by omega,z,.ifTrue test (.seq ew (.seq ev ez)),kw.trans (kv.trans kz),
      qz,vr'.move f fz (by simp only [Slot.addr,Apart]; omega)⟩
  · rw [if_neg h] at div mod
    have test : ¬s.reg 37≤s.reg 9 := by rw [cb,s₀.base.2.2,borrow,if_pos (by omega)]; decide
    obtain ⟨t,ht,z,ez,kz,fz,qz,_⟩ := minus_correct P X Y (dropTape tape 1) s
      .hi .zeros .q f s₀ le_rfl (by simp only [Slot.addr]; omega)
      (by simp only [Slot.addr]; omega) qf zz (by decide : 0≤1) vq vz
    rw [copied qf,←div] at qz
    rw [←mod] at vr
    exact ⟨1+t+1,by omega,z,.ifFalse test ez,kz,qz,vr.move f fz (by simp only [Slot.addr,Apart]; omega)⟩

theorem finish_det (K : ℕ) : ClockDeterministic (finish K) := by
  have h := prod_det K .x .reci .lo
  have k := prod_det K .hi .y .tmp
  unfold ClockDeterministic at *
  rw [finish,Cmd.clockDeterministic,Cmd.clockDeterministic,h,k]
  rfl

set_option maxHeartbeats 800000 in
theorem finish_correct (f : Fits L (radix P n)) (s₀ : Ready L n s)
    (hy : 0<y) (xf : x<2^u) (yf : y<2^u) (hp : 2*u+5≤L.p)
    (vx : Has L s .x x) (vy : Has L s .y y) (vz : Has L s .zeros 0)
    (vr : Has L s .reci (reciprocal L.p y (2+L.K*L.d))) :
    ∃ t ≤ 7*L.budget+2, ∃ z, Exec P X Y tape (finish L.K) s t z ∧
      Keep L s z ∧ Has L z .q (x/y) ∧ Has L z .rem (x%y) := by
  have mem := f.mem
  have c := f.by'
  have b := f.bx
  have le := Nat.pow_le_pow_right (show 0<2 by decide) (show u≤L.p by omega)
  have xb := xf.trans_le le
  have yb := yf.trans_le le
  have rf := (rec_bounds hy yf hp (2+L.K*L.d)).1
  let q := x*reciprocal L.p y (2+L.K*L.d)/2^(L.p-1)
  obtain ⟨lo,hi,_⟩ := XYSort.DivNewton.divide hy xf yf hp (L.K*L.d) (depth hp)
  change q*y≤x at lo
  change x<(q+2)*y at hi
  have qf := (Nat.le_mul_of_pos_right q hy).trans_lt (lo.trans_lt xb)
  obtain ⟨t,ht,w,ew,kw,fw,pw⟩ := prod_correct P X Y tape s .x .reci .lo f s₀
    (by simp [Slot.addr]) (by simp only [Slot.addr]; omega) xb rf vx vr
  have wz := vz.move f fw (by simp only [Apart,Slot.addr]; omega)
  have wq : Has L w .hi q := by
    have a := shifted pw f.pos
    rw [show Slot.lo.addr L+L.p-1=Slot.hi.addr L by simp only [Slot.addr]; omega] at a
    exact a
  let τ := dropTape tape t
  obtain ⟨l,hl,v,ev,kv,fv,pv⟩ := prod_correct P X Y τ w .hi .y .tmp f
    (s₀.move kw.reg) (by simp [Slot.addr]) (by simp only [Slot.addr]; omega)
    qf yb wq (vy.input kw c)
  have vz' := wz.move f fv (by simp only [Apart,Slot.addr]; omega)
  have vq := wq.move f fv (by simp only [Apart,Slot.addr]; omega)
  let σ := dropTape τ l
  obtain ⟨m,hm,r,er,kr,fr,rr,_⟩ := minus_correct P X Y σ v .x .tmp .rem f
    (s₀.move (kw.trans kv).reg) (by simp [Slot.addr]) (by simp only [Slot.addr]; omega)
    (by simp only [Slot.addr]; omega) xb (lo.trans_lt xb) (by decide : 0≤1)
    (vx.input (kw.trans kv) b) (low_bits pv)
  rw [reduced xb lo] at rr
  have rz := vz'.move f fr (by simp only [Apart,Slot.addr]; omega)
  have rq := vq.move f fr (by simp only [Apart,Slot.addr]; omega)
  have k := (kw.trans kv).trans kr
  let η := dropTape σ m
  obtain ⟨g,hg,a,ea,ka,fa,test,cb⟩ := minus_correct P X Y η r .rem .y .test f
    (s₀.move k.reg) (by simp [Slot.addr]) (by simp only [Slot.addr]; omega)
    (by simp only [Slot.addr]; omega) (show x-q*y < 2^L.p by omega) yb (by decide : 0≤1)
    rr (vy.input k c)
  obtain ⟨u,hu,z,ez,kz,out⟩ := correction_correct P X Y (dropTape η g) a f
    (s₀.move (k.trans ka).reg) hy xb lo hi (rz.move f fa (by simp only [Apart,Slot.addr]; omega))
    (rq.move f fa (by simp only [Apart,Slot.addr]; omega))
    (rr.move f fa (by simp only [Apart,Slot.addr]; omega)) test cb
  exact ⟨_,by omega,z,.seq ew (.seq ev (.seq er (.seq ea ez))),k.trans (ka.trans kz),out⟩

end XYSort.RAM.DV
end

-- Solutions.DivInit
section
namespace XYSort.RAM.DV
open MS
structure Input (L : Layout) (n : ℕ) (s : Data) : Prop where
  base : Base n s
  a : s.reg 48=L.a
  m : s.reg 49=L.m
  d : s.reg 50=L.d
  p : s.reg 51=L.p
  x : s.reg 52=L.b
  y : s.reg 53=L.c
  q : s.reg 54=L.e

variable {n : ℕ} {L : Layout}
theorem Fits.kd {r : ℕ} (f : Fits L r) : L.K*L.d≤L.p := by
  have hd := f.hd
  have hk := f.hk
  have t := Nat.lt_two_pow_self (n:=L.d-1)
  have y := Nat.pow_le_pow_left hk (L.d-1)
  have h := Nat.mul_le_mul_left L.K (show L.d≤L.K^(L.d-1) by omega)
  rw [Nat.mul_comm L.K (_^_),← pow_succ,Nat.sub_add_cancel hd] at h
  exact h

set_option maxHeartbeats 800000 in
theorem init_correct (P : Program) (X Y : Fin n → ℝ)
    (tape : ℕ → Fin (radix P n)) (s : Data)
    (f : Fits L (radix P n)) (h : Input L n s) :
    ∃ z, Exec P X Y tape (straight (initOps L.K)) s 14 z ∧
      Ready L n z ∧ Stable s z 63 ∧ z.mem=s.mem ∧ z.reg 62=1 ∧ z.reg 63=2+L.K*L.d := by
  let z := calculate P X Y tape s (initOps L.K)
  have ez : Exec P X Y tape (straight (initOps L.K)) s 14 z := straight_exec P X Y _ _ _
  have unchanged (i : ℕ) (hi : i<55 ∨ 63 < i) : z.reg i=s.reg i := by
    simp only [z,initOps,calculate,Prim.eval,Data.write,if_false,
      show i≠55 by omega,show i≠56 by omega,show i≠57 by omega,show i≠58 by omega,
      show i≠59 by omega,show i≠60 by omega,show i≠61 by omega,show i≠62 by omega,show i≠63 by omega]
  have cap := f.cap
  have pos := f.pos
  have kd := f.kd
  have kp := (Nat.le_mul_of_pos_right L.K f.hd).trans kd
  have counters : z.reg 62=1 ∧ z.reg 63=2+L.K*L.d := by
    simp (config := {decide := true}) only [z,initOps,calculate,Prim.eval,Data.write,Op.eval,
      if_false,if_true,h.d,h.base.2.1,Nat.mod_eq_of_lt (show 1<radix P n by omega),
      Nat.mod_eq_of_lt (show L.K<radix P n by omega),
      Nat.mod_eq_of_lt (show L.K*L.d<radix P n by omega),
      Nat.mod_eq_of_lt (show L.K*L.d+1<radix P n by omega),
      Nat.mod_eq_of_lt (show L.K*L.d+1+1<radix P n by omega),true_and]
    omega
  refine ⟨z,ez,⟨h.base,h.a,h.m,h.d,h.p,?_⟩,fun i hi => unchanged i (by omega),rfl,counters⟩
  have h2 : L.e+L.p+L.p=L.e+2*L.p := by omega
  have h3 : L.e+2*L.p+L.p=L.e+3*L.p := by omega
  have h4 : L.e+3*L.p+L.p=L.e+4*L.p := by omega
  have h5 : L.e+4*L.p+L.p=L.e+5*L.p := by omega
  have h6 : L.e+5*L.p+L.p=L.e+6*L.p := by omega
  have h7 : L.e+6*L.p+L.p=L.e+7*L.p := by omega
  have vals : z.reg 55=L.e+L.p ∧ z.reg 56=L.e+2*L.p ∧ z.reg 57=L.e+3*L.p ∧
      z.reg 58=L.e+4*L.p-1 ∧ z.reg 59=L.e+5*L.p ∧ z.reg 60=L.e+6*L.p-1 ∧
      z.reg 61=L.e+7*L.p := by
    simp (config := {decide := true}) only [z,initOps,calculate,Prim.eval,Data.write,Op.eval,
      if_false,if_true,h.p,h.q,h.base.2.1,h2,h3,h4,h5,h6,h7,
      Nat.mod_eq_of_lt (show L.e+L.p<radix P n by omega),
      Nat.mod_eq_of_lt (show L.e+2*L.p<radix P n by omega),
      Nat.mod_eq_of_lt (show L.e+3*L.p<radix P n by omega),
      Nat.mod_eq_of_lt (show L.e+4*L.p<radix P n by omega),
      Nat.mod_eq_of_lt (show L.e+5*L.p<radix P n by omega),
      Nat.mod_eq_of_lt (show L.e+6*L.p<radix P n by omega),
      Nat.mod_eq_of_lt (show L.e+7*L.p<radix P n by omega),
      show L.e+4*L.p+radix P n-1=L.e+4*L.p-1+radix P n by omega,
      show L.e+6*L.p+radix P n-1=L.e+6*L.p-1+radix P n by omega,Nat.add_mod_right,
      Nat.mod_eq_of_lt (show L.e+4*L.p-1<radix P n by omega),
      Nat.mod_eq_of_lt (show L.e+6*L.p-1<radix P n by omega),and_self]
  obtain ⟨r55,r56,r57,r58,r59,r60,r61⟩ := vals
  intro i
  cases i
  · exact h.x
  · exact h.y
  · exact h.q
  · exact r55
  · exact r56
  · exact r57
  · exact r58
  · exact r59
  · exact r60
  · exact r61

end XYSort.RAM.DV
end

-- Solutions.DivScan
section
namespace XYSort.RAM.DV
open MS
variable {L : Layout} {n y u : ℕ}
private theorem top_bit (hy : 0<y) : y/2^(Nat.log 2 y)%2=1 := by
  have e : y/2^(Nat.log 2 y)=1 := by
    apply Nat.div_eq_of_lt_le
    · rw [one_mul]
      exact Nat.pow_log_le_self _ hy.ne'
    · have h := Nat.lt_pow_succ_log_self (b:=2) (by decide) y
      rw [pow_succ,Nat.mul_comm] at h
      exact h
  rw [e]

private theorem scanTest_correct (P : Program) (X Y : Fin n → ℝ)
    (tape : ℕ → Fin (radix P n)) (s : Data) (j : ℕ)
    (hy : 0<y) (hj : j<radix P n) (h₂ : s.reg 2=j) (h₁ : s.reg 1=1)
    (h₅ : s.reg 5=y/2^j%2) (h₉ : s.reg 9=0)
    (h₄ : Nat.log 2 y < j → s.reg 4=Nat.log 2 y) :
    ∃ z, Exec P X Y tape scanTest s 2 z ∧ z.mem=s.mem ∧ (∀ l, l≠4 → z.reg l=s.reg l) ∧
      (Nat.log 2 y < j+1 → z.reg 4=Nat.log 2 y) := by
  by_cases a : s.reg 1≤s.reg 5
  · refine ⟨_,.ifTrue a (.prim _),rfl,fun _ e => if_neg e,?_⟩
    intro h
    have eq : j=Nat.log 2 y := by
      by_contra g
      have e := Nat.lt_pow_of_log_lt (show 1<2 by decide) (show Nat.log 2 y<j by omega)
      rw [h₁,h₅,Nat.div_eq_of_lt e] at a
      omega
    change (s.reg 2+s.reg 9)%radix P n=_
    rw [h₂,h₉,add_zero,Nat.mod_eq_of_lt hj,eq]
  · refine ⟨s,.ifFalse a .skip,rfl,fun _ _ => rfl,?_⟩
    intro h
    apply h₄
    by_contra g
    rw [h₁,h₅,show j=Nat.log 2 y by omega,top_bit hy] at a
    omega

set_option maxHeartbeats 800000 in
theorem scan_correct (P : Program) (X Y : Fin n → ℝ)
    (tape : ℕ → Fin (radix P n)) (s : Data)
    (f : Fits L (radix P n)) (s₀ : Ready L n s)
    (hy : 0<y) (yf : y<2^u) (hp : 2*u+5≤L.p) (vy : Has L s .y y) :
    ∃ z, Exec P X Y tape scanCmd s (2+((8+3)*L.p+2)) z ∧
      Keep L s z ∧ Has L z .zeros 0 ∧ Has L z .reci 0 ∧ z.reg 3=L.p-1 ∧
      z.reg 4=Nat.log 2 y := by
  have cap := f.cap
  have pos := f.pos
  have mm := f.mem
  have tab := f.tab
  have st : L.m≤L.stop := Nat.le_add_right _ _
  have low := f.by'
  let I := fun (j : ℕ) (w : Data) =>
    Keep L s w ∧ Bits w j (Slot.zeros.addr L) 0 ∧ Bits w j (Slot.reci.addr L) 0 ∧
      (Nat.log 2 y < j → w.reg 4=Nat.log 2 y)
  let z₀ := calculate P X Y tape s scanInit
  have ez₀ : Exec P X Y tape (straight scanInit) s 2 z₀ := straight_exec P X Y _ _ _
  have sz₀ : Stable s z₀ 47 := by
    intro l h
    simp only [z₀,scanInit,calculate,Prim.eval,Data.write,if_false,show l≠2 by omega,show l≠3 by omega]
  have z₂ : z₀.reg 2=0 := by simp [z₀,scanInit,calculate,Prim.eval,Data.write]
  have z₃ : z₀.reg 3=0+L.p-1 := by
    simp (config := {decide := true}) only [z₀,scanInit,calculate,Prim.eval,Data.write,Op.eval,
      if_true,if_false,s₀.p,s₀.base.2.1,show L.p+radix P n-1=L.p-1+radix P n by omega,
      Nat.add_mod_right,Nat.mod_eq_of_lt (show L.p-1<radix P n by omega),zero_add]
  have start : I 0 z₀ := ⟨⟨sz₀,fun _ _ => rfl⟩,fun _ h => by omega,fun _ h => by omega,fun h => by omega⟩
  have step (j : ℕ) (hj : j<L.p) (w : Data) (τ : ℕ → Fin (radix P n))
      (cur : w.reg 2=0+j) (stop : w.reg 3=0+L.p-1) (unit : w.reg 1=1) (inv : I j w) :
      ∃ v, Exec P X Y τ (.seq (straight scanOps) scanTest) w 8 v ∧
        v.reg 2=0+j ∧ v.reg 3=0+L.p-1 ∧ v.reg 1=1 ∧ I (j+1) (v.write (radix P n) 2 (0+j+1)) := by
    obtain ⟨kw,zw,rw',top⟩ := inv
    have ready := s₀.move kw.reg
    have w53 : w.reg 53=L.c := ready.slot .y
    have w56 : w.reg 56=L.e+2*L.p := ready.slot .zeros
    have w60 : w.reg 60=L.e+6*L.p-1 := ready.slot .reci
    have w9 := ready.base.2.2
    have w2 := cur.trans (zero_add j)
    have my : w.mem (L.c+j)=y/2^j%2 := vy.input kw low j hj
    let a := calculate P X Y τ w scanOps
    have ea : Exec P X Y τ (straight scanOps) w 6 a := straight_exec P X Y _ _ _
    have sa (l : ℕ) (h : l≠5) : a.reg l=w.reg l := by
      simp only [a,scanOps,calculate,Prim.eval,Data.write,Data.store,if_false,h]
    have vals : a.reg 5=y/2^j%2 ∧ ∀ l, a.mem l =
        if l=L.e+6*L.p-1+j then 0 else if l=L.e+2*L.p+j then 0 else w.mem l := by
      simp (config := {decide := true}) only [a,scanOps,calculate,Prim.eval,Data.write,
        Data.store,Op.eval,if_false,if_true,w53,w56,w60,w2,w9,
        Nat.mod_eq_of_lt (show L.e+2*L.p+j<radix P n by omega),
        Nat.mod_eq_of_lt (show L.e+6*L.p-1+j<radix P n by omega),
        Nat.mod_eq_of_lt (show L.c+j<radix P n by omega),
        if_neg (show L.c+j≠L.e+6*L.p-1+j by omega),if_neg (show L.c+j≠L.e+2*L.p+j by omega),
        my,Nat.mod_eq_of_lt (show y/2^j%2<radix P n by omega),forall_const,and_self]
    obtain ⟨v,ev,mv,sv,hv⟩ := scanTest_correct P X Y (dropTape τ 6) a j hy
      (by omega) w2 unit vals.1 w9 top
    refine ⟨v,.seq ea ev,(sv _ (by decide)).trans cur,(sv _ (by decide)).trans stop,
      (sv _ (by decide)).trans unit,⟨?_,?_⟩,?_,?_,hv⟩
    · intro l hl
      exact (show (v.write (radix P n) 2 (0+j+1)).reg l=v.reg l from if_neg (by omega)).trans
        ((sv _ (by omega)).trans ((sa _ (by omega)).trans (kw.reg _ hl)))
    · intro l hl
      change v.mem l=_
      rw [mv,vals.2,if_neg (by omega),if_neg (by omega),kw.mem _ hl]
    · intro l hl
      change v.mem (L.e+2*L.p+l)=_
      rw [mv,vals.2,if_neg (by omega)]
      split
      · simp
      · exact zw _ (by omega)
    · intro l hl
      change v.mem (L.e+6*L.p-1+l)=_
      rw [mv,vals.2]
      split
      · simp
      · rw [if_neg (by omega)]
        exact rw' _ (by omega)
  obtain ⟨z,ez,_,last,_,kz,zs,rs,top⟩ :=
    exec_range (base:=0) (m:=L.p) (cur:=2) (last:=3) (one:=1) P X Y (dropTape tape 2)
      z₀ (.seq (straight scanOps) scanTest) I 8 (by decide) (by decide) (by omega) (by omega)
      z₂ z₃ ((sz₀ 1 (by decide)).trans s₀.base.2.1) start step
  have := Nat.log_lt_of_lt_pow hy.ne' yf
  exact ⟨z,.seq ez₀ ez,kz,zs,rs,by omega,top (by omega)⟩

end XYSort.RAM.DV
end

-- Solutions.DivSeed
section
namespace XYSort.RAM.DV
open MS
private theorem onehot (i j : ℕ) : 2^j/2^i%2 = if i=j then 1 else 0 := by
  rcases lt_trichotomy i j with lt|eq|gt
  · rw [if_neg lt.ne,show j=i+(j-i-1+1) by omega,pow_add 2 i,
      Nat.mul_div_cancel_left _ (by positivity),pow_succ 2 (j-i-1),Nat.mul_mod_left]
  · rw [eq,if_pos rfl,Nat.div_self (by positivity)]
  · rw [if_neg gt.ne',Nat.div_eq_of_lt (Nat.pow_lt_pow_right (by decide) gt),Nat.zero_mod]

theorem seed_correct {n u y : ℕ} {L : Layout} (P : Program) (X Y : Fin n → ℝ)
    (tape : ℕ → Fin (radix P n)) (s : Data)
    (f : Fits L (radix P n)) (s₀ : Ready L n s)
    (hy : 0<y) (yf : y<2^u) (hp : 2*u+5≤L.p) (vy : Has L s .y y) :
    ∃ t ≤ L.budget, ∃ z, Exec P X Y tape seed s t z ∧
      Keep L s z ∧ Has L z .zeros 0 ∧ Has L z .reci (DivNewton.start L.p y) := by
  obtain ⟨w,ew,kw,zw,rw',w3,w4⟩ := scan_correct P X Y tape s f s₀ hy yf hp vy
  let τ := dropTape tape (2+((8+3)*L.p+2))
  let z := calculate P X Y τ w writeOne
  have ez : Exec P X Y τ (straight writeOne) w 4 z := straight_exec P X Y _ _ _
  have cap := f.cap
  have mm := f.mem
  have tab := f.tab
  have st : L.m≤L.stop := Nat.le_add_right _ _
  have lg := Nat.log_lt_of_lt_pow hy.ne' yf
  have h₁ := (s₀.move kw.reg).base.2.1
  have h₆₀ : w.reg 60 = L.e+6*L.p-1 := (s₀.move kw.reg).slot .reci
  have write (i : ℕ) :
      z.mem i=if i=L.e+6*L.p-1+(L.p-2-Nat.log 2 y) then 1 else w.mem i := by
    simp (config := {decide := true}) only [z,writeOne,calculate,Prim.eval,Data.store,
      Data.write,Op.eval,if_false,if_true,w3,w4,h₁,h₆₀,
      show L.p-1+radix P n-Nat.log 2 y=L.p-1-Nat.log 2 y+radix P n by omega,
      show L.p-1-Nat.log 2 y+radix P n-1=L.p-2-Nat.log 2 y+radix P n by omega,
      Nat.add_mod_right,Nat.mod_eq_of_lt (show L.p-1-Nat.log 2 y<radix P n by omega),
      Nat.mod_eq_of_lt (show L.p-2-Nat.log 2 y<radix P n by omega),
      Nat.mod_eq_of_lt (show L.e+6*L.p-1+(L.p-2-Nat.log 2 y)<radix P n by omega)]
  refine ⟨_,by unfold Layout.budget; omega,z,.seq ew ez,⟨?_,?_⟩,?_,?_⟩
  · intro l h
    simp only [z,writeOne,calculate,Prim.eval,Data.write,Data.store,if_false,show l≠5 by omega,kw.reg l h]
  · intro i hi
    rw [write,if_neg (by omega),kw.mem _ hi]
  · intro i hi
    rw [write,if_neg (by simp only [Slot.addr]; omega),zw _ hi]
  · intro i hi
    rw [DivNewton.start,onehot,write, rw' i hi]
    simp [Slot.addr]

end XYSort.RAM.DV
end

-- Solutions.DivMachine
section
namespace XYSort.RAM.DV
open MS
theorem divide_det (K : ℕ) : ClockDeterministic (divide K) := by
  have r := iterate_det K
  have t := finish_det K
  unfold ClockDeterministic at *
  rw [divide,Cmd.clockDeterministic,Cmd.clockDeterministic,Cmd.clockDeterministic,r,t]
  rfl

theorem div_cost {L : Layout} {r : ℕ} (f : Fits L r) :
    14+(L.budget+((3*L.budget+3)*(2+L.K*L.d)+2+(7*L.budget+2))) ≤
      divCost L.K L.d := by
  let D := (L.d+1)*(2*L.K)^L.d
  let B := (100*L.K*L.K+1300)*D
  have dp : L.p≤D := (Nat.pow_le_pow_left (show L.K≤2*L.K by omega) L.d).trans
    (Nat.le_mul_of_pos_left _ (by omega))
  have pos := f.pos.trans_le dp
  have budget : L.budget+20 ≤ B := by
    unfold Layout.budget Layout.work B D at *
    rw [Nat.mul_assoc,Nat.add_mul _ 1000,Nat.add_mul _ 1300]
    omega
  calc
    _ ≤ B*(20+3*(L.K*L.d)) := by
      rw [Nat.mul_add (3*L.budget+3),Nat.mul_add B,← Nat.mul_assoc B]
      have := Nat.mul_le_mul_right (L.K*L.d) (show 3*L.budget+3 ≤ B*3 by omega)
      omega
    _ ≤ B*((20+3*L.K)*(L.d+1)) := Nat.mul_le_mul_left _ (by
      rw [Nat.add_mul,Nat.mul_add (3*L.K),Nat.mul_assoc 3]
      omega)
    _ = _ := by unfold B D divCost; ring

theorem divide_ready {L : Layout} {n u x y : ℕ}
    (P : Program) (X Y : Fin n → ℝ) (tape : ℕ → Fin (radix P n)) (s : Data)
    (f : Fits L (radix P n)) (h : Input L n s)
    (hy : 0<y) (xf : x<2^u) (yf : y<2^u) (hp : 2*u+5≤L.p)
    (vx : Bits s L.p L.b x) (vy : Bits s L.p L.c y) :
    ∃ t ≤ divCost L.K L.d, ∃ z, Exec P X Y tape (divide L.K) s t z ∧ Stable s z 63 ∧
      Frame s z L.e (L.stop-L.e) ∧ Ready L n z ∧ Bits z L.p L.e (x/y) ∧ Bits z L.p (L.e+L.p) (x%y) := by
  obtain ⟨w,ew,rw',sw,mw,cur,last⟩ := init_correct P X Y tape s f h
  have xw : Has L w .x x := fun j hj => by rw [mw]; exact vx j hj
  have yw : Has L w .y y := fun j hj => by rw [mw]; exact vy j hj
  let τ := dropTape tape 14
  obtain ⟨t,ht,v,ev,kv,zv,rv⟩ := seed_correct P X Y τ w f rw' hy yf hp yw
  let σ := dropTape τ t
  have cap := f.cap
  have kd := f.kd
  obtain ⟨l,hl,b,eb,rb,sb,mb,zb,rr⟩ := iterate_correct P X Y σ v f (rw'.move kv.reg)
    hy yf hp (yw.input kv f.by') zv rv ((kv.reg _ (by decide)).trans cur)
    ((kv.reg _ (by decide)).trans last) (by omega)
  have xb : Has L b .x x := Bits.move (xw.input kv f.bx) mb (.inl f.bx)
  have yb : Has L b .y y := Bits.move (yw.input kv f.by') mb (.inl f.by')
  obtain ⟨m,hm,z,ez,kz,quot,remain⟩ := finish_correct P X Y (dropTape σ l) b f rb
    hy xf yf hp xb yb zb rr
  refine ⟨14+(t+(l+m)),(le_trans (by omega) (div_cost f)),z,
    .seq ew (.seq ev (.seq eb ez)),?_,?_,rb.move kz.reg,quot,remain⟩
  · intro i hi
    exact (kz.reg _ (by omega)).trans ((sb _ hi).trans ((kv.reg _ (by omega)).trans (sw _ hi)))
  · intro i hi
    rw [kz.mem _ hi,mb _ hi,kv.mem _ hi,mw]

end XYSort.RAM.DV
end

-- Solutions.DivNumerator
section
namespace XYSort.RAM.DV
open MS
variable {L : Layout} {n b p a : ℕ}
  (P : Program) (X Y : Fin n → ℝ) (tape : ℕ → Fin (radix P n)) (s : Data)
theorem wipe_correct (r : ℕ) (h : Base n s) (hr : s.reg r=a) (hp : s.reg 51=p)
    (fit : a+p<radix P n) :
    ∃ z, Exec P X Y tape (wipe r) s (2+(5*p+3)) z ∧ Stable s z 47 ∧
      Frame s z a p ∧ Bits z p a 0 := by
  let w := calculate P X Y tape s (wipeOps r)
  have ew : Exec P X Y tape (straight (wipeOps r)) s 2 w := straight_exec P X Y _ _ _
  have sw : Stable s w 47 := by
    intro i hi
    simp only [w,wipeOps,calculate,Prim.eval,Data.write,show i≠23 by omega,show i≠29 by omega,if_false]
  have args : w.reg 23=a ∧ w.reg 29=p := by
    simp (config := {decide := true}) only [w,wipeOps,calculate,Prim.eval,Data.write,Op.eval,
      if_false,if_true,hr,hp,h.2.2,add_zero,Nat.mod_eq_of_lt (show a<radix P n by omega),
      Nat.mod_eq_of_lt (show p<radix P n by omega),and_self]
  obtain ⟨z,ez,sz,fz,bz⟩ := FM.empty_correct P X Y (dropTape tape 2) w (FM.base_keep h sw)
    args.1 args.2 fit
  refine ⟨z,.seq ew ez,fun i hi => (sz i (by omega)).trans (sw i hi),fz,?_⟩
  intro j hj
  rw [bz _ hj,Nat.zero_div,Nat.zero_mod]

end XYSort.RAM.DV
end

-- Solutions.DivAdjust
section
namespace XYSort.RAM.DV
open MS
theorem adjust_det : ClockDeterministic adjust := by rfl

theorem adjust_correct {L : Layout} {n q : ℕ}
    (P : Program) (X Y : Fin n → ℝ) (tape : ℕ → Fin (radix P n)) (s : Data)
    (f : Fits L (radix P n)) (h : Ready L n s)
    (hq : q+1<2^L.p) (vq : Bits s L.p L.e q) :
    ∃ t ≤ 3*L.budget, ∃ z, Exec P X Y tape adjust s t z ∧
      Keep L s z ∧ Bits z L.p (L.e+1) ((q+1)/2) := by
  have pf := f.pos
  have cap := f.cap
  have mm := f.mem
  have tab := f.tab
  have st : L.m≤L.stop := Nat.le_add_right _ _
  have r₅₆ : s.reg 56=L.e+2*L.p := h.slot .zeros
  obtain ⟨w,ew,sw,fw,bw⟩ := wipe_correct P X Y tape s 56 h.base r₅₆ h.p (by omega)
  have wq : Has L w .q q := vq.move fw (.inl (by omega))
  have kw : Keep L s w := ⟨sw,fun i hi => fw _ (by omega)⟩
  have wz : Has L w .zeros 0 := bw
  have zz : 0<2^L.p := by positivity
  let τ := dropTape tape (2+(5*L.p+3))
  obtain ⟨t,ht,v,ev,kv,fv,neg,_⟩ := minus_correct P X Y τ w .zeros .q .q f
    (h.move sw) le_rfl (by simp only [Slot.addr]; omega) (.inl le_rfl)
    zz (show q<2^L.p by omega) (le_rfl : 1≤1) wz wq
  have raw : diff L.p 0 q 1 = 2^L.p-(q+1) := by
    unfold diff
    rw [Nat.zero_add,Nat.mod_eq_of_lt (by omega)]
  rw [raw] at neg
  have vz := wz.move f fv (by simp only [Slot.addr,Apart]; omega)
  let σ := dropTape τ t
  obtain ⟨u,hu,a,ea,ka,_,plus,_⟩ := minus_correct P X Y σ v .zeros .q .q f
    (h.move (kw.trans kv).reg) le_rfl (by simp only [Slot.addr]; omega) (.inl le_rfl)
    zz (show 2^L.p-(q+1)<2^L.p by omega) (by decide : 0≤1) vz neg
  have flip : diff L.p 0 (2^L.p-(q+1)) 0 = q+1 := by
    unfold diff
    rw [Nat.zero_add,Nat.add_zero,Nat.sub_sub_self hq.le,Nat.mod_eq_of_lt hq]
  rw [flip] at plus
  have k := kw.trans (kv.trans ka)
  have ha := h.move k.reg
  have a54 : a.reg 54=L.e := ha.slot .q
  let η := dropTape σ u
  let z := calculate P X Y η a highZero
  have ez : Exec P X Y η (straight highZero) a 2 z := straight_exec P X Y _ _ _
  have write (i : ℕ) : z.mem i=if i=L.e+L.p then 0 else a.mem i := by
    simp (config := {decide := true}) only [z,highZero,calculate,Prim.eval,Data.store,
      Data.write,Op.eval,if_true,if_false,a54,ha.p,ha.base.2.2,
      Nat.mod_eq_of_lt (show L.e+L.p<radix P n by omega)]
  refine ⟨_,by unfold Layout.budget at *; omega,z,.seq ew (.seq ev (.seq ea ez)),⟨?_,?_⟩,?_⟩
  · intro i hi
    simp only [z,highZero,calculate,Prim.eval,Data.store,Data.write,if_false,show i≠2 by omega,
      k.reg i hi]
  · intro i hi
    rw [write,if_neg (by omega),k.mem _ hi]
  · intro i hi
    rw [write,Nat.div_div_eq_div_mul,← pow_succ',show L.e+1+i=L.e+(i+1) by omega]
    split
    next eq => rw [show i+1=L.p by omega,Nat.div_eq_of_lt hq,Nat.zero_mod]
    next ne => exact plus _ (by omega)

end XYSort.RAM.DV
end

-- Solutions.SignedBits
section
namespace XYSort.RAM.FP
open DV MS Projection
variable {p t a c : ℕ} {s z : Data} {x y : ℤ}
theorem cast_res (p : ℕ) (x : ℤ) : (res p x : ℤ) = x % 2^p :=
  Int.toNat_of_nonneg (Int.emod_nonneg _ (by positivity))

theorem res_lt (p : ℕ) (x : ℤ) : res p x < 2^p := by
  have h : (res p x : ℤ) < 2^p := by rw [cast_res]; exact Int.emod_lt_of_pos _ (by positivity)
  exact_mod_cast h

theorem res_cast (p x : ℕ) : res p (x : ℤ) = x % 2^p := by
  apply Int.ofNat_inj.mp
  rw [cast_res,Int.natCast_mod, Nat.cast_pow,Nat.cast_ofNat]

theorem res_eq (h : x ≡ y [ZMOD (2:ℤ)^p]) : res p x = res p y := by
  simp only [res,h.eq]

theorem res_mod (p : ℕ) (x : ℤ) : (res p x : ℤ) ≡ x [ZMOD (2:ℤ)^p] := by
  rw [cast_res]
  exact Int.emod_emod _ _

theorem code_move (h : Code s p a x) {d l : ℕ} (fr : Frame s z d l) (sep : Apart a p d l) :
    Code z p a x := Bits.move h fr sep

theorem res_sum (p : ℕ) (x y : ℤ) (c : ℕ) :
    res p (x+y+c) = (res p x+res p y+c)%2^p := by
  rw [←res_cast, Nat.cast_add,Nat.cast_add]
  exact res_eq (((res_mod p x).add (res_mod p y)).add (Int.ModEq.refl _)).symm

theorem res_diff (p : ℕ) (x y : ℤ) (hc : c≤1) :
    res p (x-y-c) = diff p (res p x) (res p y) c := by
  have hy := res_lt p y
  unfold diff
  rw [←res_cast, Nat.cast_sub (by omega : res p y+c ≤ res p x+2^p),Nat.cast_add,
    Nat.cast_add,Nat.cast_pow,Nat.cast_ofNat]
  have key : (2:ℤ)^p ≡ 0 [ZMOD (2:ℤ)^p] := by simp [Int.ModEq]
  have h := ((res_mod p x).add key).sub ((res_mod p y).add (Int.ModEq.refl (↑c : ℤ)))
  rw [add_zero,←sub_sub x y] at h
  exact res_eq h.symm

theorem div_mod (x : ℤ) (k p : ℕ) :
    (x/2^k) ≡ (res (k+p) x : ℤ)/2^k [ZMOD (2:ℤ)^p] := by
  let a : ℤ := 2^k
  let b : ℤ := 2^p
  have ha : a ≠ 0 := by unfold a; positivity
  rw [cast_res,pow_add]
  have split : x / a = x%(a*b) / a + b*(x/(a*b)) := by
    conv_lhs => rw [←Int.emod_add_mul_ediv x (a*b)]
    rw [mul_assoc a b,Int.add_mul_ediv_left _ _ ha]
  change x / a ≡ _ [ZMOD b]
  rw [split]
  exact Int.add_mul_emod_self_left _ _ _

theorem res_shift (x : ℤ) (k p : ℕ) :
    res (k+p) x / 2^k = res p (x/2^k) := by
  have b := res_lt (k+p) x
  rw [pow_add,mul_comm] at b
  have h := (Nat.div_lt_iff_lt_mul (by positivity : 0<2^k)).mpr b
  rw [res_eq (div_mod x k p),show (2:ℤ)^k = ↑((2:ℕ)^k) by simp,←Int.natCast_ediv,res_cast,Nat.mod_eq_of_lt h]

theorem res_prefix (x : ℤ) {p q : ℕ} (lower : p ≤ q) :
    res q x % 2^p = res p x := by
  rw [←res_cast]
  exact res_eq (Int.ModEq.of_dvd (pow_dvd_pow 2 lower) (res_mod q x))

theorem Code.low {q : ℕ} (h : Code s q a x) (hp : p ≤ q) : Code s p a x := by
  intro j hj
  have b := h j (hj.trans_le hp)
  change s.mem (a+j) = _
  rw [b,←res_prefix x hp]
  have ht : 2^j*2 ∣ 2^p := by rw [←pow_succ]; exact pow_dvd_pow _ hj
  have eq (u : ℕ) : (u % 2^p) / 2^j % 2 = u / 2^j % 2 := by
    rw [←Nat.mod_mul_right_div_self,←Nat.mod_mul_right_div_self,Nat.mod_mod_of_dvd _ ht]
  exact (eq _).symm

end XYSort.RAM.FP
end

-- Solutions.PivotTab
section
namespace XYSort.RAM.PJ
open XYSort.Signed MS Pivot.Project
variable {n : ℕ} {s z : Data} {k : ℕ}
theorem base_keep (base : Base n s) (st : Stable s z k) : Base n z :=
  ⟨(st _ (by omega)).trans base.1,(st _ (by omega)).trans base.2.1,(st _ (by omega)).trans base.2.2⟩

theorem dec {m B : ℕ} (hm : 0<m) (fit : m<B) : (m+B-1)%B=m-1 := by
  rw [show m+B-1=m-1+B by omega,Nat.add_mod_right,Nat.mod_eq_of_lt (by omega)]

theorem tabulate_run {m a len dst : ℕ} (U : Program) (X Y : Fin n → ℝ)
    (tape : ℕ → Fin (radix U n)) (s : Data) (body : Cmd) (c : ℕ) (out : Fin m → ℕ)
    (hl : 21<len) (hd : 21<dst) (base : Base n s) (pos : 0<m) (fit : a+m<radix U n)
    (rl : s.reg len=m) (rd : s.reg dst=a)
    (gen : ∀ (i : Fin m) (w : Data) (τ : ℕ → Fin (radix U n)),
      w.reg 2=i.val → Stable s w 21 → Frame s w a i.val →
      ∃ v, Exec U X Y τ body w c v ∧ v.mem=w.mem ∧ Stable w v 21 ∧
        v.reg 2=i.val ∧ v.reg 3=w.reg 3 ∧ v.reg 4=out i) :
    ∃ z, Exec U X Y tape (tabulate len dst body) s (tabTime m c) z ∧ Stable s z 21 ∧
      Frame s z a m ∧ ∀ i : Fin m, z.mem (a+i.val)=out i := by
  let u := calculate U X Y tape s (tabInit len)
  have eu : Exec U X Y tape (straight (tabInit len)) s 2 u := straight_exec U X Y _ _ _
  have su : Stable s u 21 := by
    intro j hj
    simp only [u,tabInit,calculate,Prim.eval,Data.write,if_false,show j≠2 by omega,show j≠3 by omega]
  have u2 : u.reg 2=0 := by simp [u,tabInit,calculate,Prim.eval,Data.write]
  have u3 : u.reg 3=0+m-1 := by
    simp (config := {decide:=true}) only [u,tabInit,calculate,Prim.eval,Data.write,Op.eval,
      if_true,if_false,show len≠2 by omega,rl,base.2.1,dec pos (by omega : m<radix U n),zero_add]
  let I (i : ℕ) (w : Data) := Stable s w 21 ∧ Frame s w a i ∧
    ∀ j : Fin m, j.val < i → w.mem (a+j.val)=out j
  have init : I 0 u := ⟨su,fun _ _ => rfl,fun _ hj => absurd hj (Nat.not_lt_zero _)⟩
  have step (i : ℕ) (hi : i<m) (w : Data) (τ : ℕ → Fin (radix U n))
      (cur : w.reg 2=0+i) (stop : w.reg 3=0+m-1) (one : w.reg 1=1) (inv : I i w) :
      ∃ z, Exec U X Y τ (.seq body (straight (tabWrite dst))) w (c+2) z ∧
        z.reg 2=0+i ∧ z.reg 3=0+m-1 ∧ z.reg 1=1 ∧
        I (i+1) (z.write (radix U n) 2 (0+i+1)) := by
    obtain ⟨sw,fw,done⟩ := inv
    obtain ⟨v,ev,mv,sv,v2,v3,v4⟩ := gen ⟨i,hi⟩ w τ (cur.trans (Nat.zero_add _)) sw fw
    let z := calculate U X Y (dropTape τ c) v (tabWrite dst)
    have ez : Exec U X Y (dropTape τ c) (straight (tabWrite dst)) v 2 z := straight_exec U X Y _ _ _
    have stay (j : ℕ) (hj : j≠5) : z.reg j=v.reg j := by
      simp only [z,tabWrite,calculate,Prim.eval,Data.write,Data.store,if_neg hj]
    have vd := (sv dst (by omega)).trans ((sw dst (by omega)).trans rd)
    have mz (j : ℕ) : z.mem j=if j=a+i then out ⟨i,hi⟩ else w.mem j := by
      simp (config := {decide:=true}) only [z,tabWrite,calculate,Prim.eval,Data.write,Data.store,
        Op.eval,if_true,if_false,v2,v4,vd,mv,Nat.mod_eq_of_lt (show a+i<radix U n by omega)]
    refine ⟨z,.seq ev ez,(stay _ (by decide)).trans (v2.trans (Nat.zero_add i).symm),
      (stay _ (by decide)).trans (v3.trans stop),
      (stay _ (by decide)).trans ((sv _ (by decide)).trans one),?_,?_,?_⟩
    · intro j hj
      exact (show (z.write (radix U n) 2 (0+i+1)).reg j=z.reg j from if_neg (by omega)).trans
        ((stay j (by omega)).trans ((sv j hj).trans (sw j hj)))
    · intro j hj
      change z.mem j=_
      rw [mz,if_neg (by omega),fw _ (by omega)]
    · intro j hj
      change z.mem (a+j.val)=_
      rw [mz]
      split
      next eq => rw [show j=⟨i,hi⟩ from Fin.ext (by change j.val=i; omega)]
      next ne => exact done j (by omega)
  obtain ⟨z,ez,_,_,_,sz,fz,res⟩ := exec_range (base:=0) (m:=m) (cur:=2) (last:=3) (one:=1)
    U X Y (dropTape tape 2) u _ I (c+2) (by decide) (by decide) (by omega) (by omega)
    u2 u3 base.2.1 init step
  exact ⟨z,.seq eu ez,sz,fz,fun i => res i i.isLt⟩

end XYSort.RAM.PJ
end

-- Solutions.PivotLayout
section
namespace XYSort.RAM.PJ
open XYSort.Signed MS Pivot.Project
variable {n q M N p k i : ℕ} {s z w : Data}
theorem stable_trans (h : Stable s z k) (g : Stable z w i) {j : ℕ}
    (hk : k≤j) (hi : i≤j) : Stable s w j :=
  fun l hl => (g l (by omega)).trans (h l (by omega))

end XYSort.RAM.PJ
end

-- Solutions.CutLoop
section
namespace XYSort.RAM.Cut
open MS Finset
variable {n M N stop m : ℕ} {s z : Data}
theorem dec {i R : ℕ} (h : i<R) : (1+i+R-1)%R=i := by
  rw [show 1+i+R-1=i+R by omega,Nat.add_mod_right,Nat.mod_eq_of_lt h]

end XYSort.RAM.Cut
end

-- Solutions.PivotTime
section
namespace XYSort.RAM.PCols
open Finset BlockDraw
open scoped Classical
variable {n M k : ℕ}
namespace Model
variable (D : Model n M k)
theorem off_eq : D.total=∑ i : Fin D.F.ℓ with D.live (D.id i), D.draws i := by
  simp [total,off]

theorem bound (b : Bounds n D.F) : D.total≤n^2 := by
  rw [D.off_eq]
  exact (sum_le_sum_of_subset (filter_subset _ _)).trans (b.fits.trans (Nat.sub_le _ _))

end Model
end XYSort.RAM.PCols
end

-- Solutions.BinTransfer
section
namespace XYSort.Cross
open Finset Signed
variable {n M K : ℕ} {P Q : Fin M → IndexPair n}
    {D : HeavyData n M K} {X : RoundTape n}
    {good G G' J : Finset (Fin M)} {Φ : Input n → MixedCoord n M K → ℤ}
theorem System.transfer (s : System P Q D X good G Φ) (sub : G ⊆ G')
    (size : G'.card ≤ 12*n) (hn : 16≤n) (hs : sourceLimit n ≤ 2*n) :
    System P Q D X good G' Φ := by
  have gap (x) (j) (h : j ∉ G') := s.gapSupport x j (fun he => h (sub he))
  refine ⟨s.loss,size,s.formulaMass,s.inputCount,?_,s.inputSupport,gap,?_,?_,?_⟩
  · have h₁ := Nat.pow_le_pow_right (show 0<n by omega) (by decide : 2≤50)
    have h₂ : 16*n ≤ n^2 := by rw [sq]; exact Nat.mul_le_mul_right _ hn
    rw [Fintype.card_coe]
    have := s.inputCount
    omega
  · intro i hi
    rw [compact_mass P Q Φ _ G' i s.inputSupport gap,←compact_mass P Q Φ _ G i s.inputSupport s.gapSupport]
    exact s.mass i hi
  · intro i hi j hj
    by_cases h : j.val ∈ G
    · exact s.causal i hi ⟨j.val,h⟩ hj
    · simp [compactGaps,row,fun x => s.gapSupport x j.val h] at hj
  · intro i hi a
    rw [compact_identity P Q Φ _ G' i s.inputSupport gap,
      ←compact_identity P Q Φ _ G i s.inputSupport s.gapSupport]
    exact s.identity i hi a

theorem System.addPivots (s : System P Q D X good G Φ) (old : G.card ≤ 10*n)
    (pivots : J.card ≤ 2*n) (hn : 16≤n) (hs : sourceLimit n ≤ 2*n) :
    System P Q D X good (G ∪ J) Φ :=
  s.transfer subset_union_left ((card_union_le _ _).trans (by omega)) hn hs

end XYSort.Cross
end

-- Solutions.ColNames
section
namespace XYSort.RAM.Cut.Columns
open MS Finset Blocks Events
open scoped Classical
variable {M n R : ℕ} {F J : Finset (Fin M)} {δ : Fin M → ℝ} {s : Data}
    (L : Bins.Layout (Bins.enumTimes F) δ)
    (rep : ∀ b, ℕ → Fin (L.sizes b) → Fin (L.sizes b))
variable (sub : J⊆F)
theorem pidx_time (j : J) : Bins.enumTimes F (pidx sub j)=j.val :=
  (indexed sub j).choose_spec

end XYSort.RAM.Cut.Columns
end

-- Solutions.ColOrder
section
namespace XYSort.RAM.Cut.Columns
open MS Finset Blocks Events
open scoped Classical
variable {M n : ℕ} {F J : Finset (Fin M)} {δ : Fin M → ℝ} {s : Data}
    {L : Bins.Layout (Bins.enumTimes F) δ}
    {rep : ∀ b, ℕ → Fin (L.sizes b) → Fin (L.sizes b)}
    {α : Fin M → Fin M → ℚ} {w : J → ℕ} {r : ℕ}
local notation "B" => (Bins.plan L α w rep r)
local notation "C" => (Plan.cuts B (Hpar n))
local notation "E" => (event L rep J C)
local notation "Cols" => (allCols L rep J C)
theorem Numbered.pivot {sub : J⊆F} {e : Order (Bins.plan L α w rep r) n} (h : Numbered n s L sub e) (b : ℕ) (j : J)
    (x : (B).cols (Hpar n) digitRounds b) (hx : x.val=Sum.inl j) :
    s.mem (pivotAddress n (pidx sub j).val)=(e b x).val+1 := by
  have a := h b x
  have eq : name L sub x.val=(pidx sub j,0) := congrArg (name L sub) hx
  rw [eq] at a
  exact a

end XYSort.RAM.Cut.Columns
end

-- Solutions.ColPhysical
section
namespace XYSort.RAM.Cut.Columns
open Blocks MS Finset Filter
variable {M k : ℕ} {G : Type} {good : Finset (Fin M)}
    (n : ℕ) (A : Plan M G) (c : Fin M → G → ℤ)
    (R : RowPartition (A.kept n (Hpar n) good) (A.block (Hpar n)) k)
    (e : Order A n)
theorem physical_eq (i : Fin k) (j : Fin (R.m i)) (x : Fin (A.cols (Hpar n) digitRounds (R.id i)).card) :
    (physical n A c R e).F i j x =
    A.coeff (Hpar n) digitRounds c (R.row i j) ((e (R.id i)).symm x).val := by
  let a := A.index (Hpar n) digitRounds (R.id i)
  change A.coeff _ _ c _ (a.symm (a ((e (R.id i)).symm x))).val=_
  rw [Equiv.symm_apply_apply]

end XYSort.RAM.Cut.Columns
end

-- Solutions.PColData
section
namespace XYSort.RAM.PCols
open MS BlockDraw Finset Cut
variable {n M k R : ℕ} {D : Model n M k} {s z : Data}
structure Space (D : Model n M k) (R : ℕ) : Prop where
  hn : 5000≤n
  rows : M≤n^2
  pivots : k≤n^2
  small : 5000*n^2≤n^4
  high : 100*n^4≤n^5
  rad : 500*n^5<R
  bounds : Bounds n D.F
  ids : ∀ i, D.id i<n^2
  bin : ∀ j, D.bin j<n^2
  block : ∀ j, D.block j<n^2
  rank : ∀ j, D.rank j<n^2
  column : ∀ j, D.column j+1<R

theorem Space.top (sp : Space D R) : n^2+1<n^4 := by
  have := sp.small
  have : 0<n^2 := Nat.pow_pos (by have := sp.hn;omega)
  omega

end XYSort.RAM.PCols
end

-- Solutions.PColModel
section
namespace XYSort.RAM.PCols
open Finset BlockDraw Cut Cut.Columns Blocks
open scoped Classical
variable {n M k q : ℕ} {G : Type} {good : Finset (Fin M)}
    {A : Plan M G} {c : Fin M → G → ℤ}
    {R : RowPartition (A.kept n (Hpar n) good) (A.block (Hpar n)) k}
    {e : Order A n} {y : (physical n A c R e).Tape n}
    {rank : A.P → ℕ}
local notation "D" => (model n A c R e y rank)
theorem model_columns (i : Fin k) (j : Fin A.P.card) (same : (D).block j=R.id i) :
    ∃ x : Fin ((D).F.q i), x.val=(D).column j ∧
      ((e (R.id i)).symm x).val=Sum.inl (A.P.orderIsoOfFin rfl j) := by
  suffices ∀ b, (D).block j=b → ∃ x : Fin (A.cols (Hpar n) digitRounds b).card,
      x.val=(D).column j ∧ ((e b).symm x).val=Sum.inl (A.P.orderIsoOfFin rfl j) from this _ same
  rintro _ rfl
  let a := pkey n A (A.P.orderIsoOfFin rfl j)
  refine ⟨e _ a,rfl,?_⟩
  erw [Equiv.symm_apply_apply]
  rfl

end XYSort.RAM.PCols
end

-- Solutions.SignedAdd
section
namespace XYSort.RAM.FP
open MS DV
private theorem safe_sub {r a b : ℕ} (h : b≤a) (hi : a<r) :
    (a+r-b)%r=a-b := by
  rw [show a+r-b=a-b+r by omega,Nat.add_mod_right,Nat.mod_eq_of_lt (by omega)]

variable {n p a b e x y c : ℕ}
def sumBits (p x y c : ℕ) := (x+y+c)%2^p

def carry (p x y c : ℕ) := (x+y+c)/2^p

def CarryAt (p x y c j k : ℕ) :=
  k≤1 ∧ x/2^j + y/2^j + k = sumBits p x y c/2^j + 2^(p-j)*carry p x y c

theorem carry_next {j k : ℕ} (hj : j<p) (h : CarryAt p x y c j k) :
    let t := x/2^j%2+y/2^j%2+k
    t%2=sumBits p x y c/2^j%2 ∧ CarryAt p x y c (j+1) (t/2) := by
  obtain ⟨hk,h⟩ := h
  rw [show p-j=p-(j+1)+1 by omega,pow_succ,Nat.mul_comm _ 2,Nat.mul_assoc] at h
  dsimp only [CarryAt]
  rw [pow_succ,← Nat.div_div_eq_div_mul,← Nat.div_div_eq_div_mul,← Nat.div_div_eq_div_mul]
  omega

theorem carry_last {k : ℕ} (hx : x<2^p) (hy : y<2^p) (h : CarryAt p x y c p k) :
    k=carry p x y c := by
  have hd : sumBits p x y c < 2^p := Nat.mod_lt _ (by positivity)
  simpa [Nat.div_eq_of_lt hx,Nat.div_eq_of_lt hy,Nat.div_eq_of_lt hd] using h.2

set_option maxHeartbeats 800000 in
theorem addition_correct (P : Program) (X Y : Fin n → ℝ)
    (tape : ℕ → Fin (radix P n)) (s : Data)
    (hp : 0<p) (big : 3<radix P n)
    (ha : a+p < radix P n) (hb : b+p < radix P n) (he : e+p < radix P n)
    (base : Base n s) (rp : s.reg 35=p) (rc : s.reg 37=c)
    (ra : s.reg 39=a) (rb : s.reg 45=b) (re : s.reg 46=e)
    (sep₁ : e≤a ∨ a+p≤e) (sep₂ : e≤b ∨ b+p≤e)
    (hx : x<2^p) (hy : y<2^p) (hc : c≤1) (vx : Bits s p a x) (vy : Bits s p b y) :
    ∃ z, Exec P X Y tape addition s (3+((10+3)*p+2)) z ∧ Stable s z 47 ∧
      Frame s z e p ∧ Bits z p e (sumBits p x y c) ∧ z.reg 37=carry p x y c ∧
      z.reg 35=p ∧ z.reg 36=s.reg 36 ∧ z.reg 46=e := by
  let I := fun (j : ℕ) (w : Data) =>
    (∀ l, l<2 ∨ 6<l ∧ l≠37 → w.reg l=s.reg l) ∧ w.reg 4=2 ∧
    Frame s w e j ∧ Bits w j e (sumBits p x y c) ∧ CarryAt p x y c j (w.reg 37)
  let z₀ := calculate P X Y tape s addInit
  have ez₀ : Exec P X Y tape (straight addInit) s 3 z₀ := straight_exec P X Y addInit tape s
  have sz₀ (l : ℕ) (h : l<2 ∨ 4<l) : z₀.reg l=s.reg l := by
    simp only [z₀,addInit,calculate,Prim.eval,Data.write,if_false,
      show l≠2 by omega,show l≠3 by omega,show l≠4 by omega]
  have z₀2 : z₀.reg 2=0 := by simp [z₀,addInit,calculate,Prim.eval,Data.write]
  have z₀3 : z₀.reg 3=0+p-1 := by
    simp (config := {decide := true}) only [z₀,addInit,calculate,Prim.eval,Data.write,Op.eval,
      if_true,if_false,rp,base.2.1,safe_sub hp (show p<radix P n by omega),zero_add]
  have start : I 0 z₀ := by
    refine ⟨fun l h => sz₀ l (by omega),Nat.mod_eq_of_lt (show 2<radix P n by omega),
      fun _ _ => rfl,fun _ h => absurd h (Nat.not_lt_zero _),?_⟩
    rw [sz₀ _ (by decide),rc]
    simpa [CarryAt,hc,sumBits,carry] using (Nat.mod_add_div (x+y+c) (2^p)).symm
  have step (j : ℕ) (hj : j<p) (w : Data) (τ : ℕ → Fin (radix P n))
      (cur : w.reg 2=0+j) (stop : w.reg 3=0+p-1) (unit : w.reg 1=1) (inv : I j w) :
      ∃ v, Exec P X Y τ (straight addOps) w 10 v ∧ v.reg 2=0+j ∧ v.reg 3=0+p-1 ∧
        v.reg 1=1 ∧ I (j+1) (v.write (radix P n) 2 (0+j+1)) := by
    obtain ⟨sw,w4,fw,bw,cw⟩ := inv
    let v := calculate P X Y τ w addOps
    have ev : Exec P X Y τ (straight addOps) w 10 v := straight_exec P X Y addOps τ w
    have sv (l : ℕ) (h : l≠5 ∧ l≠6 ∧ l≠37) : v.reg l=w.reg l := by
      simp only [v,addOps,calculate,Prim.eval,Data.write,Data.store,if_false,h.1,h.2.1,h.2.2]
    have w39 := (sw 39 (by decide)).trans ra
    have w45 := (sw 45 (by decide)).trans rb
    have w46 := (sw 46 (by decide)).trans re
    have w2 := cur.trans (zero_add j)
    have mx := (fw (a+j) (by omega)).trans (vx j hj)
    have my := (fw (b+j) (by omega)).trans (vy j hj)
    let t := x/2^j%2+y/2^j%2+w.reg 37
    have hc' := cw.1
    have t₂ : t≤3 := by unfold t; omega
    have vals : v.reg 37=t/2 ∧
        ∀ l, v.mem l=if l=e+j then t%2 else w.mem l := by
      unfold t at t₂ ⊢
      simp (config := {decide := true}) only [v,addOps,calculate,Prim.eval,Data.write,Data.store,
        Op.eval,if_true,if_false,w2,w4,w39,w45,w46,mx,my,
        Nat.mod_eq_of_lt (show a+j<radix P n by omega),
        Nat.mod_eq_of_lt (show b+j<radix P n by omega),
        Nat.mod_eq_of_lt (show e+j<radix P n by omega),
        Nat.mod_eq_of_lt (show x/2^j%2<radix P n by omega),
        Nat.mod_eq_of_lt (show y/2^j%2<radix P n by omega),
        Nat.mod_eq_of_lt (show x/2^j%2+y/2^j%2<radix P n by omega),
        Nat.mod_eq_of_lt (show x/2^j%2+y/2^j%2+w.reg 37<radix P n by omega),
        Nat.mod_eq_of_lt (show (x/2^j%2+y/2^j%2+w.reg 37)/2<radix P n by omega),
        Nat.mod_eq_of_lt (show (x/2^j%2+y/2^j%2+w.reg 37)%2<radix P n by omega),
        forall_const,and_self]
    have more := carry_next hj cw
    refine ⟨v,ev,(sv _ (by decide)).trans cur,(sv _ (by decide)).trans stop,
      (sv _ (by decide)).trans unit,?_,(sv _ (by decide)).trans w4,?_,?_,?_⟩
    · intro l hl
      exact (show (v.write (radix P n) 2 (0+j+1)).reg l=v.reg l from if_neg (by omega)).trans
        ((sv _ (by omega)).trans (sw _ hl))
    · intro l hl
      change v.mem l = _
      rw [vals.2,if_neg (by omega),fw _ (by omega)]
    · intro l hl
      change v.mem (e+l) = _
      rw [vals.2]
      split
      next eq => rw [show l=j by omega]; exact more.1
      next ne => exact bw _ (by omega)
    · change CarryAt p x y c (j+1) (v.reg 37)
      rw [vals.1]
      exact more.2
  obtain ⟨z,ez,_,_,_,sz,_,fz,bz,cz⟩ :=
    exec_range (base:=0) (m:=p) (cur:=2) (last:=3) (one:=1) P X Y (dropTape tape 3)
      z₀ (straight addOps) I 10 (by decide) (by decide) (by omega) (by omega)
      z₀2 z₀3 ((sz₀ 1 (by decide)).trans base.2.1) start step
  exact ⟨z,.seq ez₀ ez,fun i hi => sz i (by omega),fz,bz,carry_last hx hy cz,
    (sz _ (by decide)).trans rp,sz _ (by decide),(sz _ (by decide)).trans re⟩

end XYSort.RAM.FP
end

-- Solutions.SignedRound
section
namespace XYSort.RAM.FP
open DV MS Projection
variable {n p a b e c k : ℕ} {s : Data} {x y : ℤ}
theorem Code.bit {q : ℕ} (h : Code s q a x) (hk : k<q) :
    (s.mem (a+k):ℤ) = x / 2^k % 2 := by
  have m := (h.low (show k+1≤q from hk)) k (by omega)
  rw [m,res_shift]
  have b : res 1 (x/2^k)<2 := res_lt 1 _
  rw [Nat.mod_eq_of_lt b,cast_res,pow_one]

theorem Code.nat {q : ℕ} (h : Code s q a x) (hk : k<q) :
    s.mem (a+k)≤1 := by rw [h k hk]; omega

variable (P : Program) (X Y : Fin n → ℝ)
    (tape : ℕ → Fin (radix P n)) (s : Data)
theorem arith_correct (sub : Bool) (hp : 0<p) (big : 3<radix P n)
    (ha : a+p < radix P n) (hb : b+p < radix P n) (he : e+p < radix P n)
    (base : Base n s) (rp : s.reg 35=p)
    (ra : s.reg 39=a) (rb : s.reg 45=b) (re : s.reg 46=e)
    (sep₁ : e≤a ∨ a+p≤e) (sep₂ : e≤b ∨ b+p≤e)
    (vx : Code s p a x) (vy : Code s p b y) :
    ∃ t ≤ 15*p+6, ∃ z, Exec P X Y tape (arith sub) s t z ∧ Stable s z 47 ∧
      Frame s z e p ∧ Code z p e (if sub then x-y else x+y) := by
  let w := s.write (radix P n) 37 0
  have ew : Exec P X Y tape (.const 37 0) s 1 w := .prim _
  have sw : Stable s w 47 := by
    intro i hi; simp only [w,Data.write,if_neg (show i≠37 by omega)]
  have bw : Base n w := FM.base_keep base sw
  have cw : w.reg 37=0 := Nat.zero_mod _
  cases sub
  · obtain ⟨z,ez,sz,fz,vz,_⟩ := addition_correct P X Y (dropTape tape 1) w hp big ha hb he
      bw rp cw ra rb re sep₁ sep₂ (res_lt p x) (res_lt p y) (by decide) vx vy
    refine ⟨1+(3+((10+3)*p+2)),by omega,z,.seq ew ez,
      fun i hi => (sz i hi).trans (sw i hi),fz,?_⟩
    change Bits z p e (res p (x+y))
    have eq := res_sum p x y 0
    simp only [Nat.cast_zero,add_zero] at eq
    rw [eq]; exact vz
  · obtain ⟨z,ez,sz,fz,vz,_⟩ := subtract_correct P X Y (dropTape tape 1) w hp big ha hb he
      bw rp cw ra rb re sep₁ sep₂ (res_lt p x) (res_lt p y) (by decide) vx vy
    refine ⟨1+(3+((12+3)*p+2)),by omega,z,.seq ew ez,
      fun i hi => (sz i hi).trans (sw i hi),fz,?_⟩
    change Bits z p e (res p (x-y))
    have eq := res_diff p x y (show 0≤1 by decide)
    simp only [Nat.cast_zero,sub_zero] at eq
    rw [eq]; exact vz

end XYSort.RAM.FP
end

-- Solutions.SignedExtend
section
namespace XYSort.RAM.FP
open MS DV
variable {n e p k j : ℕ} {x : ℤ} {s z : Data}
theorem high_bits (f : Fits p x) (ge : p-1≤j) :
    x / (2:ℤ)^j = if x<0 then -1 else 0 := by
  have h := pow_le_pow_right₀ (show (1:ℤ)≤2 by decide) ge
  have pos : 0<(2:ℤ)^j := by positivity
  unfold Fits at f
  have up : x / 2^j < 1 := (Int.ediv_lt_iff_lt_mul pos).mpr (by rw [one_mul]; omega)
  have lo : -1 ≤ x / 2^j := (Int.le_ediv_iff_mul_le pos).mpr (by rw [neg_one_mul]; omega)
  have sg : x / 2^j < 0 ↔ x<0 := by rw [Int.ediv_lt_iff_lt_mul pos,zero_mul]
  split <;> omega

end XYSort.RAM.FP
end

-- Solutions.PivotGramBit
section
namespace XYSort.RAM.PJ.GP
open FP
variable {p Q b l : ℕ} {x : ℤ}
def bitDigit (Q l : ℕ) (x : ℤ) := res Q x / 2^l % 2

theorem bit_eq (x : ℤ) (h : l<Q) : bitDigit Q l x=res 1 (x/2^l) := by
  rw [bitDigit,← Nat.mod_mul_right_div_self,← pow_succ,res_prefix x h]
  exact res_shift x l 1

theorem leading (x : ℤ) (h : l<Q) (low : l<b) : bitDigit Q l (2^b*x)=0 := by
  have eq : res (l+1) (2^b*x)=0 := by
    have dv : (2:ℤ)^(l+1) ∣ 2^b*x := dvd_mul_of_dvd_left (pow_dvd_pow _ low) _
    rw [res,Int.emod_eq_zero_of_dvd dv]
    rfl
  rw [bitDigit,← Nat.mod_mul_right_div_self,← pow_succ,res_prefix _ h,eq,Nat.zero_div]

theorem upper (x : ℤ) (h : l<Q) (hi : b≤l) :
    bitDigit Q l (2^b*x) = res 1 (x/2^(l-b)) := by
  have eq : (2:ℤ)^l=2^b*2^(l-b) := by rw [←pow_add,Nat.add_sub_of_le hi]
  rw [bit_eq _ h,eq,Int.mul_ediv_mul_of_pos _ _ (by positivity)]

theorem digit_pos (m j : ℕ) : res 1 (↑m / 2^j)= (m >>> j)%2 := by
  rw [show (2:ℤ)^j=↑((2:ℕ)^j) by simp,←Int.natCast_ediv,res_cast,pow_one,Nat.shiftRight_eq_div_pow]

theorem digit_neg (m j : ℕ) : res 1 (Int.negSucc m / 2^j)= ((m >>> j)+1)%2 := by
  rw [Int.negSucc_ediv m (by positivity),show (2:ℤ)^j=↑((2:ℕ)^j) by simp,
    
    Nat.shiftRight_eq_div_pow,res,pow_one]
  change (-((m:ℤ)/↑((2:ℕ)^j)+1)%2).toNat=_
  rw [←Int.natCast_ediv]
  omega

variable [NeZero p]
def signWord (u p : ℕ) := (u+u)/p

def magWord (u p : ℕ) := if 1≤signWord u p then p-1-u else u

theorem split_signed (h : 2*x.natAbs < p) :
    let u := (x : ZMod p).val
    (signWord u p=0 ∧ x=(magWord u p : ℤ)) ∨
      (signWord u p=1 ∧ x=Int.negSucc (magWord u p)) := by
  intro u
  have e : (u:ℤ)=x%p := ZMod.val_intCast _
  by_cases pos : 0≤x
  · rw [Int.emod_eq_of_lt pos (by omega)] at e
    have d : signWord u p=0 := Nat.div_eq_of_lt (by omega)
    exact .inl ⟨d,by rw [magWord,d,if_neg (by decide)];omega⟩
  · rw [←Int.add_emod_right x p,Int.emod_eq_of_lt (by omega) (by omega)] at e
    have d : signWord u p=1 := Nat.div_eq_of_lt_le (by omega) (by omega)
    exact .inr ⟨d,by rw [magWord,d,if_pos le_rfl];omega⟩

theorem decode_digit (h : 2*x.natAbs<p) (hl : l<Q) (hi : b≤l) :
    let u := (x : ZMod p).val
    ((magWord u p >>> (l-b))+signWord u p)%2=bitDigit Q l (2^b*x) := by
  intro u
  rw [upper x hl hi]
  rcases split_signed h with ⟨d,e⟩|⟨d,e⟩
  · change signWord u p=0 at d
    rw [d,add_zero,←digit_pos,e.symm]
  · change signWord u p=1 at d
    rw [d,←digit_neg,e.symm]

end XYSort.RAM.PJ.GP
end

-- Solutions.PivotGramSign
section
namespace XYSort.RAM.PJ.GP
open FP MS
variable {n p Q a c l r b : ℕ} {x : ℤ} {s z : Data}
def Steady (s z : Data) := ∀ j, j<4 ∨ j=9 ∨ 10<j → z.reg j=s.reg j

theorem Steady.trans {v : Data} (h : Steady s v) (g : Steady v z) : Steady s z :=
  fun j hj => (g j hj).trans (h j hj)

theorem Steady.st (h : Steady s z) : Stable s z 21 := fun j hj => h _ (by omega)

theorem sub_exact {m u N : ℕ} (h : u≤m) (lt : m<N) : (m+N-u)%N=m-u := by
  rw [show m+N-u=m-u+N by omega,Nat.add_mod_right,Nat.mod_eq_of_lt (by omega)]

variable [NeZero p] (U : Program) (X Y : Fin n → ℝ) (tape : ℕ → Fin (radix U n)) (s : Data)
set_option maxHeartbeats 950000 in
theorem read_run (space : 2*p+2<radix U n) (fit : a+c<radix U n) (lt : l<radix U n)
    (base : Base n s) (rp : s.reg 23=p) (rQ : s.reg 140=Q) (ra : s.reg 29=a)
    (div : s.reg 2/Q=c) (rem : s.reg 2%Q=l) (read : s.mem (a+c)=(x : ZMod p).val) :
    let t := (x : ZMod p).val
    ∃ z, Exec U X Y tape readCmd s 9 z ∧ z.mem=s.mem ∧ Steady s z ∧
      z.reg 6=l ∧ z.reg 8=magWord t p ∧ z.reg 10=signWord t p := by
  intro t
  have le : t<p := ZMod.val_lt _
  let v := calculate U X Y tape s readOps
  have ev : Exec U X Y tape (straight readOps) s 6 v := straight_exec U X Y _ _ _
  have sv : Steady s v := by
    intro j hj
    simp only [v,readOps,calculate,Prim.eval,Data.write,if_neg (show j≠6 by omega),
      if_neg (show j≠7 by omega),if_neg (show j≠10 by omega)]
  have sign : (t+t)/p<radix U n := (Nat.div_le_self _ _).trans_lt (by omega)
  have registers : v.reg 6=l ∧ v.reg 7=t ∧ v.reg 10=signWord t p := by
    change s.mem (a+c)=t at read
    simp (config:={decide:=true}) only [v,readOps,calculate,Prim.eval,Data.write,Op.eval,if_true,
      if_false,rQ,ra,div,rem,rp,read,Nat.mod_eq_of_lt lt,Nat.mod_eq_of_lt (show c<radix U n by omega),
      Nat.mod_eq_of_lt fit,Nat.mod_eq_of_lt (show t<radix U n by omega),
      Nat.mod_eq_of_lt (show t+t<radix U n by omega),Nat.mod_eq_of_lt sign,signWord,and_self]
  obtain ⟨r6,r7,r10⟩ := registers
  have one := (sv 1 (by decide)).trans base.2.1
  by_cases neg : 1≤signWord t p
  · let z := calculate U X Y (dropTape (dropTape tape 6) 1) v invertOps
    have ez : Exec U X Y (dropTape (dropTape tape 6) 1) (straight invertOps) v 2 z :=
      straight_exec U X Y _ _ _
    have sz : Steady v z := by
      intro j hj
      simp only [z,invertOps,calculate,Prim.eval,Data.write,if_neg (show j≠8 by omega)]
    refine ⟨z,.seq ev (.ifTrue (by omega) ez),rfl,sv.trans sz,r6,?_,r10⟩
    simp (config:={decide:=true}) only [z,invertOps,calculate,Prim.eval,Data.write,Op.eval,if_true,
      if_false,(sv _ (by decide)).trans rp,r7,one,magWord,if_pos neg,
      sub_exact (N:=radix U n) (show 1≤p by omega) (by omega),sub_exact (N:=radix U n) (show t≤p-1 by omega) (by omega)]
  · refine ⟨_,.seq ev (.ifFalse (by omega) (.prim (.bin 8 .add 7 9))),rfl,?_,r6,?_,r10⟩
    · intro j hj
      exact (show (v.write (radix U n) 8 (v.reg 7+v.reg 9)).reg j=v.reg j from if_neg (by omega)).trans
        (sv _ hj)
    · change (v.reg 7+v.reg 9)%radix U n=_
      rw [r7,sv _ (by decide),base.2.2,add_zero,Nat.mod_eq_of_lt (by omega),magWord,if_neg neg]

set_option maxHeartbeats 900000 in
theorem shift_run (space : 2*p+2<radix U n) (lt : l<radix U n)
    (hl : l<Q) (h : 2*x.natAbs<p) (r6 : s.reg 6=l) (r30 : s.reg 30=b)
    (r8 : s.reg 8=magWord (x : ZMod p).val p) (r10 : s.reg 10=signWord (x : ZMod p).val p) :
    ∃ z, Exec U X Y tape shiftCmd s 6 z ∧ z.mem=s.mem ∧ Steady s z ∧
      z.reg 4=bitDigit Q l (2^b*x) := by
  by_cases hi : b≤l
  · refine ⟨_,.ifTrue (by omega) (straight_exec U X Y upperOps _ _),rfl,?_,?_⟩
    · intro j hj
      simp only [upperOps,calculate,Prim.eval,Data.write,if_neg (show j≠4 by omega),
        if_neg (show j≠5 by omega),if_neg (show j≠6 by omega)]
    let t := (x : ZMod p).val
    have le : t<p := ZMod.val_lt _
    have sign : signWord t p≤1 := by rcases split_signed h with ⟨d,_⟩|⟨d,_⟩ <;> exact d.le.trans (by decide)
    have mag : magWord t p≤p := by unfold magWord;split <;> omega
    have shift := (Nat.shiftRight_le (magWord t p) (l-b)).trans mag
    have sm : (magWord t p >>> (l-b))+signWord t p<radix U n := by omega
    have fit : ((magWord t p >>> (l-b))+signWord t p)%2<radix U n := (Nat.mod_le _ _).trans_lt sm
    change s.reg 8=magWord t p at r8
    change s.reg 10=signWord t p at r10
    simp (config:={decide:=true}) only [upperOps,calculate,Prim.eval,Data.write,Op.eval,if_true,if_false,
      r6,r30,r8,r10,sub_exact hi lt,Nat.mod_eq_of_lt (shift.trans_lt (show p<radix U n by omega)),
      Nat.mod_eq_of_lt sm,Nat.mod_eq_of_lt (show 2<radix U n by omega),Nat.mod_eq_of_lt fit]
    exact decode_digit h hl hi
  · refine ⟨_,.ifFalse (by omega) (straight_exec U X Y zeros _ _),rfl,?_,?_⟩
    · intro j hj
      simp only [zeros,calculate,Prim.eval,Data.write,if_neg (show j≠4 by omega)]
    · exact (Nat.zero_mod _).trans (leading x hl (by omega)).symm

end XYSort.RAM.PJ.GP
end

-- Solutions.PivotGramEncode
section
namespace XYSort.RAM.PJ.GP
open FP MS Matrix
variable {n p Q a d b L k q : ℕ} [NeZero p]
variable (U : Program) (X Y : Fin n → ℝ) (tape : ℕ → Fin (radix U n)) (s : Data)
theorem encode_flat (f : Fin L → ℤ) (small : ∀ t, 2*(f t).natAbs<p)
    (pos : 0<L) (width : 0<Q) (space : 2*p+2<radix U n)
    (fa : a+L≤d) (fd : d+L*Q<radix U n)
    (raw : ∀ i, s.mem (a+i.val)=(f i : ZMod p).val)
    (base : Base n s) (rp : s.reg 23=p) (rQ : s.reg 140=Q)
    (rl : s.reg 27=L*Q) (rd : s.reg 28=d) (ra : s.reg 29=a) (rb : s.reg 30=b) :
    ∃ z, Exec U X Y tape encode s (encodeTime L Q) z ∧ Stable s z 21 ∧ Frame s z d (L*Q) ∧
      ∀ i : Fin L, Code z Q (d+i.val*Q) (2^b*f i) := by
  let out (t : Fin (L*Q)) :=
    bitDigit Q (finProdFinEquiv.symm t).2.val (2^b*f (finProdFinEquiv.symm t).1)
  suffices ∃ z, Exec U X Y tape encode s (encodeTime L Q) z ∧ Stable s z 21 ∧ Frame s z d (L*Q) ∧
      ∀ t : Fin (L*Q), z.mem (d+t.val)=out t by
    obtain ⟨z,ez,sz,fz,oz⟩ := this
    refine ⟨z,ez,sz,fz,fun i j hj => ?_⟩
    have e := oz (finProdFinEquiv (i,⟨j,hj⟩))
    unfold out at e
    rw [Equiv.symm_apply_apply] at e
    rw [Nat.add_assoc,Nat.mul_comm,Nat.add_comm (Q*i.val)]
    exact e
  apply tabulate_run U X Y tape s _ _ out (by decide) (by decide) base (Nat.mul_pos pos width) fd rl rd
  intro t w τ cur sw fw
  let i := (finProdFinEquiv.symm t).1
  let j := (finProdFinEquiv.symm t).2
  have div : w.reg 2/Q=i.val := by rw [cur];rfl
  have rem : w.reg 2%Q=j.val := by rw [cur];rfl
  have fk : Q<radix U n := (Nat.le_mul_of_pos_left Q pos).trans_lt ((Nat.le_add_left _ _).trans_lt fd)
  have read : w.mem (a+i.val)=(f i : ZMod p).val := (fw _ (by omega)).trans (raw _)
  obtain ⟨v,ev,mv,sv,r6,r8,r10⟩ := read_run U X Y τ w space (by omega : a+i.val<radix U n) (j.isLt.trans fk)
    (base_keep base sw) ((sw _ (by decide)).trans rp) ((sw _ (by decide)).trans rQ)
    ((sw _ (by decide)).trans ra) div rem read
  obtain ⟨z,ez,mz,sz,r4⟩ := shift_run U X Y (dropTape τ 9) v space (j.isLt.trans fk) j.isLt
    (small i) r6 ((sv _ (by decide)).trans ((sw _ (by decide)).trans rb)) r8 r10
  have st := sv.trans sz
  exact ⟨z,.seq ev ez,mz.trans mv,st.st,(st _ (by decide)).trans cur,st _ (by decide),r4⟩

end XYSort.RAM.PJ.GP
end

-- Solutions.SchurDispatch
section
namespace XYSort.RAM.FP
open MS
variable {n t u v : ℕ} {P : Program} {X Y : Fin n → ℝ}
  {s z w : Data} {c d : Cmd}
theorem timed_of {τ : ℕ → Fin (radix P n)} (det : ClockDeterministic c)
    (h : Exec P X Y τ c s t z) (bound : t≤u) : Timed P X Y c s z u :=
  ⟨t,bound,h.deterministic_replay det⟩

namespace Branches
end Branches
end XYSort.RAM.FP
end

-- Solutions.SignedPrepare
section
namespace XYSort.RAM.FP.Update
open MS
variable {n x y q p k : ℕ} {a b e : Grid}
def index (i : Fin x) (j : Fin y) := i.val*y+j.val

theorem index_parts (i : Fin x) (j : Fin y) : index i j / y = i.val ∧ index i j % y = j.val := by
  have hy : 0<y := Nat.zero_lt_of_lt j.isLt
  rw [index,add_comm,Nat.add_mul_div_right _ _ hy,Nat.div_eq_of_lt j.isLt,zero_add,
    Nat.add_mul_mod_self_right,Nat.mod_eq_of_lt j.isLt]
  exact ⟨rfl,rfl⟩

theorem index_inj {i i' : Fin x} {j j' : Fin y} (h : index i j=index i' j') :
    (i,j)=(i',j') := by
  have eq := index_parts i j
  rw [h] at eq
  have eq' := index_parts i' j'
  exact Prod.ext (Fin.ext (eq.1.symm.trans eq'.1)) (Fin.ext (eq.2.symm.trans eq'.2))

end XYSort.RAM.FP.Update
end

-- Solutions.SchurViews
section
namespace XYSort.RAM.FP.Grid
open MS Schur Matrix
variable {n x y p l : ℕ} {g : Grid} {s : Data} {A : Matrix (Fin x) (Fin y) ℤ} {M : SquareZ n}
theorem at_row (a D p : ℕ) (i : Fin x) (j : Fin y) :
    (row a D p).atCell i j=a+(i.val*D+j.val)*p := by
  simp only [row,atCell,add_mul,mul_assoc,add_assoc]

theorem row_free {D : ℕ} (a p x : ℕ) (h : y≤D) : (row a D p).Free x y p := by
  intro i j i' j' ne
  change Apart ((row a D p).atCell i j) p ((row a D p).atCell i' j') p
  rw [at_row,at_row]
  have diff : i.val*D+j.val≠i'.val*D+j'.val := by
    intro eq
    have dij : Update.index i (j.castLE h) = Update.index i' (j'.castLE h) := eq
    obtain ⟨h₁,h₂⟩ := Prod.mk.inj (Update.index_inj dij)
    have val := congrArg Fin.val h₂
    exact ne (Prod.ext h₁ (Fin.ext val))
  rcases lt_or_gt_of_ne diff with hlt|hlt
  · left
    have := Nat.mul_le_mul_right p hlt
    rw [Nat.succ_mul] at this
    omega
  · right
    have := Nat.mul_le_mul_right p hlt
    rw [Nat.succ_mul] at this
    omega

end XYSort.RAM.FP.Grid
end

-- Solutions.GramInitBounds
section
namespace XYSort.RAM.FP.GB
open MS Stack GramBatch Filter
variable {S : Fast.Scheme} {K k n q M : ℕ} {s z : Data} {U : Program}
theorem cap_powers (hn : 5000≤n) :
    5000*n≤n^2 ∧ 5000*n^2≤n^3 ∧ 5000*n^3≤n^4 ∧ 5000*n^4≤n^5 ∧
    5000*n^5≤n^6 ∧ 5000*n^6≤n^7 ∧ 5000*n^7≤n^8 ∧ 5000*n^8≤n^9 ∧
    5000*n^9≤n^10 ∧ 5000*n^10≤n^11 := by
  have h (i : ℕ) : 5000*n^i≤n^(i+1) := by rw [pow_succ'];exact Nat.mul_le_mul_right _ hn
  exact ⟨by simpa using h 1,h 2,h 3,h 4,h 5,h 6,h 7,h 8,h 9,h 10⟩

end XYSort.RAM.FP.GB
end

-- Solutions.WLSInputSize
section
namespace XYSort.RAM.FP.WLS.Block
open Projection NormalSolve TrialParams Filter
noncomputable section
variable {m q n H B : ℕ} {D : ℝ} {active : Bool}
theorem input_mono (n m H : ℕ) : Monotone fun B => inputWidth n m B H := by
  intro B C le
  have hs : length m B H≤length m C H := by unfold length;gcongr
  have h : padded (length m B H) ≤ padded (length m C H) :=
    Nat.pow_le_pow_right (by decide) (Nat.clog_mono_right _ hs)
  unfold inputWidth inputFrac inputBits startBits bits
  dsimp only
  omega

theorem Sizes.basic (s : Sizes n m q H D active) (hn : 32≤n) :
    0<m ∧ m≤n ∧ 0<H ∧ H≤n ∧ ell n≤minorBits n D := by
  have rows := s.rows.trans (Real.rpow_le_rpow_of_exponent_le
    (by exact_mod_cast (show 1≤n by omega)) (by norm_num : (507/1000:ℝ)≤1))
  rw [Real.rpow_one] at rows
  obtain ⟨pos,_,_,ub⟩ := rootCeil_bounds (show 16≤n by omega) (by decide : 8≤1000)
  rw [←show H= rootCeil n 1000 from s.height] at pos ub
  exact ⟨s.pos.trans_le s.columns,Nat.cast_le.mp rows,pos,
    (Nat.le_self_pow (by decide : 4≠0) _).trans ub,Nat.le_add_right _ _⟩

end
end XYSort.RAM.FP.WLS.Block
end

-- Solutions.GramInitLoops
section
namespace XYSort.RAM.FP.GB
open MS
variable {n K l : ℕ} {s z : Data}
def logLen (m : ℕ) := 5+(5*m+2)

variable (U : Program) (X Y : Fin n → ℝ) (tape : ℕ → Fin (radix U n))
theorem logLoop_run (base : Base n s) (r2 : s.reg 2=l) (r3 : s.reg 3=K)
    (hl : 0<l) (hk : 2≤K) (hK : 2*K<radix U n)
    (fit : (2*K)^Nat.clog K l<radix U n) :
    ∃ z, Exec U X Y tape logLoop s (logLen (Nat.clog K l)) z ∧ Stable s z 7 ∧
      z.mem=s.mem ∧ z.reg 5=Nat.clog K l ∧ z.reg 6=K^Nat.clog K l ∧ z.reg 7=(2*K)^Nat.clog K l := by
  let I (i : ℕ) (z : Data) := Stable s z 7 ∧ z.mem=s.mem ∧ z.reg 2=l-1 ∧ z.reg 3=K ∧
    z.reg 4=2*K ∧ z.reg 5=i ∧ z.reg 6=K^i ∧ z.reg 7=(2*K)^i
  have top := Nat.le_pow_clog hk l
  have bound := (Nat.pow_le_pow_left (show K≤2*K by omega) (Nat.clog K l)).trans_lt fit
  have sub : (l+radix U n-1)%radix U n=l-1 := by
    rw [show l+radix U n-1=l-1+radix U n by omega,Nat.add_mod_right,Nat.mod_eq_of_lt (by omega)]
  let a := calculate U X Y tape s logInit
  have init : I 0 a := by
    refine ⟨?_,rfl,?_⟩
    · intro j hj; simp only [a,logInit,calculate,Prim.eval,Data.write,if_false,show j≠2 by omega,
        show j≠4 by omega,show j≠5 by omega,show j≠6 by omega,show j≠7 by omega]
    simp (config:={decide:=true}) only [a,logInit,calculate,Prim.eval,Data.write,Op.eval,
      if_true,if_false,r2,r3,base.2.1,sub,show K+K=2*K by omega,Nat.mod_eq_of_lt hK,
      pow_zero,Nat.zero_mod,Nat.mod_eq_of_lt (by omega : 1<radix U n),and_true]
  have stop (z) (hz : I (Nat.clog K l) z) : ¬z.reg 6≤z.reg 2 := by
    obtain ⟨_,_,h2,_,_,_,h6,_⟩ := hz;omega
  have step (i : ℕ) (hi : i<Nat.clog K l) (z : Data) (iz : I i z) :
      z.reg 6≤z.reg 2 ∧ ∀ w, ∃ u, Exec U X Y w (straight logBody) z 3 u ∧ I (i+1) u := by
    obtain ⟨kz,mz,h2,h3,h4,h5,h6,h7⟩ := iz
    have small := Nat.pow_lt_of_lt_clog hi
    have v6 := (Nat.pow_le_pow_right (by omega : 0<K) hi).trans_lt bound
    have v7 := (Nat.pow_le_pow_right (by omega : 0<2*K) hi).trans_lt fit
    have v5 : i+1<radix U n := (Nat.lt_two_pow_self (n:=i+1)).trans_le
      ((Nat.pow_le_pow_left hk _).trans v6.le)
    rw [pow_succ] at v6 v7
    refine ⟨by omega,fun w => ⟨_,straight_exec U X Y logBody w z,?_,mz,h2,h3,h4,?_⟩⟩
    · intro j hj; simp only [logBody,calculate,Prim.eval,Data.write,if_false,
        show j≠5 by omega,show j≠6 by omega,show j≠7 by omega];exact kz _ hj
    simp (config:={decide:=true}) only [logBody,calculate,Prim.eval,Data.write,Op.eval,
      if_true,if_false,h3,h4,h5,h6,h7,(kz 1 (by decide)).trans base.2.1,
      Nat.mod_eq_of_lt v5,Nat.mod_eq_of_lt v6,Nat.mod_eq_of_lt v7,pow_succ,and_true]
  obtain ⟨z,ez,kz,mz,_,_,_,a5,a6,a7⟩ := Request.iterate U X Y (dropTape tape 5) a
    6 2 (straight logBody) 3 _ I init stop step
  exact ⟨z,.seq (straight_exec U X Y logInit tape s) ez,kz,mz,a5,a6,a7⟩

end XYSort.RAM.FP.GB
end

-- Solutions.GramPhase
section
namespace XYSort.RAM.FP.GB
open MS Stack GramBatch Filter
variable {S : Fast.Scheme} {K k n q M : ℕ} {s z : Data} {U : Program}
open Cross GapQueries Endpt
set_option exponentiation.threshold 1100
theorem Phase.factor (h : Phase S K n U) : 70≤U.factor := (le_max_left _ _).trans h.hf

theorem Phase.big (h : Phase S K n U) : 5000≤n := (by decide : 5000 ≤ 2^1000).trans h.hn

end XYSort.RAM.FP.GB
end

-- Solutions.PColLocation
section
namespace XYSort.RAM.PCols
open Finset BlockDraw Cut Cut.Columns Blocks
open scoped Classical
variable {M n q k r : ℕ} {F J good : Finset (Fin M)} {δ : Fin M → ℝ} {s : Data}
    {g : Fin M → Fin q → ℤ}
section
variable {G : Type} [Fintype G] {A : Plan M G} {time : G → Fin M} {c : Fin M → G → ℤ}
  {R : RowPartition (A.kept n (Hpar n) good) (A.block (Hpar n)) k}
  {e : Order A n} {y : (physical n A c R e).Tape n} {rank : A.P → ℕ}
local notation "D" => (model n A c R e y rank)
local notation "V" => Valid A n (Hpar n) (digitDepth n) digitRounds good time g c
end
variable {L : Bins.Layout (Bins.enumTimes F) δ}
    {rep : ∀ b, ℕ → Fin (L.sizes b) → Fin (L.sizes b)}
    {α : Fin M → Fin M → ℚ} {w : J → ℕ} {sub : J⊆F}
local notation "A" => (Bins.plan L α w rep r)
theorem site_of {e : Order A n} (hm : M≤n^2) (piv : PJ.Output s n J)
    (built : Bins.Built n s L) (tab : Tables n s A good) (nums : Numbered n s L sub e) :
    Site n s A e (fun j => (pidx sub j).val) := by
  have fm : F.card≤M := by simpa using card_le_univ F
  refine ⟨piv,L.size.trans (fm.trans hm),fun j => (pidx sub j).isLt.trans_le (fm.trans hm),
    built.boundary.2.1,tab.ids,?_,fun j => built.boundary.2.2 _,?_⟩
  · intro j
    have h := built.list.inverse (pidx sub j)
    erw [pidx_time sub] at h
    exact h
  · intro j
    exact nums.pivot _ j (pkey n A j) rfl

end XYSort.RAM.PCols
end

-- Solutions.GramParts
section
namespace XYSort.RAM.Request
open MS Finset Endpt GapQueries Blocks Cross Signed Gap Gap.OpMap Filter FP.GB
set_option exponentiation.threshold 1100
variable {n M K W q H : ℕ} {s z v : Data} {J G : Finset (Fin M)}
    {P Q : Fin M → IndexPair n} {ε : ℝ} {tag : Fin M → Fin (matchingCount n)}
    {D : HeavyData n M K} {T : RoundTape n} {hp : 0<n}
    {B : Batches tag P Q (lightR n) K} {α : Fin M → Fin M → ℚ}
    {U : Program} {S : Fast.Scheme} {δ : Fin M → ℝ}
    {L : Bins.Layout (Bins.enumTimes (G∪J)) δ}
noncomputable section
open Cut Cut.Columns
theorem SurveyFrame.pivots (f : SurveyFrame n s z) (hn : 5000≤n) (hm : M≤n^2)
    (out : PJ.Output s n J) : PJ.Output z n J := by
  obtain ⟨p1,p2,p3,p4,_⟩ := cap_powers hn
  have size : J.card≤M := by simpa using card_le_univ J
  constructor
  · intro i; exact (f _ (by unfold PJ.flags;omega)).trans (out.flag i)
  · exact (f _ (by unfold PJ.flags;omega)).trans out.count
  · intro i; exact (f _ (by unfold PJ.listBase;omega)).trans (out.list i)

end
end XYSort.RAM.Request
end

-- Solutions.RecoveredPlan
section
namespace XYSort.RAM.Request
open Finset Filter Signed Cross Gap Gap.OpMap Blocks Pivot.Project MS Cut.Columns
open scoped Classical
variable {n K M q : ℕ} {s z : Data} {D : HeavyData n M K} {T : RoundTape n}
    {tag : Fin M → Fin (matchingCount n)} {P Q : Fin M → IndexPair n}
    {B : Batches tag P Q (lightR n) K} {hp : 0<n}
    {U : Program} {v : Words U n (spare n)}
    {J G good : Finset (Fin M)} {α : Fin M → Fin M → ℚ}
theorem Recovered.extended (recov : Recovered U s B D T hp G J α)
    (hn : 16≤n) (hs : sourceLimit n≤2*n) :
    System P Q D T (goodRows tag P Q D T hp) (G ∪ J) (transforms tag P Q D T hp) := by
  have h := recov.selection
  have bound := h.system.inputCount
  have sys := h.system.transfer recov.gaps.1 (recov.gaps.2.1.trans (by omega)) hn hs
  exact sys.addPivots recov.gaps.2.1 (h.basis.size.trans (by omega)) hn hs

end XYSort.RAM.Request
end

-- Solutions.GramSample
section
namespace XYSort.RAM.Request
open MS Finset Endpt GapQueries Blocks Cross Signed Gap Gap.OpMap Filter FP.GB
set_option exponentiation.threshold 1100
variable {n M K W q H : ℕ} {s z v : Data} {J G : Finset (Fin M)}
    {P Q : Fin M → IndexPair n} {ε : ℝ} {tag : Fin M → Fin (matchingCount n)}
    {D : HeavyData n M K} {T : RoundTape n} {hp : 0<n}
    {B : Batches tag P Q (lightR n) K} {α : Fin M → Fin M → ℚ}
    {U : Program} {S : Fast.Scheme} {δ : Fin M → ℝ}
    {L : Bins.Layout (Bins.enumTimes (G∪J)) δ}
noncomputable section
open Cut Cut.Columns
local notation "A₀" => (selectedPlan tag P Q D T hp G J α L)
local notation "F₀" => (goodRows tag P Q D T hp)
local notation "C₀" => (compactGaps P Q (transforms tag P Q D T hp) (G∪J))
variable {l : ℕ} {rowsPart : RowPartition (((selectedPlan tag P Q D T hp G J α L)).kept n (Hpar n) (goodRows tag P Q D T hp)) (((selectedPlan tag P Q D T hp G J α L)).block (Hpar n)) l}
    {e : Order (selectedPlan tag P Q D T hp G J α L) n} {y : (physical n (selectedPlan tag P Q D T hp G J α L) (compactGaps P Q (transforms tag P Q D T hp) (G∪J)) rowsPart e).Tape n}
local notation "D₀" => (physical n A₀ C₀ rowsPart e)
theorem Sampled.matrix (h : Sampled S H s z tag P Q D T hp G J α L rowsPart e y)
    (old : Recovered U s B D T hp G J α) :
    Valid A₀ n (Hpar n) (digitDepth n) digitRounds F₀ Subtype.val
      (matrixRows tag P Q D T hp) C₀ :=
  {h.input with basis := old.selection.order}

theorem Sampled.site (h : Sampled S H s z tag P Q D T hp G J α L rowsPart e y)
    (old : Recovered U s B D T hp G J α) (hn : 5000≤n) (hm : M≤n^2) :
    PCols.Site n z A₀ e (fun j => (Cut.Columns.pidx (show J⊆G∪J from subset_union_right) j).val) :=
  PCols.site_of hm (h.survey.frame.pivots hn hm old.pivots) h.survey.built h.survey.tab h.survey.nums

end
end XYSort.RAM.Request
end

-- Solutions.PColFit
section
namespace XYSort.RAM.PCols
open Finset BlockDraw Cut Cut.Columns Blocks
open scoped Classical
variable {M n q k r : ℕ} {F J good : Finset (Fin M)} {δ : Fin M → ℝ} {s : Data}
    {g : Fin M → Fin q → ℤ}
section
variable {G : Type} [Fintype G] {A : Plan M G} {time : G → Fin M} {c : Fin M → G → ℤ}
  {R : RowPartition (A.kept n (Hpar n) good) (A.block (Hpar n)) k}
  {e : Order A n} {y : (physical n A c R e).Tape n} {rank : A.P → ℕ}
local notation "D" => (model n A c R e y rank)
local notation "V" => Valid A n (Hpar n) (digitDepth n) digitRounds good time g c
theorem Site.space_of_cols {T : ℕ} (h : Site n s A e rank) (v : V) (large : 50000≤n) (hm : M≤n^2)
    (rad : 500*n^5<T) (sp : Bounds n (physical n A c R e))
    (hp : A.P.card≤2*n) (hg : Fintype.card G ≤12*n) : Space D T := by
  have hn : 5000≤n := by omega
  have jm : A.P.card≤M := by simpa using card_le_univ A.P
  have le := h.size
  have small : 5000*n^2≤n^4 := by
    rw [show n^4=n^2*n^2 by ring]
    exact Nat.mul_le_mul_right _ (by nlinarith)
  have high : 100*n^4≤n^5 := by
    rw [pow_succ' n 4]
    exact Nat.mul_le_mul_right _ (by omega)
  have pb (j : Fin A.P.card) : (D).bin j<n^2 :=
    (v.rowBin _ (v.basis.subset (A.P.orderEmbOfFin_mem rfl j))).trans_le le
  refine ⟨hn,hm,jm.trans hm,small,high,rad,sp,?_,pb,fun j => lt_of_le_of_lt (number_bound (A.cuts (Hpar n)) ((D).bin j)) (pb j),
    fun j => h.num _,?_⟩
  · intro i
    let j : Fin (R.m i) := ⟨0,R.pos i⟩
    change R.id i<n^2
    rw [←R.label i j]
    exact lt_of_le_of_lt (number_bound (A.cuts (Hpar n)) (A.bin (R.row i j))) ((v.rowBin _ (mem_sdiff.mp (R.mem i j)).1).trans_le le)
  · intro j

    let u := A.P.orderIsoOfFin rfl j
    let b := A.block (Hpar n) u
    have bd := A.total_cols (Hpar n) digitRounds (fun _ : Unit => b) (fun _ _ _ => Subsingleton.elim _ _)
    simp only [Fintype.sum_unique] at bd
    have le : 50000*n≤n^2 := by rw [sq];exact Nat.mul_le_mul_right _ large
    have mid : n^2≤n^5 := Nat.pow_le_pow_right (by omega) (by decide)
    have co : (e b (pkey n A u)).val < (A.cols (Hpar n) digitRounds b).card := Fin.isLt _
    change (e b (pkey n A u)).val+1<T
    have final := co.trans_le bd
    unfold digitRounds at final ⊢
    omega

end
end XYSort.RAM.PCols
end

-- Solutions.PColRoom
section
namespace XYSort.RAM.PCols
open MS FP Fast FP.GB Cross Filter
variable {n K k q x p m N : ℕ} {S : Scheme}
theorem extent {w a b : ℕ} (i : Fin a) (j : Fin b) :
    i.val*(b*w)+j.val*w+w ≤ a*b*w := by
  rw [←mul_assoc,←add_mul,←Nat.succ_mul]
  apply Nat.mul_le_mul_right
  have h := Nat.mul_le_mul_right b (show i.val+1≤a from i.isLt)
  rw [Nat.succ_mul] at h
  omega

end XYSort.RAM.PCols
end

-- Solutions.PColProduct
section
namespace XYSort.RAM.PCols
open MS FP Fast PJ.GP Gap.OpMap Signed
variable {n K k q x m M : ℕ} {S : Scheme} {s z : Data}
theorem rect_move {a : ℕ} (A : Matrix (Fin x) (Fin q) ℤ) (z : Data)
    (old : Rect s m a (q*m) m A) (eq : ∀ j, a≤j → j<a+x*q*m → z.mem j=s.mem j) :
    Rect z m a (q*m) m A := by
  intro i j l hl
  have e := extent (w:=m) i j
  exact (eq _ (by omega) (by omega)).trans (old i j l hl)

end XYSort.RAM.PCols
end

-- Solutions.PColBuild
section
namespace XYSort.RAM.PCols
open MS FP Fast PJ.GP Gap.OpMap Signed Finset
variable {n K k q x m M : ℕ} {S : Scheme} {s z : Data} {D : Model n M k}
theorem Ready.move {R : ℕ} (h : Ready s D) (sp : Space D R)
    (mem : ∀ i, 260*n^5≤ i → i<266*n^5 → z.mem i=s.mem i) : Ready z D := by
  have := sp.high; have := sp.small;have := sp.pivots;have := sp.bounds.num
  have := D.bound sp.bounds
  exact ⟨⟨fun i hi => (mem _ (by unfold mark;omega) (by unfold mark;omega)).trans (h.marked.1 i hi),
    fun j => ⟨(mem _ (by unfold col;omega) (by unfold col;omega)).trans (h.marked.2 j).1,
      (mem _ (by unfold block;omega) (by unfold block;omega)).trans (h.marked.2 j).2⟩⟩,
    fun i => (mem _ (by unfold dir;omega) (by unfold dir;omega)).trans (h.offsets i),
    fun t => (mem _ (by unfold listAddr;omega) (by unfold listAddr;omega)).trans (h.times t)⟩

end XYSort.RAM.PCols
end

-- Solutions.PColFrozen
section
namespace XYSort.RAM.PCols
open MS FP Fast PJ.GP Gap.OpMap Signed Finset Filter Cross FP.GB
open Cut Cut.Columns Blocks
variable {n K k q x m M W T : ℕ} {S : Scheme} {s z : Data} {D : Model n M k}
theorem power_limit (hn : 5000≤n) (hk : k≤n^2) (hw : 0<k → W≤n) :
    k*W≤n^5 ∧ (0<k → k*W+W≤n^5) ∧ 5000*n^5≤n^6 := by
  have ⟨a,b,c,e,f,_⟩ := cap_powers hn
  have l (pos : 0<k) : k*W+W≤n^5 := by
    have u := (Nat.mul_le_mul hk (hw pos)).trans_eq (show n^2*n=n^3 by ring)
    have := hw pos;omega
  refine ⟨?_,l,f⟩
  by_cases pos : 0<k
  · exact (Nat.le_add_right _ _).trans (l pos)
  · simp [show k=0 by omega]

theorem Frozen.move (h : Frozen s D q W) (sp : Space D T) (hw : 0<k → W≤n)
    (mem : ∀ i, 260*n^5≤ i → i<312*n^5 → z.mem i=s.mem i) : Frozen z D q W := by
  obtain ⟨d,N,math,data⟩ := h
  have hn := sp.hn
  obtain ⟨u,v,r⟩ := power_limit hn sp.pivots hw
  refine ⟨d,N,math,⟨data.ready.move sp (fun i lo hi => mem _ lo (by omega)),?_,?_⟩⟩
  · intro pos j hj
    have := v pos
    exact (mem _ (by omega) (by omega)).trans (data.den pos j hj)
  · apply rect_move _ _ data.numbers
    intro i lo hi
    have lim : D.total*k*W≤n^5 := by
      by_cases pos : 0<k
      · have le := Nat.mul_le_mul (Nat.mul_le_mul (D.bound sp.bounds) sp.pivots) (hw pos)
        exact le.trans_eq (by ring)
      simp [show k=0 by omega]
    exact mem _ (by omega) (by omega)

section
end
end XYSort.RAM.PCols
end

-- Solutions.GramPivot
section
namespace XYSort.RAM.Request
open MS Finset Endpt GapQueries Blocks Cross Signed Gap Gap.OpMap Filter FP.GB
set_option exponentiation.threshold 1100
variable {n M K W q H : ℕ} {s z v : Data} {J G : Finset (Fin M)}
    {P Q : Fin M → IndexPair n} {ε : ℝ} {tag : Fin M → Fin (matchingCount n)}
    {D : HeavyData n M K} {T : RoundTape n} {hp : 0<n}
    {B : Batches tag P Q (lightR n) K} {α : Fin M → Fin M → ℚ}
    {U : Program} {S : Fast.Scheme} {δ : Fin M → ℝ}
    {L : Bins.Layout (Bins.enumTimes (G∪J)) δ}
noncomputable section
open Cut Cut.Columns
local notation "A₀" => (selectedPlan tag P Q D T hp G J α L)
local notation "F₀" => (goodRows tag P Q D T hp)
local notation "C₀" => (compactGaps P Q (transforms tag P Q D T hp) (G∪J))
variable {l : ℕ} {rowsPart : RowPartition (((selectedPlan tag P Q D T hp G J α L)).kept n (Hpar n) (goodRows tag P Q D T hp)) (((selectedPlan tag P Q D T hp G J α L)).block (Hpar n)) l}
    {e : Order (selectedPlan tag P Q D T hp G J α L) n} {y : (physical n (selectedPlan tag P Q D T hp G J α L) (compactGaps P Q (transforms tag P Q D T hp) (G∪J)) rowsPart e).Tape n}
local notation "D₀" => (physical n A₀ C₀ rowsPart e)
local notation "g₀" => (matrixRows tag P Q D T hp)
local notation "q₀" => (Finset.card (sources D T))
set_option quotPrecheck false in
local notation "r₀" => (fun j : J => Fin.val (Cut.Columns.pidx (show J⊆G∪J from subset_union_right) j))
local notation "m₀" => (PCols.model n A₀ C₀ rowsPart e y r₀)
local notation "a₀" => (arena S H n q₀ J.card)
theorem Supported.large (h : Supported S H n U) : 50000≤n :=
  (by decide : 50000≤2^1000).trans h.hn

theorem Supported.rad (h : Supported S H n U) : 500*n^5<radix U n := by
  have hn := h.toPhase.big
  obtain ⟨a,b,c,d,f,_⟩ := cap_powers hn
  exact lt_of_le_of_lt (by omega) h.sp.rad

end
end XYSort.RAM.Request
end

-- Solutions.GapColRows
section
namespace XYSort.RAM.GCols
open MS Cut Gap BlockDraw
variable {M n m q p R b x j : ℕ} {s z : Data}
  {tag : Fin M → Fin (matchingCount n)} {P Q : Fin M → IndexPair n}
  {F : Family M} {y : F.Tape n} {ids : Fin F.ℓ → ℕ}
theorem extension (hn : 5000≤n) (hi : b<n^2) (hj : j<n^2) : b*n^2+j<n^4 := by
  have z := Nat.mul_le_mul_right (n^2) (show b+1≤n^2 from hi)
  rw [Nat.add_mul,one_mul,show n^2*n^2=n^4 by ring] at z;omega

end XYSort.RAM.GCols
end

-- Solutions.GapColMath
section
namespace XYSort.RAM.GCols
open MS Blocks Finset Cut Cut.Columns Gap Cross Signed
open scoped Classical
variable {n M b q p m a k : ℕ} {G : Type} {A : Plan M G} {t : Fin M} {c : Fin M → G → ℤ}
theorem gapInt_eq {x : A.Coord} (hx : ∀ j : A.P, x≠Sum.inl j) :
    (A.coeff (Hpar n) a c t x : ℝ)=(gapInt A n a c t x:ℝ) := by
  have hne (j : A.P) : Sum.inl j ≠ x := (hx j).symm
  simp only [Plan.coeff,gapInt,hne,↓reduceIte,sum_const_zero,zero_add,Rat.cast_sum,
    apply_ite Rat.cast,Rat.cast_intCast,Rat.cast_zero,Int.cast_sum,apply_ite Int.cast,Int.cast_zero]

theorem gapInt_pivot (j : A.P) : gapInt A n a c t (Sum.inl j)=0 := by
  simp [gapInt,Plan.chosen,Plan.repCol]

theorem gapInt_abs [Fintype G] (hc : Forest.mass (c t) ≤ n^4) (x : A.Coord) :
    (gapInt A n a c t x).natAbs ≤ a*n^4 := by
  by_cases h : ∀ j : A.P, x≠Sum.inl j
  · obtain ⟨z,eq,bd⟩ := A.nonpivot_entry (H:=Hpar n) (a:=a) h hc
    rw [gapInt_eq h] at eq
    have he : gapInt A n a c t x=z := by exact_mod_cast eq
    rw [he];exact bd
  push Not at h
  obtain ⟨j,rfl⟩ := h
  rw [gapInt_pivot];simp

end XYSort.RAM.GCols
end

-- Solutions.GapColRun
section
namespace XYSort.RAM.GCols
open MS Blocks Finset Cut Cut.Columns Gap Cross Signed
open scoped Classical
variable {n M k q p m : ℕ} {G : Type} {good : Finset (Fin M)}
theorem gapMatrix_small [Fintype G] {A : Plan M G} {c : Fin M → G → ℤ}
    {R : RowPartition (A.kept n (Hpar n) good) (A.block (Hpar n)) k} {e : Order A n}
    {y : (physical n A c R e).Tape n} (mass : ∀ t∈good, Forest.mass (c t)≤n^4)
    (i : Fin k) (j : Fin (BlockDraw.count n (physical n A c R e) i))
    (x : Fin (A.cols (Hpar n) digitRounds (R.id i)).card) :
    (gapMatrix n A c R e y i j x).natAbs ≤ 2500*n^4 :=
  gapInt_abs (a:=digitRounds) (mass _ (mem_sdiff.mp (R.mem i (y i j))).1) _

end XYSort.RAM.GCols
end

-- Solutions.GramDual
section
namespace XYSort.RAM.Request
open MS Finset Endpt GapQueries Blocks Cross Signed Gap Gap.OpMap Filter FP.GB
set_option exponentiation.threshold 1100
variable {n M K W q H : ℕ} {s z v : Data} {J G : Finset (Fin M)}
    {P Q : Fin M → IndexPair n} {ε : ℝ} {tag : Fin M → Fin (matchingCount n)}
    {D : HeavyData n M K} {T : RoundTape n} {hp : 0<n}
    {B : Batches tag P Q (lightR n) K} {α : Fin M → Fin M → ℚ}
    {U : Program} {S : Fast.Scheme} {δ : Fin M → ℝ}
    {L : Bins.Layout (Bins.enumTimes (G∪J)) δ}
noncomputable section
open Cut Cut.Columns
local notation "A₀" => (selectedPlan tag P Q D T hp G J α L)
local notation "F₀" => (goodRows tag P Q D T hp)
local notation "C₀" => (compactGaps P Q (transforms tag P Q D T hp) (G∪J))
variable {l : ℕ} {rowsPart : RowPartition (((selectedPlan tag P Q D T hp G J α L)).kept n (Hpar n) (goodRows tag P Q D T hp)) (((selectedPlan tag P Q D T hp G J α L)).block (Hpar n)) l}
    {e : Order (selectedPlan tag P Q D T hp G J α L) n} {y : (physical n (selectedPlan tag P Q D T hp G J α L) (compactGaps P Q (transforms tag P Q D T hp) (G∪J)) rowsPart e).Tape n}
local notation "D₀" => (physical n A₀ C₀ rowsPart e)
local notation "g₀" => (matrixRows tag P Q D T hp)
local notation "q₀" => (Finset.card (sources D T))
set_option quotPrecheck false in
local notation "r₀" => (fun j : J => Fin.val (Cut.Columns.pidx (show J⊆G∪J from subset_union_right) j))
local notation "m₀" => (PCols.model n A₀ C₀ rowsPart e y r₀)
local notation "a₀" => (arena S H n q₀ J.card)
local notation "f₀" => (G∪J)
local notation "dbl₀" => (Dual.fullMap tag P Q D T hp (Bins.enumTimes f₀))
local notation "view₀" => (GCols.model (α:=α) (w:=formWeights tag P Q D T hp J)
  (rep:=reps n L) (r:=chosenPeriod n L (formWeights tag P Q D T hp J) F₀)
  n L C₀ rowsPart e y tag P Q dbl₀)
local notation "wid₀" => (fullWidth S H n q₀ J.card)
theorem Sampled.pcolSpace (h : Sampled S H s v tag P Q D T hp G J α L rowsPart e y)
    (ph : Supported S H n U) (hm : M≤n^2) (old : Recovered U s B D T hp G J α) :
    PCols.Space m₀ (radix U n) := by
  have hn := ph.large
  have cnt := (old.extended (by omega) ph.few).gapCount
  exact (h.site old (by omega) hm).space_of_cols (h.matrix old) hn hm ph.rad h.bounds
    (old.selection.basis.size.trans old.small) (by simpa only [Fintype.card_coe] using cnt)

end
end XYSort.RAM.Request
end

-- Solutions.RatioLayout
section
namespace XYSort.RAM.Ratio
open FP MS
namespace Config
def L (C : Config) : DV.Layout := ⟨C.K,C.d,C.addr 14,C.tables,C.addr 5,C.base,C.addr 6⟩

structure Args (C : Config) (s : Data) : Prop where
  w : s.reg 80=C.W
  x : s.reg 81=C.x
  y : s.reg 82=C.y
  B : s.reg 83=C.B
  u : s.reg 84=C.u
  p : s.reg 85=C.p
  out : s.reg 86=C.out
  base : s.reg 87=C.base
  h : s.reg 88=C.h

variable {C : Config} {N : ℕ}
theorem Room.big (h : C.Room N) : 2*(C.h+C.B+C.u+5)+5≤C.Q := Nat.le_pow_clog h.K C.digits

theorem Room.lo (h : C.Room N) : C.base+14*C.Q+3*C.wide+2*((2*C.K)*(2*C.K))<N := h.cap

theorem Room.ok (h : C.Room N) : DV.Fits C.L N := by
  have pos : 0<C.d := Nat.clog_pos h.K (by unfold digits;omega)
  refine ⟨h.K,pos,h.space,h.room,?_,?_,?_,le_rfl,h.cap⟩
  · change C.addr 5+C.Q≤C.addr 6;unfold addr;omega
  · change C.base+C.Q≤C.addr 6;unfold addr;omega
  · change C.addr 6+8*C.Q≤C.addr 14;unfold addr;omega

end Config
end XYSort.RAM.Ratio
end

-- Solutions.RatioSlide
section
namespace XYSort.RAM.Ratio
open FP MS PJ PJ.GP
variable {n p q k i a b : ℕ} {x : ℤ}
theorem read_clipped {s : Data} (hp : 0<p) (vx : Code s p a x) (f : Fits p x)
    (hi : i<q) (le : k≤ i) :
    s.mem (a+min (p-1) (i-k))=bitDigit q i (2^k*x) := by
  rw [upper x hi le]
  apply Int.ofNat_inj.mp
  rw [vx.bit (by omega),cast_res,pow_one]
  by_cases hc : p-1≤ i-k
  · rw [min_eq_left hc,high_bits f le_rfl,high_bits f hc]
  rw [min_eq_right (by omega)]

variable (U : Program) (X Y : Fin n → ℝ) (tape : ℕ → Fin (radix U n)) (s : Data)
set_option maxHeartbeats 950000 in
theorem bit_run (hp : 0<p) (ha : a+p<radix U n) (lt : q<radix U n)
    (hi : i<q) (base : Base n s) (ri : s.reg 2=i) (rk : s.reg 36=k)
    (r37 : s.reg 37=p-1) (ra : s.reg 39=a) (vx : Code s p a x) (f : Fits p x) :
    ∃ z, Exec U X Y tape slideBit s 6 z ∧ z.mem=s.mem ∧ Steady s z ∧
      z.reg 4=bitDigit q i (2^k*x) := by
  by_cases le : k≤ i
  · let v := s.write (radix U n) 6 (s.reg 2+radix U n-s.reg 36)
    have ev : Exec U X Y (dropTape tape 1) (.bin 6 .sub 2 36) s 1 v := .prim _
    have v6 : v.reg 6=i-k := by
      change (s.reg 2+radix U n-s.reg 36)%radix U n=_
      rw [ri,rk,sub_exact le (by omega)]
    have v37 : v.reg 37=p-1 := r37
    have sv : Steady s v := by
      intro j hj;simp only [v,Data.write,if_neg (show j≠6 by omega)]
    let τ := dropTape (dropTape tape 1) 1
    have cl : ∃ w, Exec U X Y τ clip v 2 w ∧ w.mem=v.mem ∧ Steady v w ∧
        w.reg 6=min (p-1) (i-k) := by
      by_cases cmp : p-1≤ i-k
      · refine ⟨_,.ifTrue (by omega) (.prim (.bin 6 .add 37 9)),rfl,?_,?_⟩
        · intro j hj
          exact if_neg (show j≠6 by omega)
        · change (v.reg 37+v.reg 9)%radix U n=_
          rw [v37,sv _ (by decide),base.2.2,add_zero,Nat.mod_eq_of_lt (by omega),min_eq_left cmp]
      · exact ⟨v,.ifFalse (by omega) .skip,rfl,fun _ _ => rfl,by rw [v6,min_eq_right (by omega)]⟩
    obtain ⟨w,ew,mw,sw,w6⟩ := cl
    let z := calculate U X Y (dropTape τ 2) w fetchOps
    have ez : Exec U X Y (dropTape τ 2) (straight fetchOps) w 2 z := straight_exec U X Y _ _ _
    have sz : Steady w z := by
      intro j hj
      simp only [z,fetchOps,calculate,Prim.eval,Data.write,if_neg (show j≠4 by omega),
        if_neg (show j≠7 by omega)]
    refine ⟨z,.ifTrue (by omega) (.seq ev (.seq ew ez)),mw,(sv.trans sw).trans sz,?_⟩
    have e : w.mem (a+min (p-1) (i-k))=s.mem (a+min (p-1) (i-k)) := congrFun mw _
    have l := vx.nat (show min (p-1) (i-k)<p by omega)
    have big : 1<radix U n := by have := Nat.zero_lt_of_lt hi;omega
    simp (config:={decide:=true}) only [z,fetchOps,calculate,Prim.eval,Data.write,Op.eval,if_true,
      if_false,w6,((sv.trans sw) _ (by decide)).trans ra,
      Nat.mod_eq_of_lt (show a+min (p-1) (i-k)<radix U n by omega),e,Nat.mod_eq_of_lt (l.trans_lt big)]
    exact read_clipped hp vx f hi le
  · refine ⟨_,.ifFalse (by omega) (straight_exec U X Y zeros _ _),rfl,?_,?_⟩
    · intro j hj
      simp only [zeros,calculate,Prim.eval,Data.write,if_neg (show j≠4 by omega)]
    · exact (Nat.zero_mod _).trans (leading x hi (by omega)).symm

theorem slide_run (hp : 0<p) (hq : 0<q) (ha : a+p<radix U n) (hb : b+q<radix U n)
    (base : Base n s) (rq : s.reg 35=q) (rk : s.reg 36=k)
    (r37 : s.reg 37=p-1) (ra : s.reg 39=a) (rb : s.reg 46=b)
    (vx : Code s p a x) (f : Fits p x) (apart : Apart a p b q) :
    ∃ z, Exec U X Y tape slide s (tabTime q 6) z ∧ Stable s z 21 ∧
      Frame s z b q ∧ Code z q b (2^k*x) := by
  let out (i : Fin q) := bitDigit q i.val (2^k*x)
  suffices ∃ z, Exec U X Y tape slide s (tabTime q 6) z ∧ Stable s z 21 ∧
      Frame s z b q ∧ ∀ i, z.mem (b+i.val)=out i by
    obtain ⟨z,ez,sz,fz,oz⟩ := this
    exact ⟨z,ez,sz,fz,fun i hi => oz ⟨i,hi⟩⟩
  apply tabulate_run U X Y tape s _ _ out (by decide) (by decide) base hq hb rq rb
  intro i w τ cur sw fw
  obtain ⟨z,ez,mz,sz,out⟩ := bit_run U X Y τ w hp ha (by omega : q<radix U n) i.isLt
    (base_keep base sw) cur ((sw _ (by decide)).trans rk) ((sw _ (by decide)).trans r37)
    ((sw _ (by decide)).trans ra) (code_move vx fw (by unfold Apart at *;omega)) f
  exact ⟨z,ez,mz,sz.st,(sz _ (by decide)).trans cur,sz _ (by decide),out⟩

end XYSort.RAM.Ratio
end

-- Solutions.RatioCalls
section
namespace XYSort.RAM.Ratio
open FP MS PJ
variable {n p q k a b e i j l m r w N : ℕ} {x y : ℤ} {s z v : Data}
structure Pin (s : Data) (i x : ℕ) : Prop where
  hi : i=9 ∨ 63< i
  get : s.reg i=x

theorem Pin.move (h : Pin s i a) (st : Stable s z 63) : Pin z i a :=
  ⟨h.hi,(st _ (by have := h.hi;omega)).trans h.get⟩

def copyTime (q : ℕ) := 5+tabTime q 6

def combineTime (q : ℕ) := 4+(15*q+6)

variable (U : Program) (X Y : Fin n → ℝ) (tape : ℕ → Fin (radix U n)) (s : Data)
set_option maxHeartbeats 950000 in
theorem copy_run (base : Base n s) (src : Pin s i a) (width : Pin s j p)
    (shift : Pin s l k) (dst : Pin s m b) (len : Pin s r q)
    (hp : 0<p) (hq : 0<q) (ha : a+p<radix U n) (hb : b+q<radix U n) (hk : k<radix U n)
    (vx : Code s p a x) (f : Fits p x) (apart : Apart a p b q) :
    ∃ z, Exec U X Y tape (copy i j l m r) s (copyTime q) z ∧ Stable s z 63 ∧
      Frame s z b q ∧ Code z q b (2^k*x) := by
  let v := calculate U X Y tape s (slideOps i j l m r)
  have ev : Exec U X Y tape (straight (slideOps i j l m r)) s 5 v := straight_exec U X Y _ _ _
  have sv : Stable s v 63 := by
    intro t ht
    simp only [v,slideOps,calculate,Prim.eval,Data.write,if_false,show t≠35 by omega,show t≠36 by omega,
      show t≠37 by omega,show t≠39 by omega,show t≠46 by omega]
  have regs : v.reg 35=q ∧ v.reg 36=k ∧ v.reg 37=p-1 ∧ v.reg 39=a ∧ v.reg 46=b := by
    have hi := src.hi
    have hj := width.hi
    have hl := shift.hi
    have hm := dst.hi
    simp (config:={decide:=true}) only [v,slideOps,calculate,Prim.eval,Data.write,Op.eval,if_true,if_false,
      len.get,shift.get,width.get,src.get,dst.get,base.2.1,base.2.2,add_zero,
      show l≠35 by omega,show j≠35 by omega,show j≠36 by omega,
      show i≠35 by omega,show i≠36 by omega,show i≠37 by omega,
      show m≠35 by omega,show m≠36 by omega,show m≠37 by omega,show m≠39 by omega,
      Nat.mod_eq_of_lt (show a<radix U n by omega),Nat.mod_eq_of_lt (show b<radix U n by omega),
      Nat.mod_eq_of_lt (show q<radix U n by omega),Nat.mod_eq_of_lt hk,dec hp (by omega : p<radix U n),and_self]
  obtain ⟨r35,r36,r37,r39,r46⟩ := regs
  obtain ⟨z,ez,sz,fz,out⟩ := slide_run U X Y (dropTape tape 5) v hp hq ha hb (base_keep base sv)
    r35 r36 r37 r39 r46 vx f apart
  exact ⟨z,.seq ev ez,stable_trans sv sz le_rfl (by decide),fz,out⟩

set_option maxHeartbeats 950000 in
theorem combine_run (sub : Bool) (base : Base n s) (src : Pin s i a) (other : Pin s j b)
    (dst : Pin s l e) (len : Pin s m q) (hq : 0<q) (big : 3<radix U n)
    (ha : a+q<radix U n) (hb : b+q<radix U n) (he : e+q<radix U n)
    (ap : e≤a ∨ a+q≤e) (bp : e≤b ∨ b+q≤e) (vx : Code s q a x) (vy : Code s q b y) :
    ∃ t≤combineTime q, ∃ z, Exec U X Y tape (combine sub i j l m) s t z ∧ Stable s z 63 ∧
      Frame s z e q ∧ Code z q e (if sub then x-y else x+y) := by
  let v := calculate U X Y tape s (arithOps i j l m)
  have ev : Exec U X Y tape (straight (arithOps i j l m)) s 4 v := straight_exec U X Y _ _ _
  have sv : Stable s v 63 := by
    intro t ht
    simp only [v,arithOps,calculate,Prim.eval,Data.write,if_false,show t≠35 by omega,
      show t≠39 by omega,show t≠45 by omega,show t≠46 by omega]
  have regs : v.reg 35=q ∧ v.reg 39=a ∧ v.reg 45=b ∧ v.reg 46=e := by
    have hi := src.hi
    have hj := other.hi
    have hl := dst.hi
    simp (config:={decide:=true}) only [v,arithOps,calculate,Prim.eval,Data.write,Op.eval,if_true,if_false,
      len.get,other.get,src.get,dst.get,base.2.2,add_zero,show i≠35 by omega,
      show j≠35 by omega,show j≠39 by omega,show l≠35 by omega,show l≠39 by omega,show l≠45 by omega,
      Nat.mod_eq_of_lt (show a<radix U n by omega),Nat.mod_eq_of_lt (show b<radix U n by omega),
      Nat.mod_eq_of_lt (show q<radix U n by omega),Nat.mod_eq_of_lt (show e<radix U n by omega),and_self]
  obtain ⟨r35,r39,r45,r46⟩ := regs
  obtain ⟨t,ht,z,ez,sz,fz,out⟩ := arith_correct U X Y (dropTape tape 4) v sub hq big ha hb he
    (base_keep base sv) r35 r39 r45 r46 ap bp vx vy
  exact ⟨_,Nat.add_le_add_left ht _,z,.seq ev ez,stable_trans sv sz le_rfl (by decide),fz,out⟩

end XYSort.RAM.Ratio
end

-- Solutions.RatioPins
section
namespace XYSort.RAM.Ratio
open FP MS PJ
variable {n N : ℕ} {s z : Data} {C : Config}
structure Pins (C : Config) (s : Data) : Prop where
  zero : Pin s 9 0
  w : Pin s 80 C.W
  x : Pin s 81 C.x
  y : Pin s 82 C.y
  B : Pin s 83 C.B
  u : Pin s 84 C.u
  p : Pin s 85 C.p
  out : Pin s 86 C.out
  c : Pin s 87 C.base
  Q : Pin s 89 C.Q
  d : Pin s 90 C.d
  raw : Pin s 92 (C.addr 1)
  scale : Pin s 93 (C.addr 2)
  neg : Pin s 94 (C.addr 3)
  pos : Pin s 95 (C.addr 4)
  num : Pin s 96 (C.addr 5)
  e : Pin s 97 (C.addr 6)
  a : Pin s 98 (C.addr 14)
  tab : Pin s 99 C.tables
  off : Pin s 100 (C.B+2)
  by2 : Pin s 101 (C.u+1)
  short : Pin s 102 (C.B+C.u+2)
  val : Pin s 103 (C.addr 6+1)

theorem Pins.move (h : Pins C s) (st : Stable s z 63) : Pins C z := by
  cases h
  constructor <;> exact Pin.move (by assumption) st

def powerTime (C : Config) := 6+GB.logLen C.d

def setupTime (C : Config) := powerTime C+(9+11)

theorem setup_det (K : ℕ) : ClockDeterministic (setup K) := rfl

theorem Config.Args.keep (h : C.Args s) (k : ∀ j, 80≤j → j≤88 → z.reg j=s.reg j) : C.Args z := by
  cases h
  constructor <;> rw [k _ (by decide) (by decide)] <;> assumption

theorem Config.Room.large (h : C.Room N) :
    0<C.d ∧ C.d≤C.Q ∧ 2*C.K≤C.wide ∧ C.digits≤C.Q := by
  have pos := h.ok.hd
  change 0<C.d at pos
  exact ⟨pos,Nat.lt_two_pow_self.le.trans (Nat.pow_le_pow_left h.K _),
    Nat.le_self_pow pos.ne' _,h.big⟩

variable (U : Program) (X Y : Fin n → ℝ) (tape : ℕ → Fin (radix U n)) (s : Data)
set_option maxHeartbeats 750000 in
theorem powers_run (h : C.Room (radix U n)) (base : Base n s) (a : C.Args s) :
    ∃ z, Exec U X Y tape (powers C.K) s (powerTime C) z ∧ Stable s z 7 ∧ z.mem=s.mem ∧
      z.reg 5=C.d ∧ z.reg 6=C.Q ∧ z.reg 7=C.wide := by
  obtain ⟨_,_,_,_⟩ := h.large
  have lo := h.lo
  have big := h.big
  let v := calculate U X Y tape s (digitsOps C.K)
  have ev : Exec U X Y tape (straight (digitsOps C.K)) s 6 v := straight_exec U X Y _ _ _
  have sv : Stable s v 7 := by
    intro j hj
    simp only [v,digitsOps,calculate,Prim.eval,Data.write,if_false,show j≠2 by omega,show j≠3 by omega]
  have regs : v.reg 2=C.digits ∧ v.reg 3=C.K := by
    simp (config:={decide:=true}) only [v,digitsOps,calculate,Prim.eval,Data.write,Op.eval,
      if_true,if_false,and_true,a.h,a.B,a.u,Config.digits,Nat.mod_eq_of_lt (show C.h+C.B<radix U n by omega),
      Nat.mod_eq_of_lt (show C.h+C.B+C.u<radix U n by omega),
      Nat.mod_eq_of_lt (show C.h+C.B+C.u+(C.h+C.B+C.u)<radix U n by omega),
      Nat.mod_eq_of_lt (show 15<radix U n by omega),
      Nat.mod_eq_of_lt (show C.h+C.B+C.u+(C.h+C.B+C.u)+15<radix U n by omega),
      Nat.mod_eq_of_lt (show C.K<radix U n by omega)]
    omega
  obtain ⟨z,ez,sz,mz,r5,r6,r7⟩ := GB.logLoop_run U X Y (dropTape tape 6) (base_keep base sv)
    regs.1 regs.2 (by unfold Config.digits;omega) h.K (by omega) (by change C.wide<radix U n;omega)
  exact ⟨z,.seq ev ez,stable_trans sv sz le_rfl le_rfl,mz,r5,r6,r7⟩

end XYSort.RAM.Ratio
end

-- Solutions.RatioSetup
section
namespace XYSort.RAM.Ratio
open FP MS PJ
variable {n N : ℕ} {C : Config}
variable (U : Program) (X Y : Fin n → ℝ) (tape : ℕ → Fin (radix U n)) (s : Data)
set_option maxHeartbeats 1800000 in
theorem setup_run (h : C.Room (radix U n)) (base : Base n s) (a : C.Args s) :
    ∃ z, Exec U X Y tape (setup C.K) s (setupTime C) z ∧ Stable s z 103 ∧ z.mem=s.mem ∧
      Pins C z := by
  obtain ⟨v,ev,sv,mv,r5,r6,r7⟩ := powers_run U X Y tape s h base a
  have av := a.keep (fun j hj _ => sv j (by omega))
  have bv := base_keep base sv
  obtain ⟨_,_,_,_⟩ := h.large
  have lo := h.lo
  have big := h.big
  let τ := dropTape tape (powerTime C)
  let y := calculate U X Y τ v slots
  have ey : Exec U X Y τ (straight slots) v 9 y := straight_exec U X Y _ _ _
  have sy (j : ℕ) (hj : j<89 ∨ 97<j) : y.reg j=v.reg j := by
    simp only [y,slots,calculate,Prim.eval,Data.write,if_false,show j≠89 by omega,show j≠90 by omega,
      show j≠91 by omega,show j≠92 by omega,show j≠93 by omega,show j≠94 by omega,
      show j≠95 by omega,show j≠96 by omega,show j≠97 by omega]
  have regs : y.reg 89=C.Q ∧ y.reg 90=C.d ∧ y.reg 91=C.wide ∧ y.reg 92=C.addr 1 ∧
      y.reg 93=C.addr 2 ∧ y.reg 94=C.addr 3 ∧ y.reg 95=C.addr 4 ∧
      y.reg 96=C.addr 5 ∧ y.reg 97=C.addr 6 := by
    simp (config:={decide:=true}) only [y,slots,calculate,Prim.eval,Data.write,Op.eval,
      if_true,if_false,r5,r6,r7,av.base,bv.2.2,add_zero,and_true,true_and,
      Nat.mod_eq_of_lt (show C.Q<radix U n by omega),Nat.mod_eq_of_lt (show C.d<radix U n by omega),
      Nat.mod_eq_of_lt (show C.wide<radix U n by omega),
      Nat.mod_eq_of_lt (show C.base+C.Q<radix U n by omega),
      Nat.mod_eq_of_lt (show C.base+C.Q+C.Q<radix U n by omega),
      Nat.mod_eq_of_lt (show C.base+C.Q+C.Q+C.Q<radix U n by omega),
      Nat.mod_eq_of_lt (show C.base+C.Q+C.Q+C.Q+C.Q<radix U n by omega),
      Nat.mod_eq_of_lt (show C.base+C.Q+C.Q+C.Q+C.Q+C.Q<radix U n by omega),
      Nat.mod_eq_of_lt (show C.base+C.Q+C.Q+C.Q+C.Q+C.Q+C.Q<radix U n by omega),
      Config.addr]
    omega
  obtain ⟨r89,r90,r91,r92,r93,r94,r95,r96,r97⟩ := regs
  have ay := av.keep (fun j _ hj => sy j (by omega))
  let z := calculate U X Y (dropTape τ 9) y tails
  have ez : Exec U X Y (dropTape τ 9) (straight tails) y 11 z := straight_exec U X Y _ _ _
  have sz (j : ℕ) (hj : j≠2 ∧ (j<98 ∨ 103<j)) : z.reg j=y.reg j := by
    simp only [z,tails,calculate,Prim.eval,Data.write,if_false,hj.1,show j≠98 by omega,show j≠99 by omega,
      show j≠100 by omega,show j≠101 by omega,show j≠102 by omega,show j≠103 by omega]
  have more : z.reg 98=C.addr 14 ∧ z.reg 99=C.tables ∧ z.reg 100=C.B+2 ∧
      z.reg 101=C.u+1 ∧ z.reg 102=C.B+C.u+2 ∧ z.reg 103=C.addr 6+1 := by
    simp (config:={decide:=true}) only [z,tails,calculate,Prim.eval,Data.write,Op.eval,
      if_true,if_false,r89,r91,r97,ay.base,ay.B,ay.u,(sy 1 (by decide)).trans bv.2.1,
      Config.tables,Config.addr,Nat.mod_eq_of_lt (show 14<radix U n by omega),
      Nat.mod_eq_of_lt (show 2<radix U n by omega),Nat.mod_eq_of_lt (show 3<radix U n by omega),
      Nat.mod_eq_of_lt (show 14*C.Q<radix U n by omega),Nat.mod_eq_of_lt (show 3*C.wide<radix U n by omega),
      Nat.mod_eq_of_lt (show C.base+14*C.Q<radix U n by omega),
      Nat.mod_eq_of_lt (show C.base+14*C.Q+3*C.wide<radix U n by omega),
      Nat.mod_eq_of_lt (show C.B+2<radix U n by omega),Nat.mod_eq_of_lt (show C.u+1<radix U n by omega),
      Nat.mod_eq_of_lt (show C.B+2+C.u<radix U n by omega),
      Nat.mod_eq_of_lt (show C.base+6*C.Q+1<radix U n by omega),true_and,and_true]
    omega
  obtain ⟨r98,r99,r100,r101,r102,r103⟩ := more
  have st : Stable s z 103 := fun j hj =>
    (sz _ (by omega)).trans ((sy _ (by omega)).trans (sv _ (by omega)))
  have az := ay.keep (fun j hj hk => sz j (by omega))
  refine ⟨z,.seq ev (.seq ey ez),st,mv,?_⟩
  constructor <;> refine ⟨by decide,?_⟩
  · exact (st _ (by decide)).trans base.2.2
  all_goals cases az
  all_goals first | assumption | (rw [sz _ (by decide)]; assumption)

end XYSort.RAM.Ratio
end

-- Solutions.RatioMath
section
namespace XYSort.RAM.Ratio
open FP MS
variable {Q h B u : ℕ} {x D : ℤ}
def numerator (x D : ℤ) (B u : ℕ) := (2:ℤ)^(u+1)*(2^(B+2)*D+x)

def bound (x D : ℤ) (B : ℕ) := |x| ≤ 2^B*D

noncomputable def answer (x D : ℤ) (u : ℕ) := round ((x:ℝ)/D*2^u)

theorem source_fit (hx : x.natAbs<2^h) (hw : h+2≤Q) : Fits Q x := by
  have lt : |x|<(2:ℤ)^h := by rw [← Int.natCast_natAbs]; exact_mod_cast hx
  have le : (2:ℤ)^h ≤ 2^(Q-1) := pow_le_pow_right₀ (by decide) (by omega)
  exact ⟨(abs_lt.mp (lt.trans_le le)).1.le,(abs_lt.mp (lt.trans_le le)).2⟩

theorem fits_both (hx : x.natAbs<2^h) (hy : D.natAbs<2^h)
    (hw : 2*(h+B+u+5)+5≤Q) :
    Fits Q (2^B*D+x) ∧ Fits Q (2^B*D-x) := by
  have d : (2^B*D).natAbs<2^(h+B) := by
    rw [Int.natAbs_mul,Int.natAbs_pow,show (2:ℤ).natAbs=2 by rfl,pow_add,mul_comm]
    exact Nat.mul_lt_mul_of_pos_right hy (by positivity)
  have e : x.natAbs<2^(h+B) := hx.trans_le (Nat.pow_le_pow_right (by decide) (by omega))
  have lt : (2^B*D).natAbs+x.natAbs<2^(h+B+1) := by rw [pow_succ];omega
  exact ⟨source_fit ((Int.natAbs_add_le _ _).trans_lt lt) (by omega),
    source_fit ((Int.natAbs_sub_le _ _).trans_lt lt) (by omega)⟩

theorem numerator_small (hx : x.natAbs<2^h) (hy : D.natAbs<2^h) (B u : ℕ) :
    (numerator x D B u).toNat < 2^(h+B+u+5) := by
  apply lt_of_le_of_lt (show (numerator x D B u).toNat ≤ (numerator x D B u).natAbs by omega)
  have d : ((2:ℤ)^(B+2)*D).natAbs<2^(h+(B+2)) := by
    rw [Int.natAbs_mul,Int.natAbs_pow,show (2:ℤ).natAbs=2 by rfl,pow_add 2 h,mul_comm]
    exact Nat.mul_lt_mul_of_pos_right hy (by positivity)
  have e : x.natAbs<2^(h+(B+2)) := hx.trans_le (Nat.pow_le_pow_right (by decide) (by omega))
  have lt : (2^(B+2)*D+x).natAbs<2^(h+(B+2)+1) := by
    apply (Int.natAbs_add_le _ _).trans_lt
    rw [pow_succ 2 (h+(B+2))];omega
  rw [numerator,Int.natAbs_mul,Int.natAbs_pow,show (2:ℤ).natAbs=2 by rfl]
  apply (Nat.mul_lt_mul_of_pos_left lt (by positivity)).trans_le
  rw [←pow_add];exact Nat.pow_le_pow_right (by decide) (by omega)

theorem numerator_pos (hy : 0<D) (ok : bound x D B) (u : ℕ) : 0≤numerator x D B u := by
  have l := (abs_le.mp ok).1
  apply mul_nonneg (by positivity)
  have e := mul_le_mul_of_nonneg_right
    (pow_le_pow_right₀ (show (1:ℤ)≤2 by decide) (by omega : B≤B+2)) hy.le
  omega

theorem numerator_answer (hy : 0<D) (ok : bound x D B) (u : ℕ) :
    (((((numerator x D B u).toNat / D.toNat)+1)/2:ℕ):ℤ)=answer x D u+2^(B+u+2) := by
  have pos := numerator_pos hy ok u
  have hD : (D:ℝ)≠0 := by exact_mod_cast hy.ne'
  have eq : 2*((x:ℝ)/D*2^u+((2^(B+u+2):ℤ):ℝ))=
      ((numerator x D B u).toNat:ℝ)/(D.toNat:ℝ) := by
    rw [←Int.cast_natCast,Int.toNat_of_nonneg pos,
      show (D.toNat:ℝ)=(D:ℝ) by rw [←Int.cast_natCast,Int.toNat_of_nonneg hy.le]]
    unfold numerator
    push_cast
    simp only [pow_add,pow_one]
    field_simp
    ring
  rw [answer,←round_add_intCast,round_eq_div,eq,Int.floor_div_natCast,Int.floor_natCast]
  rfl

theorem answer_fit (hy : 0<D) (ok : bound x D B) (u : ℕ) : Fits (B+u+2) (answer x D u) := by
  have hD : 0<(D:ℝ) := by exact_mod_cast hy
  have l : |(x:ℝ)|≤2^B*D := by exact_mod_cast (show |x|≤2^B*D from ok)
  have val : |(x:ℝ)/D*2^u|≤2^(B+u) := by
    rw [abs_mul,abs_div,abs_of_pos hD,abs_of_pos (by positivity : (0:ℝ)<2^u),pow_add]
    exact mul_le_mul_of_nonneg_right ((div_le_iff₀ hD).mpr l) (by positivity)
  have e := abs_sub_round ((x:ℝ)/D*2^u)
  have lt : |(answer x D u:ℝ)|<2^(B+u+1) := by
    unfold answer
    have l : (1:ℝ)≤2^(B+u) := one_le_pow₀ (by norm_num)
    rw [pow_succ]
    rw [abs_le] at e val
    rw [abs_lt];constructor <;> linarith
  have small : |answer x D u| < (2:ℤ)^(B+u+1) := by exact_mod_cast lt
  rw [Fits,show B+u+2-1=B+u+1 by omega]
  exact ⟨(abs_lt.mp small).1.le,(abs_lt.mp small).2⟩

end XYSort.RAM.Ratio
end

-- Solutions.RatioBias
section
namespace XYSort.RAM.Ratio
open FP MS PJ
variable {n N i r : ℕ} {C : Config} {x D : ℤ} {s z : Data}
structure Ready (C : Config) (n : ℕ) (s : Data) (x D : ℤ) : Prop where
  base : Base n s
  args : Pins C s
  vx : Code s C.Q (C.addr 1) x
  vy : Code s C.Q C.base D

def biasTime (C : Config) := copyTime C.Q+combineTime C.Q

variable (U : Program) (X Y : Fin n → ℝ) (tape : ℕ → Fin (radix U n)) (s : Data)
theorem promote_run (h : C.Room (radix U n)) (base : Base n s) (a : Pins C s)
    (hx : x.natAbs<2^C.h) (hy : D.natAbs<2^C.h)
    (vx : Code s C.W C.x x) (vy : Code s C.W C.y D) :
    ∃ z, Exec U X Y tape promote s (copyTime C.Q+copyTime C.Q) z ∧ Stable s z 63 ∧
      Frame s z C.base (2*C.Q) ∧ Ready C n z x D := by
  have lo := h.lo
  have big := h.big
  have src := h.source
  have cx := h.x
  have cy := h.y
  obtain ⟨v,ev,sv,fv,yv⟩ := copy_run U X Y tape s base a.y a.w a.zero a.c a.Q
    (by omega) (by omega) (by omega) (by omega) (by omega) vy (source_fit hy src) (.inl cy)
  have av := a.move sv
  have bv := base_keep base sv
  obtain ⟨z,ez,sz,fz,xz⟩ := copy_run U X Y (dropTape tape (copyTime C.Q)) v bv av.x av.w av.zero av.raw av.Q
    (by omega) (by omega) (by omega) (by unfold Config.addr;omega) (by omega)
    (code_move vx fv (.inl cx)) (source_fit hx src) (.inl (by unfold Config.addr;omega))
  simp only [pow_zero,one_mul] at yv xz
  exact ⟨z,.seq ev ez,stable_trans sv sz le_rfl le_rfl,
    fun j hj => (fz j (by unfold Config.addr;omega)).trans (fv j (by omega)),
    base_keep bv sz,av.move sz,xz,code_move yv fz (.inl (by unfold Config.addr;omega))⟩

theorem bias_run (h : C.Room (radix U n)) (rd : Ready C n s x D) (hy : D.natAbs<2^C.h)
    (shift : Pin s i r) (hr : r<radix U n) :
    ∃ t≤biasTime C, ∃ z, Exec U X Y tape (bias i) s t z ∧ Stable s z 63 ∧
      Frame s z (C.addr 2) (3*C.Q) ∧ Ready C n z x D ∧
      Code z C.Q (C.addr 2) (2^r*D) ∧ Code z C.Q (C.addr 4) (2^r*D+x) := by
  have lo := h.lo
  have big := h.big
  have a := rd.args
  obtain ⟨v,ev,sv,fv,jv⟩ := copy_run U X Y tape s rd.base a.c a.Q shift a.scale a.Q
    (by omega) (by omega) (by omega) (by unfold Config.addr;omega) hr rd.vy
    (source_fit hy (by omega)) (.inl (by unfold Config.addr;omega))
  have av := a.move sv
  have bv := base_keep rd.base sv
  have xv := code_move rd.vx fv (.inl (by unfold Config.addr;omega))
  have yv := code_move rd.vy fv (.inl (by unfold Config.addr;omega))
  obtain ⟨t,ht,z,ez,sz,fz,out⟩ := combine_run U X Y (dropTape tape (copyTime C.Q)) v false bv
    av.scale av.raw av.pos av.Q (by omega) (by omega) (by unfold Config.addr;omega)
    (by unfold Config.addr;omega) (by unfold Config.addr;omega)
    (.inr (by unfold Config.addr;omega)) (.inr (by unfold Config.addr;omega)) jv xv
  refine ⟨_,Nat.add_le_add_left ht _,z,.seq ev ez,stable_trans sv sz le_rfl le_rfl,?_,
    ⟨base_keep bv sz,av.move sz,code_move xv fz (.inl ?_),code_move yv fz (.inl ?_)⟩,
    code_move jv fz (.inl ?_),out⟩
  · exact fun j hj => (fz j (by unfold Config.addr at *;omega)).trans (fv j (by omega))
  all_goals unfold Config.addr;omega

end XYSort.RAM.Ratio
end

-- Solutions.RatioGuard
section
namespace XYSort.RAM.Ratio
open FP MS PJ
variable {n p a : ℕ} {C : Config} {x D : ℤ} {s : Data}
def checkTime (C : Config) := biasTime C+(combineTime C.Q+5)

theorem check_det : ClockDeterministic check := rfl

theorem sign_test (hp : 0<p) (f : Fits p x) (vx : Code s p a x) :
    s.mem (a+(p-1))=0 ↔ 0≤x := by
  have v := vx.bit (show p-1<p by omega)
  rw [high_bits f le_rfl] at v
  split at v <;> omega

variable (U : Program) (X Y : Fin n → ℝ) (tape : ℕ → Fin (radix U n)) (s : Data)
theorem guard_run (h : C.Room (radix U n)) (rd : Ready C n s x D)
    (hx : x.natAbs<2^C.h) (hy : D.natAbs<2^C.h)
    (minus : Code s C.Q (C.addr 3) (2^C.B*D-x)) (plus : Code s C.Q (C.addr 4) (2^C.B*D+x)) :
    ∃ z, Exec U X Y tape (straight guardOps) s 5 z ∧ Stable s z 63 ∧ z.mem=s.mem ∧
      (z.reg 62=0 ↔ bound x D C.B) := by
  have lo := h.lo
  have big := h.big
  have a := rd.args
  have af : C.addr 4<radix U n := by unfold Config.addr;omega
  have bf : C.addr 5<radix U n := by unfold Config.addr;omega
  have eq : (C.addr 4+radix U n-1)%radix U n=C.addr 3+(C.Q-1) :=
    (dec (by unfold Config.addr;omega) af).trans (by unfold Config.addr;omega)
  have eq' : (C.addr 5+radix U n-1)%radix U n=C.addr 4+(C.Q-1) :=
    (dec (by unfold Config.addr;omega) bf).trans (by unfold Config.addr;omega)
  have ml := minus.nat (show C.Q-1<C.Q by omega)
  have pl := plus.nat (show C.Q-1<C.Q by omega)
  obtain ⟨fp,fm⟩ := fits_both hx hy big
  have me := sign_test (by omega) fm minus
  have pe := sign_test (by omega) fp plus
  refine ⟨_,straight_exec U X Y _ _ _,?_,rfl,?_⟩
  · intro j hj
    simp only [guardOps,calculate,Prim.eval,Data.write,if_false,show j≠2 by omega,
      show j≠3 by omega,show j≠62 by omega]
  have one : 1<radix U n := by omega
  simp (config:={decide:=true}) only [guardOps,calculate,Prim.eval,Data.write,Op.eval,if_true,if_false,
    a.pos.get,a.num.get,rd.base.2.1,eq,eq',Nat.mod_eq_of_lt (ml.trans_lt one),Nat.mod_eq_of_lt (pl.trans_lt one),
    Nat.mod_eq_of_lt (show s.mem (C.addr 3+(C.Q-1))+s.mem (C.addr 4+(C.Q-1))<radix U n by omega),
    bound,abs_le]
  omega

theorem check_run (h : C.Room (radix U n)) (rd : Ready C n s x D)
    (hx : x.natAbs<2^C.h) (hy : D.natAbs<2^C.h) :
    ∃ t≤checkTime C, ∃ z, Exec U X Y tape check s t z ∧ Stable s z 63 ∧
      Frame s z (C.addr 2) (3*C.Q) ∧ Ready C n z x D ∧ (z.reg 62=0 ↔ bound x D C.B) := by
  have lo := h.lo
  have big := h.big
  obtain ⟨t,ht,v,ev,sv,fv,rv,jv,pv⟩ := bias_run U X Y tape s h rd hy rd.args.B (by omega)
  have a := rv.args
  obtain ⟨l,hl,y,ey,sy,fy,my⟩ := combine_run U X Y (dropTape tape t) v true rv.base
    a.scale a.raw a.neg a.Q (by omega) (by omega) (by unfold Config.addr;omega)
    (by unfold Config.addr;omega) (by unfold Config.addr;omega)
    (.inr (by unfold Config.addr;omega)) (.inr (by unfold Config.addr;omega)) jv rv.vx
  have ry : Ready C n y x D := ⟨base_keep rv.base sy,a.move sy,
    code_move rv.vx fy (.inl (by unfold Config.addr;omega)),
    code_move rv.vy fy (.inl (by unfold Config.addr;omega))⟩
  have py := code_move pv fy (.inr (by unfold Config.addr;omega))
  obtain ⟨z,ez,sz,mz,test⟩ := guard_run U X Y (dropTape (dropTape tape t) l) y h ry hx hy my py
  refine ⟨_,Nat.add_le_add ht (Nat.add_le_add_right hl _),z,.seq ev (.seq ey ez),
    stable_trans (stable_trans sv sy le_rfl le_rfl) sz le_rfl le_rfl,?_,
    ⟨base_keep ry.base sz,ry.args.move sz,?_,?_⟩,test⟩
  · intro j hj
    rw [mz,fy _ (by unfold Config.addr at *;omega),fv _ hj]
  · exact fun i hi => (congrFun mz _).trans (ry.vx i hi)
  · exact fun i hi => (congrFun mz _).trans (ry.vy i hi)

end XYSort.RAM.Ratio
end

-- Solutions.RatioDividend
section
namespace XYSort.RAM.Ratio
open FP MS PJ
variable {n p a : ℕ} {C : Config} {x D : ℤ} {s : Data}
def dividendTime (C : Config) := biasTime C+copyTime C.Q

theorem code_bits (v : Code s p a x) (pos : 0≤x) (small : x.toNat<2^p) :
    DV.Bits s p a x.toNat := by
  have e : res p x=x.toNat := by
    calc
      _ = res p (x.toNat : ℤ) := by rw [Int.toNat_of_nonneg pos]
      _ = _ := (res_cast _ _).trans (Nat.mod_eq_of_lt small)
  unfold Code at v
  rw [e] at v
  exact v

variable (U : Program) (X Y : Fin n → ℝ) (tape : ℕ → Fin (radix U n)) (s : Data)
theorem dividend_run (h : C.Room (radix U n)) (rd : Ready C n s x D)
    (hx : x.natAbs<2^C.h) (hy : D.natAbs<2^C.h) (pos : 0<D) (ok : bound x D C.B) :
    ∃ t≤dividendTime C, ∃ z, Exec U X Y tape dividend s t z ∧ Stable s z 63 ∧
      Frame s z (C.addr 2) (4*C.Q) ∧ DV.Bits z C.Q (C.addr 5) (numerator x D C.B C.u).toNat ∧
      DV.Bits z C.Q C.base D.toNat := by
  have lo := h.lo
  have big := h.big
  obtain ⟨t,ht,v,ev,sv,fv,rv,_,pv⟩ := bias_run U X Y tape s h rd hy rd.args.off (by omega)
  have small := numerator_small hx hy C.B C.u
  have positive := numerator_pos pos ok C.u
  have fits : Fits C.Q (2^(C.B+2)*D+x) := by
    let y := (2:ℤ)^(C.B+2)*D+x
    have l : 0≤y := by
      have := numerator_pos pos ok 0
      change 0≤(2:ℤ)^(0+1)*y at this
      norm_num at this
      omega
    have e : y.natAbs≤(numerator x D C.B C.u).toNat := by
      have : y≤(2:ℤ)^(C.u+1)*y :=
        le_mul_of_one_le_left l (one_le_pow₀ (by decide))
      change y≤numerator x D C.B C.u at this
      omega
    exact source_fit (e.trans_lt small) (by omega)
  have a := rv.args
  obtain ⟨z,ez,sz,fz,vx⟩ := copy_run U X Y (dropTape tape t) v rv.base a.pos a.Q a.by2 a.num a.Q
    (by omega) (by omega) (by unfold Config.addr;omega) (by unfold Config.addr;omega) (by omega)
    pv fits (.inl (by unfold Config.addr;omega))
  have vy := code_move rv.vy fz (.inl (by unfold Config.addr;omega))
  refine ⟨_,Nat.add_le_add_right ht _,z,.seq ev ez,stable_trans sv sz le_rfl le_rfl,?_,
    code_bits vx positive (small.trans_le (Nat.pow_le_pow_right (by decide) (by omega))),
    code_bits vy pos.le ((show D.toNat≤D.natAbs by omega).trans_lt
      (hy.trans_le (Nat.pow_le_pow_right (by decide) (by omega))))⟩
  exact fun j hj => (fz _ (by unfold Config.addr at *;omega)).trans (fv _ (by omega))

theorem divOps_run (h : C.Room (radix U n)) (base : Base n s) (a : Pins C s) :
    ∃ z, Exec U X Y tape (straight divOps) s 7 z ∧ Stable s z 63 ∧ z.mem=s.mem ∧ DV.Input C.L n z := by
  have lo := h.lo
  have big := h.big
  have hd := h.large.2.1
  let z := calculate U X Y tape s divOps
  have sz : Stable s z 63 := by
    intro j hj
    simp only [z,divOps,calculate,Prim.eval,Data.write,if_false,show j≠48 by omega,show j≠49 by omega,
      show j≠50 by omega,show j≠51 by omega,show j≠52 by omega,show j≠53 by omega,show j≠54 by omega]
  have regs : z.reg 48=C.addr 14 ∧ z.reg 49=C.tables ∧ z.reg 50=C.d ∧ z.reg 51=C.Q ∧
      z.reg 52=C.addr 5 ∧ z.reg 53=C.base ∧ z.reg 54=C.addr 6 := by
    simp (config:={decide:=true}) only [z,divOps,calculate,Prim.eval,Data.write,Op.eval,if_true,if_false,
      a.a.get,a.tab.get,a.d.get,a.Q.get,a.num.get,a.c.get,a.e.get,base.2.2,add_zero,and_self,
      Nat.mod_eq_of_lt (show C.addr 14<radix U n by unfold Config.addr;omega),
      Nat.mod_eq_of_lt (show C.tables<radix U n by unfold Config.tables Config.addr;omega),
      Nat.mod_eq_of_lt (show C.d<radix U n by omega),Nat.mod_eq_of_lt (show C.Q<radix U n by omega),
      Nat.mod_eq_of_lt (show C.addr 5<radix U n by unfold Config.addr;omega),
      Nat.mod_eq_of_lt (show C.base<radix U n by omega),
      Nat.mod_eq_of_lt (show C.addr 6<radix U n by unfold Config.addr;omega)]
  obtain ⟨a,m,d,p,x,y,e⟩ := regs
  exact ⟨z,straight_exec U X Y _ _ _,sz,rfl,base_keep base sz,a,m,d,p,x,y,e⟩

end XYSort.RAM.Ratio
end

-- Solutions.RatioDivider
section
namespace XYSort.RAM.Ratio
open FP MS PJ
variable {n : ℕ} {C : Config} {x D : ℤ} {s : Data}
def dividerTime (C : Config) := 7+2*DV.divCost C.K C.d

theorem divider_det (K : ℕ) : ClockDeterministic (divider K) :=
  Bool.and_eq_true_iff.mpr ⟨rfl,Bool.and_eq_true_iff.mpr ⟨DV.divide_det _,DV.adjust_det⟩⟩

theorem recover_low {q p a m : ℕ} (hm : m<2^q) (hp : p≤q) (v : DV.Bits s q a m)
    (eq : (m:ℤ)=x+2^p) : Code s p a x := by
  have code : Code s q a (m:ℤ) := by
    unfold Code
    rw [res_cast,Nat.mod_eq_of_lt hm]
    exact v
  have le := code.low hp
  have e : res p (m:ℤ)=res p x := by rw [eq,res,res,Int.add_emod_right]
  unfold Code at le
  rw [e] at le
  exact le

variable (U : Program) (X Y : Fin n → ℝ) (tape : ℕ → Fin (radix U n)) (s : Data)
set_option maxHeartbeats 950000 in
theorem divider_run (h : C.Room (radix U n)) (base : Base n s) (a : Pins C s)
    (hx : x.natAbs<2^C.h) (hy : D.natAbs<2^C.h) (pos : 0<D) (ok : bound x D C.B)
    (vx : DV.Bits s C.Q (C.addr 5) (numerator x D C.B C.u).toNat)
    (vy : DV.Bits s C.Q C.base D.toNat) :
    ∃ t≤dividerTime C, ∃ z, Exec U X Y tape (divider C.K) s t z ∧ Stable s z 63 ∧
      Frame s z (C.addr 6) (C.stop-C.addr 6) ∧
      Code z (C.B+C.u+2) (C.addr 6+1) (answer x D C.u) := by
  obtain ⟨v,ev,sv,mv,input⟩ := divOps_run U X Y tape s h base a
  have big := h.big
  have sm := numerator_small hx hy C.B C.u
  have sy : D.toNat<2^(C.h+C.B+C.u+5) :=
    (show D.toNat≤D.natAbs by omega).trans_lt (hy.trans_le (Nat.pow_le_pow_right (by decide) (by omega)))
  have xv : DV.Bits v C.Q (C.addr 5) (numerator x D C.B C.u).toNat :=
    fun j hj => (congrFun mv _).trans (vx j hj)
  have yv : DV.Bits v C.Q C.base D.toNat := fun j hj => (congrFun mv _).trans (vy j hj)
  obtain ⟨t,ht,y,ey,ky,fy,ry,quot,_⟩ := DV.divide_ready U X Y (dropTape tape 7) v h.ok input
    (by omega : 0<D.toNat) sm sy big xv yv
  let r := (numerator x D C.B C.u).toNat/D.toNat
  have add : r+1<2^C.Q := by
    have cap := Nat.pow_lt_pow_right (by decide : 1<2) (by omega : C.h+C.B+C.u+5<C.Q)
    have le : r≤(numerator x D C.B C.u).toNat := Nat.div_le_self _ _
    omega
  obtain ⟨l,hl,z,ez,kz,out⟩ := DV.adjust_correct U X Y (dropTape (dropTape tape 7) t) y h.ok ry add quot
  have budget : 3*C.L.budget≤DV.divCost C.K C.d := by
    change 3*C.L.budget≤DV.divCost C.L.K C.L.d
    have := DV.div_cost h.ok
    omega
  have lag : t+l≤2*DV.divCost C.K C.d := by
    change t≤DV.divCost C.K C.d at ht
    omega
  have st := stable_trans sv ky le_rfl le_rfl
  refine ⟨_,Nat.add_le_add_left lag _,z,.seq ev (.seq ey ez),
    stable_trans st kz.reg le_rfl (by decide),?_,
    recover_low (q:=C.Q) ((Nat.div_le_self (r+1) 2).trans_lt add) (by omega) out
      (numerator_answer pos ok C.u)⟩
  exact fun j hj => (kz.mem _ hj).trans ((fy _ hj).trans (congrFun mv _))

end XYSort.RAM.Ratio
end

-- Solutions.RatioFinish
section
namespace XYSort.RAM.Ratio
open FP MS PJ
variable {n : ℕ} {C : Config} {x D : ℤ} {s z : Data}
def finishTime (C : Config) := dividendTime C+(dividerTime C+copyTime C.p)

theorem finish_det (K : ℕ) : ClockDeterministic (finish K) :=
  Bool.and_eq_true_iff.mpr ⟨rfl,Bool.and_eq_true_iff.mpr ⟨divider_det _,rfl⟩⟩

def Outside (C : Config) (s z : Data) :=
  ∀ i, i<C.base ∨ C.stop≤ i → i<C.out ∨ C.out+C.p≤ i → z.mem i=s.mem i

theorem Config.Room.lower {N : ℕ} (h : C.Room N) : C.base+14*C.Q≤C.stop :=
  (Nat.le_add_right _ (3*C.wide)).trans (Nat.le_add_right _ (2*((2*C.K)*(2*C.K))))

variable (U : Program) (X Y : Fin n → ℝ) (tape : ℕ → Fin (radix U n)) (s : Data)
theorem finish_run (h : C.Room (radix U n)) (rd : Ready C n s x D)
    (hx : x.natAbs<2^C.h) (hy : D.natAbs<2^C.h) (pos : 0<D) (ok : bound x D C.B) :
    ∃ t≤finishTime C, ∃ z, Exec U X Y tape (finish C.K) s t z ∧ Stable s z 63 ∧
      Outside C s z ∧ Code z C.p C.out (answer x D C.u) := by
  obtain ⟨t,ht,v,ev,sv,fv,vx,vy⟩ := dividend_run U X Y tape s h rd hx hy pos ok
  obtain ⟨l,hl,y,ey,sy,fy,ans⟩ := divider_run U X Y (dropTape tape t) v h (base_keep rd.base sv)
    (rd.args.move sv) hx hy pos ok vx vy
  have ky := stable_trans sv sy le_rfl le_rfl
  have a := rd.args.move ky
  have low := h.lower
  have cap := h.cap
  have big := h.big
  have dest := h.dest
  have out := h.out
  obtain ⟨z,ez,sz,fz,bits⟩ := copy_run U X Y (dropTape (dropTape tape t) l) y
    (base_keep rd.base ky) a.val a.short a.zero a.out a.p (by omega) (by omega)
    (by unfold Config.addr;omega) (by omega) (by omega) ans (answer_fit pos ok C.u)
    (.inr (by unfold Config.addr;omega))
  simp only [pow_zero,one_mul] at bits
  refine ⟨_,Nat.add_le_add ht (Nat.add_le_add_right hl _),z,.seq ev (.seq ey ez),
    stable_trans ky sz le_rfl le_rfl,?_,bits⟩
  intro j hj hp
  rw [fz _ hp,fy _ (by unfold Config.addr;omega),fv _ (by unfold Config.addr;omega)]

theorem branch_run (h : C.Room (radix U n)) (rd : Ready C n s x D)
    (hx : x.natAbs<2^C.h) (hy : D.natAbs<2^C.h) (pos : 0<D) (test : s.reg 62=0 ↔ bound x D C.B) :
    ∃ t≤finishTime C+3, ∃ z, Exec U X Y tape (branch C.K) s t z ∧ Stable s z 109 ∧
      Outside C s z ∧ (z.reg 109=0 ↔ bound x D C.B) ∧
      (bound x D C.B → Code z C.p C.out (answer x D C.u)) := by
  by_cases ok : bound x D C.B
  · obtain ⟨t,ht,y,ey,sy,fy,ans⟩ := finish_run U X Y (dropTape tape 1) s h rd hx hy pos ok
    let z := y.write (radix U n) 109 0
    have ez : Exec U X Y (dropTape (dropTape tape 1) t) (.const 109 0) y 1 z := .prim _
    refine ⟨1+(t+1),by omega,z,.ifTrue (by rw [test.mpr ok];omega) (.seq ey ez),
      ?_,fy,⟨fun _ => ok,fun _ => Nat.zero_mod _⟩,fun _ => ans⟩
    intro j hj
    exact (show z.reg j=y.reg j from if_neg (by omega)).trans (sy _ (by omega))
  · have no := mt test.mp ok
    have big := h.big
    have lo := h.lo
    have flag : (s.write (radix U n) 109 1).reg 109=1 := Nat.mod_eq_of_lt (by omega)
    refine ⟨3,by omega,s.write (radix U n) 109 1,.ifFalse (by rw [rd.base.2.2];omega) (.prim _),
      ?_,fun _ _ _ => rfl,by rw [flag];simp [ok],fun yes => absurd yes ok⟩
    intro j hj
    exact if_neg (by omega)

end XYSort.RAM.Ratio
end

-- Solutions.RatioRun
section
namespace XYSort.RAM.Ratio
open FP MS PJ
theorem run_det (K : ℕ) : ClockDeterministic (run K) :=
  Bool.and_eq_true_iff.mpr ⟨setup_det _,Bool.and_eq_true_iff.mpr ⟨rfl,
    Bool.and_eq_true_iff.mpr ⟨check_det,Bool.and_eq_true_iff.mpr ⟨rfl,
      Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨finish_det _,rfl⟩,rfl⟩⟩⟩⟩⟩

variable {n : ℕ} (U : Program) (X Y : Fin n → ℝ) (tape : ℕ → Fin (radix U n)) (s : Data)
set_option maxHeartbeats 1200000 in
theorem run_correct (C : Config) (h : C.Room (radix U n)) (base : Base n s) (a : C.Args s)
    (x D : ℤ) (dx : x.natAbs<2^C.h) (dD : D.natAbs<2^C.h) (pos : 0<D)
    (vx : Code s C.W C.x x) (vd : Code s C.W C.y D) :
    ∃ t≤C.time, ∃ z, Exec U X Y tape (run C.K) s t z ∧ Stable s z 109 ∧
      (∀ i, i<C.base ∨ C.stop≤ i → i<C.out ∨ C.out+C.p≤ i → z.mem i=s.mem i) ∧
      (z.reg 109=0 ↔ |x|≤2^C.B*D) ∧ (|x|≤2^C.B*D →
        Code z C.p C.out (round ((x:ℝ)/D*2^C.u))) := by
  obtain ⟨v,ev,sv,mv,av⟩ := setup_run U X Y tape s h base a
  let τ := dropTape tape (setupTime C)
  have xv : Code v C.W C.x x := fun i hi => (congrFun mv _).trans (vx i hi)
  have dv : Code v C.W C.y D := fun i hi => (congrFun mv _).trans (vd i hi)
  obtain ⟨y,ey,sy,fy,ry⟩ := promote_run U X Y τ v h (base_keep base sv) av dx dD xv dv
  let σ := dropTape τ (copyTime C.Q+copyTime C.Q)
  obtain ⟨l,hl,w,ew,sw,fw,rw,flags⟩ := check_run U X Y σ y h ry dx dD
  obtain ⟨t,ht,z,ez,sz,fz,test,out⟩ := branch_run U X Y (dropTape σ l) w h rw dx dD pos flags
  refine ⟨setupTime C+(copyTime C.Q+copyTime C.Q+(l+t)),?_,z,
    .seq ev (.seq ey (.seq ew ez)),?_,?_,test,out⟩
  · have := h.large.2.1
    unfold checkTime biasTime combineTime copyTime tabTime at hl
    unfold finishTime dividendTime dividerTime biasTime combineTime copyTime tabTime at ht
    unfold setupTime powerTime GB.logLen copyTime tabTime Config.time
    omega
  · intro j hj
    rw [sz _ hj,sw _ (by omega),sy _ (by omega),sv _ (by omega)]
  · have := h.lower
    intro j hj hp
    rw [fz _ hj hp,fw _ (by unfold Config.addr;omega),fy _ (by omega),mv]

end XYSort.RAM.Ratio
end

-- Solutions.PColTrial
section
namespace XYSort.RAM.PCols
open MS FP Fast Finset Filter
open scoped Classical
variable {n K k q W M N : ℕ} {s z : Data} {D : Model n M k} {i : Fin D.F.ℓ}
structure Trial where
  K : ℕ
  q : ℕ
  W : ℕ
  B : ℕ
  u : ℕ
  p : ℕ
  out : ℕ
  base : ℕ

namespace Trial
variable {T : Trial}
def addr (T : Trial) (i : Fin D.F.ℓ) (r : Fin (D.draws i)) (x : Fin (D.F.q i)) :=
  T.out+r.val*(D.F.q i*T.p)+x.val*T.p

noncomputable def config (T : Trial) (i : Fin D.F.ℓ) (act : D.live (D.id i))
    (r : Fin (D.draws i)) (j : Fin k) (x : Fin (D.F.q i)) : Ratio.Config :=
  ⟨T.K,ratioHeight n T.q,T.B,T.u,T.W,T.p,
    311*n^5+(D.index i act r).val*(k*T.W)+j.val*T.W,
    300*n^5+k*T.W,T.addr (D:=D) i r x,T.base⟩

structure Room (T : Trial) (D : Model n M k) (i : Fin D.F.ℓ) (N : ℕ) : Prop where
  sp : Space D N
  ratio : ratioRoom n T.K N
  len : D.F.q i≤n^2
  width : 0<k → T.W≤n ∧ ratioHeight n T.q+2≤T.W ∧ (T.W:ℝ)≤(n:ℝ)^(4/5:ℝ)
  bound : (T.p:ℝ)≤(n:ℝ)^(4/5:ℝ)
  small : T.p≤n
  precision : T.B+T.u+2≤T.p
  beginAt : n^6≤T.out
  dest : T.out+D.draws i*D.F.q i*T.p≤T.base
  cap : T.base+n<N

structure Args (T : Trial) (D : Model n M k) (i : Fin D.F.ℓ) (s : Data) : Prop where
  idx : s.reg 180=i.val
  out : s.reg 181=T.out
  p : s.reg 182=T.p
  B : s.reg 183=T.B
  u : s.reg 184=T.u
  base : s.reg 185=T.base
  draws : s.reg 186=D.draws i
  cols : s.reg 187=D.F.q i
  id : s.reg 188=D.id i
  h : s.reg 191=ratioHeight n T.q
  kreg : s.reg 192=k
  w : s.reg 193=T.W

def Saved (s z : Data) (b : ℕ) := ∀ j, j<2 ∨ j=9 ∨ b<j ∧ j≠190 → z.reg j=s.reg j

theorem Saved.base {b : ℕ} (h : Saved s z b) (bs : Base n s) : Base n z :=
  ⟨(h _ (by omega)).trans bs.1,(h _ (by omega)).trans bs.2.1,(h _ (by omega)).trans bs.2.2⟩

theorem Args.keep {b : ℕ} (h : Args T D i s) (st : Saved s z b) (hb : b≤176) : Args T D i z := by
  cases h;constructor <;> (rw [st _ (by omega)];assumption)

theorem Room.endpos (h : Room T D i N) (r : Fin (D.draws i)) (x : Fin (D.F.q i)) :
    T.addr (D:=D) i r x + T.p≤T.base := by
  have := extent (w:=T.p) r x
  have := h.dest
  unfold addr;omega

theorem Room.ratio_ok (h : Room T D i N) (act : D.live (D.id i))
    (r : Fin (D.draws i)) (j : Fin k) (x : Fin (D.F.q i)) :
    let C := T.config (D:=D) i act r j x
    C.Room N ∧ C.stop≤T.base+n ∧ C.time≤perEntry n := by
  have pos : 0<k := Nat.zero_lt_of_lt j.isLt
  obtain ⟨w,high,lo⟩ := h.width pos
  have den := (power_limit h.sp.hn h.sp.pivots (fun _ => w)).2.1 pos
  have nh := (power_limit h.sp.hn h.sp.pivots (fun _ => w)).2.2
  have numerator : D.total*k*T.W≤n^5 :=
    (Nat.mul_le_mul (Nat.mul_le_mul (D.bound h.sp.bounds) h.sp.pivots) w).trans_eq (by ring)
  have span := (extent (w:=T.W) (D.index i act r) j).trans numerator
  have := h.dest;have := h.beginAt
  refine h.ratio (T.config (D:=D) i act r j x) rfl high h.precision lo h.bound ?_ ?_ (h.endpos r x) h.cap
  · dsimp only [config];omega
  · dsimp only [config];omega

theorem Room.front (h : Room T D i N) : 5000*n^5≤n^6 ∧ n^6≤T.out ∧ T.out≤T.base ∧ T.base+n<N :=
  ⟨(power_limit h.sp.hn h.sp.pivots (fun pos => (h.width pos).1)).2.2,
    h.beginAt,(Nat.le_add_right _ _).trans h.dest,h.cap⟩

end Trial
end XYSort.RAM.PCols
end

-- Solutions.PColEffect
section
namespace XYSort.RAM.PCols
open MS FP Finset
variable {n k M : ℕ} {D : Model n M k} {i : Fin D.F.ℓ} {s z v : Data}
namespace Trial
variable {T : Trial}
abbrev Mask (D : Model n M k) (i : Fin D.F.ℓ) := Fin k → Fin (D.draws i) → Prop

def Target (D : Model n M k) (i : Fin D.F.ℓ) (P : Mask D i)
    (r : Fin (D.draws i)) (x : Fin (D.F.q i)) :=
  ∃ j, P j r ∧ D.block j=D.id i ∧ D.column j=x.val

def Fits (T : Trial) (D : Model n M k) (i : Fin D.F.ℓ) (P : Mask D i) :=
  ∀ r x, Target D i P r x → |D.F.sampled D.y i r x|≤(2:ℝ)^T.B

def Writes (T : Trial) (D : Model n M k) (i : Fin D.F.ℓ) (P : Mask D i)
    (z : Data) :=
  ∀ r x, Target D i P r x → Code z T.p (T.addr (D:=D) i r x)
      (round (D.F.sampled D.y i r x*2^T.u))

structure Effect (T : Trial) (D : Model n M k) (i : Fin D.F.ℓ)
    (s z : Data) (P : Mask D i) : Prop where
  frame : ∀ j, (j<T.base ∨ T.base+n≤j) →
    (∀ r x, Target D i P r x → j<T.addr (D:=D) i r x ∨ T.addr (D:=D) i r x+T.p≤j) →
      z.mem j=s.mem j
  flag : z.reg 190=0 ↔ s.reg 190=0 ∧ T.Fits D i P
  code : z.reg 190=0 → T.Writes D i P z

variable {P Q R : Mask D i} {N : ℕ}
theorem Effect.low (e : Effect T D i s z P) (h : T.Room D i N)
    (j) (hj : j<n^6) : z.mem j=s.mem j := by
  have := h.front
  exact e.frame _ (by omega) (fun r x _ => .inl (by unfold addr;omega))

theorem Effect.id (eq : z.mem=s.mem) (flag : z.reg 190=s.reg 190)
    (empty : ∀ r x, ¬Target D i P r x) : Effect T D i s z P := by
  refine ⟨fun _ _ _ => congrFun eq _,?_,fun _ r x a => (empty r x a).elim⟩
  rw [flag];exact ⟨fun a => ⟨a,fun r x t => (empty r x t).elim⟩,And.left⟩

theorem Effect.keep (e : Effect T D i s z P) (h : T.Room D i N) (r x)
    (no : ¬ Target D i P r x) (y : ℤ)
    (code : Code s T.p (T.addr (D:=D) i r x) y) : Code z T.p (T.addr (D:=D) i r x) y := by
  intro l hl
  have := h.endpos r x
  rw [e.frame _ (.inl (by omega)) ?_]
  · exact code l hl
  intro r' x' a
  have diff : (r,x)≠(r',x') := by rintro he;cases he;exact no a
  have z := Grid.row_free T.out T.p (D.draws i) (le_refl (D.F.q i)) r x r' x' diff
  change T.addr (D:=D) i r x + T.p≤T.addr (D:=D) i r' x' ∨
    T.addr (D:=D) i r' x'+T.p≤T.addr (D:=D) i r x at z
  omega

theorem Effect.chain (a : Effect T D i s v P) (b : Effect T D i v z Q) (h : T.Room D i N)
    (union : ∀ r x, Target D i R r x ↔ Target D i P r x ∨ Target D i Q r x) :
    Effect T D i s z R := by
  refine ⟨?_,?_,?_⟩
  · intro j hj out
    rw [b.frame j hj (fun r x t => out r x ((union _ _).mpr (.inr t))),
        a.frame j hj (fun r x t => out r x ((union _ _).mpr (.inl t)))]
  · rw [b.flag,a.flag]
    exact ⟨fun ⟨⟨zero,p⟩,q⟩ => ⟨zero,fun r x t => ((union r x).mp t).elim (p r x) (q r x)⟩,
      fun ⟨zero,p⟩ => ⟨⟨zero,fun r x t => p r x ((union _ _).mpr (.inl t))⟩,
        fun r x t => p r x ((union _ _).mpr (.inr t))⟩⟩
  · intro zero r x t
    by_cases z : Target D i Q r x
    · exact b.code zero r x z
    exact b.keep h r x z _ (a.code (b.flag.mp zero).1 r x (((union _ _).mp t).resolve_right z))

theorem Effect.union (a : Effect T D i s v P) (b : Effect T D i v z Q) (h : T.Room D i N)
    (eq : ∀ j r, R j r ↔ P j r ∨ Q j r) : Effect T D i s z R := by
  apply a.chain b h
  intro r x
  constructor
  · rintro ⟨j,p,m,c⟩
    exact ((eq j r).mp p).imp (fun u => ⟨j,u,m,c⟩) (fun u => ⟨j,u,m,c⟩)
  · rintro (⟨j,p,m,c⟩|⟨j,p,m,c⟩)
    · exact ⟨j,(eq _ _).mpr (.inl p),m,c⟩
    · exact ⟨j,(eq _ _).mpr (.inr p),m,c⟩

theorem Effect.move (a : Effect T D i s z P) (h : T.Room D i N)
    {d L} (values : DataAt s D T.W d L) : DataAt z D T.W d L := by
  have hn := h.sp.hn
  obtain ⟨_,le,hi⟩ := power_limit hn h.sp.pivots (fun p => (h.width p).1)
  refine ⟨values.ready.move h.sp (fun j lo hh => a.low h _ (by omega)),?_,?_⟩
  · intro pos j hj
    have := le pos
    exact (a.low h _ (by omega)).trans (values.den pos j hj)
  · apply rect_move _ _ values.numbers
    intro j lo hh
    have lim : D.total*k*T.W≤n^5 := by
      by_cases pos : 0<k
      · exact (Nat.mul_le_mul (Nat.mul_le_mul (D.bound h.sp.bounds) h.sp.pivots)
          (h.width pos).1).trans_eq (by ring)
      simp [show k=0 by omega]
    exact a.low h _ (by omega)

end Trial
end XYSort.RAM.PCols
end

-- Solutions.PColMix
section
namespace XYSort.RAM.PCols
open MS FP WLS Trial Finset BlockDraw Cut Cut.Columns Blocks
open scoped Classical
variable {n M k l : ℕ}
structure Compatible (D : Model n M k) (i : Fin D.F.ℓ)
    (G : Matrix (Fin (D.draws i)) (Fin (D.F.q i)) ℤ) : Prop where
  zero : ∀ r x, Target D i (fun _ _ => True) r x → G r x=0
  eq : ∀ r x, ¬ Target D i (fun _ _ => True) r x → D.F.sampled D.y i r x=(G r x:ℝ)

theorem Compatible.fits {D : Model n M k} {i : Fin D.F.ℓ}
    {G : Matrix (Fin (D.draws i)) (Fin (D.F.q i)) ℤ}
    (h : Compatible D i G) (T : Trial) :
    Block.FitsInput (D.F.sampled D.y i) T.B ↔
      (∀ r x, |G r x|≤(2:ℤ)^T.B) ∧ T.Fits D i (fun _ _ => True) := by
  constructor
  · intro ok
    refine ⟨fun r x => ?_,fun r x _ => ok r x⟩
    by_cases a : Target D i (fun _ _ => True) r x
    · rw [h.zero r x a,abs_zero];positivity
    have := ok r x
    rw [h.eq r x a] at this;exact_mod_cast this
  · rintro ⟨ok,good⟩ r x
    by_cases a : Target D i (fun _ _ => True) r x
    · exact good r x a
    rw [h.eq r x a];exact_mod_cast ok r x

variable {G : Type} {good : Finset (Fin M)}
    {A : Plan M G} {c : Fin M → G → ℤ}
    {R : RowPartition (A.kept n (Hpar n) good) (A.block (Hpar n)) l}
    {e : Order A n} {y : (physical n A c R e).Tape n}
    {rank : A.P → ℕ}
local notation "D" => (model n A c R e y rank)
theorem model_hit (i : Fin l) :
    AllBlocks.active A n (R.id i)=true ↔ (D).live ((D).id i) := by
  rw [AllBlocks.active,decide_eq_true_iff]
  constructor
  · rintro ⟨j,h⟩
    refine ⟨(A.P.orderIsoOfFin rfl).symm j,?_⟩
    change A.block (Hpar n) ((A.P.orderIsoOfFin rfl) ((A.P.orderIsoOfFin rfl).symm j))=R.id i
    rwa [OrderIso.apply_symm_apply]
  · rintro ⟨j,h⟩
    exact ⟨A.P.orderIsoOfFin rfl j,h⟩

set_option maxHeartbeats 800000 in
theorem compatible (i : Fin l) : Compatible D i (GCols.gapMatrix n A c R e y i) := by
  constructor
  · rintro r x ⟨j,_,same,hx⟩
    obtain ⟨x',eq,col⟩ := model_columns (rank:=rank) (y:=y) i j same
    have eq' : x=x' := Fin.ext (hx.symm.trans eq.symm)
    subst x
    change GCols.gapInt A n digitRounds c (R.row i (y i r)) ((e (R.id i)).symm x').val=0
    rw [col,GCols.gapInt_pivot]
  intro r x no
  have hn (j : A.P) : ((e (R.id i)).symm x).val≠Sum.inl j := by
    intro hx
    let u := (A.P.orderIsoOfFin rfl).symm j
    have hu : A.P.orderIsoOfFin rfl u=j := OrderIso.apply_symm_apply _ _
    have same : (D).block u=R.id i := by
      change A.block (Hpar n) (A.P.orderIsoOfFin rfl u)=R.id i
      rw [hu]
      exact (congrArg (A.coordBlock (Hpar n)) hx.symm).trans (A.coordBlock_eq ((e (R.id i)).symm x).property)
    obtain ⟨x',eq,col⟩ := model_columns (rank:=rank) (y:=y) i u same
    rw [hu] at col
    have eq' : x=x' := (e _).symm.injective (Subtype.ext (hx.trans col.symm))
    exact no ⟨u,trivial,same,eq.symm.trans (congrArg Fin.val eq'.symm)⟩
  change ((physical n A c R e).F i (y i r) x:ℝ)=_
  erw [physical_eq,GCols.gapInt_eq hn]
  rfl

end XYSort.RAM.PCols
end

-- Solutions.PColRow
section
namespace XYSort.RAM.PCols.Trial
open MS FP Finset
variable {n k M : ℕ} {D : Model n M k} {i : Fin D.F.ℓ} {s z : Data}
    {T : Trial} {j : Fin k} {x : Fin (D.F.q i)} {r : Fin (D.draws i)}
structure Loop (s : Data) (D : Model n M k) (i : Fin D.F.ℓ) (j : Fin k)
    (x : Fin (D.F.q i)) : Prop where
  pivot : s.reg 160=1+j.val
  off : s.reg 161=1+D.off i.val
  power : s.reg 162=n^5
  column : s.reg 163=1+x.val

theorem pred_mod {a N : ℕ} (ha : a<N) : (1+a+N-1)%N=a := by
  rw [show 1+a+N-1=a+N by omega,Nat.add_mod_right,Nat.mod_eq_of_lt ha]

variable (U : Program) (X Y : Fin n → ℝ) (tape : ℕ → Fin (radix U n)) (s : Data)
set_option maxHeartbeats 2500000 in
set_option maxRecDepth 4200 in
theorem rowOps_run (h : T.Room D i (radix U n)) (b : Base n s) (a : Args T D i s)
    (act : D.live (D.id i)) (lp : Loop s D i j x) (idx : s.reg 164=1+r.val) :
    ∃ z, Exec U X Y tape (straight rowOps) s 26 z ∧ Stable s z 109 ∧ z.mem=s.mem ∧
      (T.config (D:=D) i act r j x).Args z := by
  have jk := j.isLt
  have pos : 0<k := Nat.zero_lt_of_lt jk
  have pw := h.width pos
  have hl := h.precision
  have hn := h.sp.hn;have := h.sp.pivots;have := h.sp.bounds.num
  have := h.sp.small;have := h.sp.high;have := h.sp.rad;have := h.len
  have := h.front;have := h.small
  have le := D.step_le i act
  have := D.bound h.sp.bounds
  have rr := r.isLt
  have u := power_limit hn h.sp.pivots (fun _ => pw.1)
  have v := extent (w:=T.W) (D.index i act r) j
  have lim : D.total*k*T.W≤n^5 :=
    (Nat.mul_le_mul (Nat.mul_le_mul (D.bound h.sp.bounds) h.sp.pivots) pw.1).trans_eq (by ring)
  change (D.off i.val+r.val)*(k*T.W)+j.val*T.W+T.W≤D.total*k*T.W at v
  have o := h.endpos r x; unfold addr at o
  have f := (Nat.mul_le_mul h.len h.small).trans_eq (show n^2*n=n^3 by ring)
  have nz := Nat.le_self_pow (by decide : 2≠0) n
  have lo := Nat.pow_le_pow_right (by omega : 0<n) (by decide : 3≤4)
  have f0 : j.val<radix U n := by omega
  have f1 : D.off i.val<radix U n := by omega
  have f2 : x.val<radix U n := by omega
  have f3 : r.val<radix U n := by omega
  have f4 : D.off i.val+r.val<radix U n := by omega
  have f5 : k*T.W<radix U n := by omega
  have f6 : (D.off i.val+r.val)*(k*T.W)<radix U n := by omega
  have f7 : j.val*T.W<radix U n := by omega
  have f8 : 311<radix U n := by omega
  have f9 : 311*n^5<radix U n := by omega
  have f10 : 311*n^5+(D.off i.val+r.val)*(k*T.W)<radix U n := by omega
  have f11 : 311*n^5+(D.off i.val+r.val)*(k*T.W)+j.val*T.W<radix U n := by omega
  have f12 : 300<radix U n := by omega
  have f13 : 300*n^5<radix U n := by omega
  have f14 : 300*n^5+k*T.W<radix U n := by omega
  have f15 : D.F.q i*T.p<radix U n := by omega
  have f16 : r.val*(D.F.q i*T.p)<radix U n := by omega
  have f17 : x.val*T.p<radix U n := by omega
  have f18 : T.out+r.val*(D.F.q i*T.p)<radix U n := by omega
  have f19 : T.out+r.val*(D.F.q i*T.p)+x.val*T.p<radix U n := by omega
  have f20 : T.W<radix U n := by omega
  have f21 : T.B<radix U n := by omega
  have f22 : T.u<radix U n := by omega
  have f23 : T.p<radix U n := by omega
  have f24 : T.base<radix U n := by omega
  have f25 : ratioHeight n T.q<radix U n := by omega
  let z := calculate U X Y tape s rowOps
  refine ⟨z,straight_exec U X Y _ _ _,?_,rfl,?_⟩
  · intro l hl
    simp only [z,rowOps,calculate,Prim.eval,Data.write,if_false,
      show l≠2 by omega,show l≠3 by omega,show l≠4 by omega,
      show l≠5 by omega,show l≠6 by omega,show l≠7 by omega,
      show l≠81 by omega,show l≠82 by omega,show l≠86 by omega,
      show l≠80 by omega,show l≠83 by omega,show l≠84 by omega,
      show l≠85 by omega,show l≠87 by omega,show l≠88 by omega]
  · constructor <;> simp (config:={decide:=true}) only [rowOps,calculate,Prim.eval,Data.write,Op.eval,if_true,if_false,
      z,config,addr,
      Model.index,b.2.1,b.2.2,
      lp.pivot,lp.off,lp.power,
      lp.column,idx,a.kreg,
      a.w,a.cols,a.out,
      a.p,a.B,a.u,
      a.base,a.h,add_zero,
      pred_mod f0,pred_mod f1,pred_mod f2,
      pred_mod f3,Nat.mod_eq_of_lt f0,Nat.mod_eq_of_lt f1,
      Nat.mod_eq_of_lt f2,Nat.mod_eq_of_lt f3,Nat.mod_eq_of_lt f4,
      Nat.mod_eq_of_lt f5,Nat.mod_eq_of_lt f6,Nat.mod_eq_of_lt f7,
      Nat.mod_eq_of_lt f8,Nat.mod_eq_of_lt f9,Nat.mod_eq_of_lt f10,
      Nat.mod_eq_of_lt f11,Nat.mod_eq_of_lt f12,Nat.mod_eq_of_lt f13,
      Nat.mod_eq_of_lt f14,Nat.mod_eq_of_lt f15,Nat.mod_eq_of_lt f16,
      Nat.mod_eq_of_lt f17,Nat.mod_eq_of_lt f18,Nat.mod_eq_of_lt f19,
      Nat.mod_eq_of_lt f20,Nat.mod_eq_of_lt f21,Nat.mod_eq_of_lt f22,
      Nat.mod_eq_of_lt f23,Nat.mod_eq_of_lt f24,Nat.mod_eq_of_lt f25,
      and_self]

end XYSort.RAM.PCols.Trial
end

-- Solutions.PColCell
section
namespace XYSort.RAM.PCols.Trial
open MS FP Finset
variable {n k M : ℕ} {D : Model n M k} {i : Fin D.F.ℓ} {s z : Data}
    {T : Trial} {j : Fin k} {x : Fin (D.F.q i)} {r : Fin (D.draws i)}
def cellMask (D : Model n M k) (i : Fin D.F.ℓ) (j : Fin k) (r : Fin (D.draws i)) : Mask D i :=
  fun j' r' => j'=j ∧ r'=r

theorem cell_target (same : D.block j=D.id i) (eq : D.column j=x.val) (a b) :
    Target D i (cellMask D i j r) a b ↔ a=r ∧ b=x := by
  constructor
  · rintro ⟨j',⟨rfl,rfl⟩,_,e⟩
    exact ⟨rfl,Fin.ext (e.symm.trans eq)⟩
  · rintro ⟨rfl,rfl⟩
    exact ⟨j,⟨rfl,rfl⟩,same,eq⟩

theorem cell_fits (T : Trial) (same : D.block j=D.id i) (eq : D.column j=x.val) :
    T.Fits D i (cellMask D i j r) ↔ |D.F.sampled D.y i r x|≤(2:ℝ)^T.B := by
  constructor
  · intro ok;exact ok _ _ ((cell_target same eq _ _).mpr ⟨rfl,rfl⟩)
  · intro ok a b h
    obtain ⟨rfl,rfl⟩ := (cell_target same eq _ _).mp h
    exact ok

variable (U : Program) (X Y : Fin n → ℝ) (tape : ℕ → Fin (radix U n)) (s : Data)
theorem update_run (b : Base n s) (cap : 1<radix U n) :
    ∃ t≤3, ∃ z, Exec U X Y tape update s t z ∧ Saved s z 109 ∧ z.mem=s.mem ∧
      (z.reg 190=0 ↔ s.reg 190=0 ∧ s.reg 109=0) := by
  by_cases pos : s.reg 109≤s.reg 9
  · exact ⟨1+0,by decide,s,.ifTrue pos .skip,fun _ _ => rfl,rfl,by have := b.2.2;omega⟩
  let z := s.write (radix U n) 190 1
  refine ⟨1+1+1,by decide,z,.ifFalse pos (.prim (.const 190 1)),?_,rfl,?_⟩
  · intro j hj;simp only [z,Data.write,if_neg (show j≠190 by omega)]
  · simp only [z,Data.write,if_true,Nat.mod_eq_of_lt cap];omega

theorem ratio_test {a d : ℤ} {b : ℕ} (h : 0<d) :
    |a|≤2^b*d ↔ |(a:ℝ)/d|≤(2:ℝ)^b := by
  have p : (0:ℝ)<d := by exact_mod_cast h
  rw [abs_div,abs_of_pos p,div_le_iff₀ p]
  exact_mod_cast Iff.rfl

set_option maxHeartbeats 1500000 in
theorem cell_run (h : T.Room D i (radix U n)) (b : Base n s) (a : Args T D i s)
    (act : D.live (D.id i)) (lp : Loop s D i j x) (idx : s.reg 164=1+r.val)
    (same : D.block j=D.id i) (eq : D.column j=x.val)
    {d : ℤ} {N : Matrix (Fin D.total) (Fin k) ℤ}
    (math : Fractions D T.q d N) (data : DataAt s D T.W d N) :
    ∃ t≤47+perEntry n, ∃ z, Exec U X Y tape (cell T.K) s t z ∧ Saved s z 109 ∧
      T.Effect D i s z (cellMask D i j r) := by
  let C := T.config (D:=D) i act r j x
  obtain ⟨room,stop,cost⟩ := h.ratio_ok act r j x
  obtain ⟨v,ev,sv,mv,arg⟩ := rowOps_run U X Y tape s h b a act lp idx
  let t0 := dropTape tape 26
  have vb := FM.base_keep b sv
  let l := D.index i act r
  have num : Code v C.W C.x (N l j) :=
    fun z hz => (congrFun mv _).trans (data.numbers l j z hz)
  have den : Code v C.W C.y d :=
    fun z hz => (congrFun mv _).trans (data.den (Nat.zero_lt_of_lt j.isLt) z hz)
  obtain ⟨u,hu,w,ew,sw,fw,test,out⟩ := Ratio.run_correct U X Y t0 v C room vb arg
    (N l j) d (math.size l j) math.small math.positive num den
  have bound : 1<radix U n := by have := h.sp.hn;have := h.cap;omega
  obtain ⟨t,ht,z,ez,sz,mz,flag⟩ := update_run U X Y (dropTape t0 u) w (FM.base_keep vb sw) bound
  have eqv : (N l j:ℝ)/d=D.F.sampled D.y i r x := math.quotient i act r j same x eq.symm
  have fit : |N l j|≤2^C.B*d ↔ T.Fits D i (cellMask D i j r) := by
    rw [ratio_test math.positive,eqv,cell_fits T same eq];rfl
  change C.time ≤ perEntry n at cost
  refine ⟨26+(u+t),by omega,z,.seq ev (.seq ew ez),?_,?_,?_,?_⟩
  · intro h hh;rw [sz _ hh,sw _ (by omega),sv _ (by omega)]
  · intro h hh no
    have avoid := no r x ⟨j,⟨rfl,rfl⟩,same,eq⟩
    have outside : h<C.base ∨ C.stop≤h := hh.imp_right (le_trans stop)
    rw [mz,fw _ outside avoid,mv]
  · rw [flag,sw 190 (by decide),sv 190 (by decide),test,fit]
  · intro hz r' x' target
    obtain ⟨rfl,rfl⟩ := (cell_target same eq _ _).mp target
    have yes := test.mp (flag.mp hz).2
    have result := out yes
    rw [eqv] at result
    exact fun l hl => (congrFun mz _).trans (result l hl)

end XYSort.RAM.PCols.Trial
end

-- Solutions.PColColumn
section
namespace XYSort.RAM.PCols.Trial
open MS FP Finset
variable {n k M : ℕ} {D : Model n M k} {i : Fin D.F.ℓ} {s z v : Data}
    {T : Trial} {j : Fin k} {x : Fin (D.F.q i)} {r : Fin (D.draws i)}
    {P : Mask D i}
theorem Effect.tail (a : Effect T D i s z P) (mem : v.mem=z.mem) (flag : v.reg 190=z.reg 190) :
    Effect T D i s v P :=
  ⟨fun j hj out => (congrFun mem j).trans (a.frame j hj out),by rw [flag];exact a.flag,
    fun hz r x h l hl => (congrFun mem _).trans (a.code (flag.symm.trans hz) r x h l hl)⟩

theorem Effect.head (a : Effect T D i s z P) (mem : s.mem=v.mem) (flag : s.reg 190=v.reg 190) :
    Effect T D i v z P :=
  ⟨fun j hj out => (a.frame j hj out).trans (congrFun mem j),by rw [←flag];exact a.flag,a.code⟩

def Same {n k M : ℕ} (D : Model n M k) (i : Fin D.F.ℓ) (j : Fin k) : Mask D i :=
  fun a _ => a=j

def RowGuard (s z : Data) := ∀ l, l<2 ∨ l=9 ∨ 109<l ∧ l≠164 ∧ l≠190 → z.reg l=s.reg l

theorem RowGuard.saved (h : RowGuard s z) : Saved s z 164 := fun l hl => h _ (by omega)

variable (U : Program) (X Y : Fin n → ℝ) (tape : ℕ → Fin (radix U n)) (s : Data)
set_option maxHeartbeats 1400000 in
theorem column_run (h : T.Room D i (radix U n)) (b : Base n s) (a : Args T D i s)
    (act : D.live (D.id i)) (lp : Loop s D i j x) (start : s.reg 164=1)
    (same : D.block j=D.id i) (eq : D.column j=x.val)
    {d : ℤ} {N : Matrix (Fin D.total) (Fin k) ℤ}
    (math : Fractions D T.q d N) (data : DataAt s D T.W d N) :
    ∃ t≤2+D.draws i*(60+perEntry n), ∃ z, Exec U X Y tape (column T.K) s t z ∧ RowGuard s z ∧
      T.Effect D i s z (Same D i j) := by
  have := h.sp.rad;have := h.sp.high;have := h.sp.top
  have := (D.step_le i act).trans (D.bound h.sp.bounds)
  let seen (l : ℕ) : Mask D i := fun a r => a=j ∧ r.val<l
  let I (l : ℕ) (z : Data) := RowGuard s z ∧ T.Effect D i s z (seen l)
  have init : I 0 s := by
    refine ⟨fun _ _ => rfl,Effect.id rfl rfl ?_⟩
    rintro _ _ ⟨j,⟨_,lt⟩,_⟩;omega
  obtain ⟨t,z,ez,_,ht,_,_,_,st,done⟩ := exec_range_bounds U X Y tape s (cell T.K) I
    (fun _ => 0) (fun _ => 47+perEntry n) (cur:=164) (last:=186) (one:=1) (base:=1) (m:=D.draws i)
    (by decide) (by decide) (by omega) (by omega) start (by rw [a.draws];omega) b.2.1 init (by
      rintro l hl v w cur last one ⟨sv,old⟩
      let r : Fin (D.draws i) := ⟨l,hl⟩
      have lz : Loop v D i j x := ⟨(sv _ (by decide)).trans lp.pivot,(sv _ (by decide)).trans lp.off,
        (sv _ (by decide)).trans lp.power,(sv _ (by decide)).trans lp.column⟩
      obtain ⟨t,ht,u,eu,su,part⟩ := cell_run U X Y w v (r:=r) h (sv.saved.base b)
        (a.keep sv.saved (by decide)) act lz cur same eq math (old.move h data)
      refine ⟨t,u,eu,Nat.zero_le _,ht,(su _ (by decide)).trans cur,(su _ (by decide)).trans last,
        (su _ (by decide)).trans one,?_,?_⟩
      · intro d hd
        simp only [Data.write,if_neg (show d≠164 by omega)]
        exact (su _ (by omega)).trans (sv _ hd)
      · have q : T.Effect D i s u (seen (l+1)) := by
          apply old.union part h
          intro j' y
          simp only [seen,cellMask,Fin.ext_iff]
          dsimp only [r]
          omega
        exact q.tail rfl rfl)
  rw [rangeCost_const,add_comm (47+perEntry n) 3,mul_comm] at ht
  have e : seen (D.draws i) = Same D i j := by funext a r;simp [seen,Same]
  rw [e] at done
  refine ⟨t,?_,z,ez,st,done⟩
  rw [add_comm 2]
  exact ht.trans (Nat.add_le_add_right (Nat.mul_le_mul_left _ (by omega)) _)

end XYSort.RAM.PCols.Trial
end

-- Solutions.PColVisit
section
namespace XYSort.RAM.PCols.Trial
open MS FP Finset
variable {n k M : ℕ} {D : Model n M k} {i : Fin D.F.ℓ} {s z v : Data}
    {T : Trial} {j : Fin k} {x : Fin (D.F.q i)} {r : Fin (D.draws i)}
def PivotGuard (s z : Data) := ∀ l, l<2 ∨ l=9 ∨ 109<l ∧ l≠163 ∧ l≠164 ∧ l≠190 → z.reg l=s.reg l

theorem PivotGuard.saved (h : PivotGuard s z) : Saved s z 164 := fun l hl => h _ (by omega)

variable (U : Program) (X Y : Fin n → ℝ) (tape : ℕ → Fin (radix U n)) (s : Data)
theorem chooseOps_run (h : T.Room D i (radix U n)) (b : Base n s)
    (cur : s.reg 160=1+j.val) (pow : s.reg 162=n^5) (marks : Marked s D) :
    ∃ z, Exec U X Y tape (straight chooseOps) s 10 z ∧ PivotGuard s z ∧ z.mem=s.mem ∧
      z.reg 190=s.reg 190 ∧ z.reg 3=D.block j ∧ z.reg 163=1+D.column j ∧ z.reg 164=1 := by
  have := h.sp.top;have := h.sp.pivots;have := h.sp.high;have := h.sp.rad
  have lb := h.sp.block j;have lc := h.sp.column j
  have e : j.val<radix U n := by omega
  have f0 : 262<radix U n := by omega
  have f1 : 262*n^5<radix U n := by omega
  have f2 : 262*n^5+j.val<radix U n := by omega
  have f3 : D.block j<radix U n := by omega
  have f4 : 261<radix U n := by omega
  have f5 : 261*n^5<radix U n := by omega
  have f6 : 261*n^5+j.val<radix U n := by omega
  have f7 : 1<radix U n := by omega
  obtain ⟨a,c⟩ := marks.2 j
  unfold col at a
  unfold block at c
  refine ⟨_,straight_exec U X Y chooseOps tape s,?_,rfl,rfl,?_⟩
  · intro l hl
    simp only [chooseOps,calculate,Prim.eval,Data.write,if_false,show l≠2 by omega,show l≠3 by omega,
      show l≠163 by omega,show l≠164 by omega]
  · simp (config:={decide:=true}) only [chooseOps,calculate,Prim.eval,Data.write,Op.eval,if_true,
      if_false,cur,pow,b.2.1,pred_mod e,a,c,Nat.mod_eq_of_lt lc,Nat.mod_eq_of_lt f0,
      Nat.mod_eq_of_lt f1,Nat.mod_eq_of_lt f2,Nat.mod_eq_of_lt f3,Nat.mod_eq_of_lt f4,
      Nat.mod_eq_of_lt f5,Nat.mod_eq_of_lt f6,Nat.mod_eq_of_lt f7]
    exact ⟨trivial,add_comm _ _,trivial⟩

theorem data_eq {d N} (h : T.Room D i (radix U n)) (a : DataAt s D T.W d N) (hz : z.mem=s.mem) :
    DataAt z D T.W d N :=
  ⟨a.ready.move h.sp (fun _ _ _ => congrFun hz _),fun p l hl => (congrFun hz _).trans (a.den p l hl),
    rect_move _ z a.numbers (fun _ _ _ => congrFun hz _)⟩

set_option maxHeartbeats 1000000 in
theorem choose_run (h : T.Room D i (radix U n)) (b : Base n s) (a : Args T D i s)
    (act : D.live (D.id i)) (cur : s.reg 160=1+j.val) (off : s.reg 161=1+D.off i.val) (pow : s.reg 162=n^5)
    {d : ℤ} {N : Matrix (Fin D.total) (Fin k) ℤ}
    (math : Fractions D T.q d N) (data : DataAt s D T.W d N) :
    ∃ t≤32+D.draws i*(60+perEntry n), ∃ z, Exec U X Y tape (choose T.K) s t z ∧ PivotGuard s z ∧
      T.Effect D i s z (Same D i j) := by
  obtain ⟨v,ev,sv,mv,flag,rank,col,start⟩ := chooseOps_run U X Y tape s (j:=j) h b cur pow data.ready.marked
  have av := a.keep sv.saved (by decide)
  have label := av.id
  have skip (ne : D.block j≠D.id i) : Effect T D i s v (Same D i j) := by
    apply Effect.id mv flag
    rintro _ _ ⟨m,p,b,_⟩
    exact ne ((congrArg D.block (show m=j from p)).symm.trans b)
  by_cases le : v.reg 3≤v.reg 188
  · by_cases ge : v.reg 188≤v.reg 3
    · have same : D.block j=D.id i := by omega
      let x : Fin (D.F.q i) := ⟨D.column j,math.col _ _ same⟩
      have lp : Loop v D i j x := ⟨(sv _ (by decide)).trans cur,(sv _ (by decide)).trans off,
        (sv _ (by decide)).trans pow,col⟩
      obtain ⟨t,ht,z,ez,sz,out⟩ := column_run U X Y (dropTape (dropTape (dropTape tape 10) 1) 1) v
        h (sv.saved.base b) av act lp start same rfl math (data_eq U s h data mv)
      exact ⟨10+(1+(1+t)),by omega,z,.seq ev (.ifTrue le (.ifTrue ge ez)),
        fun l hl => (sz _ (by omega)).trans (sv _ hl),out.head mv flag⟩
    exact ⟨10+(1+(1+0+1)),by omega,v,.seq ev (.ifTrue le (.ifFalse ge .skip)),sv,skip (by omega)⟩
  exact ⟨10+(1+0+1),by omega,v,.seq ev (.ifFalse le .skip),sv,skip (by omega)⟩

end XYSort.RAM.PCols.Trial
end

-- Solutions.PColSweep
section
namespace XYSort.RAM.PCols.Trial
open MS FP Finset
variable {n k M : ℕ} {D : Model n M k} {i : Fin D.F.ℓ} {s z v : Data}
    {T : Trial} {j : Fin k} {x : Fin (D.F.q i)} {r : Fin (D.draws i)}
def Outer (s z : Data) := ∀ l, l<2 ∨ l=9 ∨ 160<l ∧ l≠163 ∧ l≠164 ∧ l≠190 → z.reg l=s.reg l

theorem Outer.saved (h : Outer s z) : Saved s z 164 := fun l hl => h _ (by omega)

variable (U : Program) (X Y : Fin n → ℝ) (tape : ℕ → Fin (radix U n)) (s : Data)
set_option maxHeartbeats 1400000 in
theorem sweep_run (h : T.Room D i (radix U n)) (b : Base n s) (a : Args T D i s)
    (act : D.live (D.id i)) (start : s.reg 160=1) (off : s.reg 161=1+D.off i.val)
    (pow : s.reg 162=n^5) (frozen : Frozen s D T.q T.W) :
    ∃ t≤2+k*(35+D.draws i*(60+perEntry n)), ∃ z, Exec U X Y tape (sweep T.K) s t z ∧
      Saved s z 164 ∧ T.Effect D i s z (fun _ _ => True) := by
  obtain ⟨d,N,math,data⟩ := frozen
  have := h.sp.rad;have := h.sp.high;have := h.sp.top;have := h.sp.pivots
  let seen (l : ℕ) : Mask D i := fun a _ => a.val<l
  let I (l : ℕ) (z : Data) := Outer s z ∧ T.Effect D i s z (seen l)
  have init : I 0 s := by
    refine ⟨fun _ _ => rfl,Effect.id rfl rfl ?_⟩
    rintro _ _ ⟨j,lt,_⟩;exact Nat.not_lt_zero _ lt
  obtain ⟨t,z,ez,_,ht,_,_,_,st,done⟩ := exec_range_bounds U X Y tape s (choose T.K) I
    (fun _ => 0) (fun _ => 32+D.draws i*(60+perEntry n)) (cur:=160) (last:=192) (one:=1) (base:=1) (m:=k)
    (by decide) (by decide) (by omega) (by omega) start (by rw [a.kreg];omega) b.2.1 init (by
      rintro l hl v w cur last one ⟨sv,old⟩
      let j : Fin k := ⟨l,hl⟩
      obtain ⟨t,ht,u,eu,su,part⟩ := choose_run U X Y w v (j:=j) h (sv.saved.base b)
        (a.keep sv.saved (by decide)) act cur ((sv _ (by decide)).trans off)
        ((sv _ (by decide)).trans pow) math (old.move h data)
      refine ⟨t,u,eu,Nat.zero_le _,ht,(su _ (by decide)).trans cur,(su _ (by decide)).trans last,
        (su _ (by decide)).trans one,?_,?_⟩
      · intro d hd
        simp only [Data.write,if_neg (show d≠160 by omega)]
        exact (su _ (by omega)).trans (sv _ hd)
      · have q : T.Effect D i s u (seen (l+1)) := by
          apply old.union part h
          intro j' y
          simp only [seen,Same,Fin.ext_iff]
          dsimp only [j];omega
        exact q.tail rfl rfl)
  rw [rangeCost_const,mul_comm (32+_+3)] at ht
  have e : seen k = fun _ _ => True := by funext a r;simp [seen]
  rw [e] at done
  rw [show 32+D.draws i*(60+perEntry n)+3=35+D.draws i*(60+perEntry n) by omega] at ht
  exact ⟨t,by omega,z,ez,st.saved,done⟩

theorem init_run (h : T.Room D i (radix U n)) (b : Base n s) (a : Args T D i s)
    (ready : Ready s D) :
    ∃ z, Exec U X Y tape (straight initOps) s 9 z ∧ Saved s z 164 ∧ z.mem=s.mem ∧
      z.reg 190=0 ∧ z.reg 160=1 ∧ z.reg 162=n^5 ∧
      z.reg 161=if ∃ j, D.block j=D.id i then 1+D.off i.val else 0 := by
  have := h.sp.top;have := h.sp.bounds.num;have := h.sp.high;have := h.sp.rad
  have lo := (D.off_mono i.isLt.le).trans (D.bound h.sp.bounds)
  have e := ready.offsets i
  unfold dir at e
  have f0 : n^2<radix U n := by omega
  have f1 : n^4<radix U n := by omega
  have f2 : n^5<radix U n := by omega
  have f3 : 263<radix U n := by omega
  have f4 : 263*n^5<radix U n := by omega
  have f5 : 263*n^5+i.val<radix U n := by omega
  have f6 : 1<radix U n := by omega
  have f7 : s.mem (263*n^5+i.val)<radix U n := by rw [e];split <;> omega
  refine ⟨_,straight_exec U X Y initOps tape s,?_,rfl,?_⟩
  · intro l hl
    simp only [initOps,calculate,Prim.eval,Data.write,if_false,show l≠160 by omega,
      show l≠161 by omega,show l≠162 by omega,show l≠190 by omega]
  · simp (config:={decide:=true}) only [initOps,calculate,Prim.eval,Data.write,Op.eval,if_false,
      if_true,b.1,Nat.zero_mod,show n*n=n^2 by ring,show n^2*n^2=n^4 by ring,
      show n^4*n=n^5 by ring,Nat.mod_eq_of_lt f0,Nat.mod_eq_of_lt f1,Nat.mod_eq_of_lt f2,
      Nat.mod_eq_of_lt f3,Nat.mod_eq_of_lt f4,Nat.mod_eq_of_lt f5,Nat.mod_eq_of_lt f6,
      Nat.mod_eq_of_lt f7,a.idx]
    exact ⟨trivial,trivial,trivial,e⟩

end XYSort.RAM.PCols.Trial
end

-- Solutions.PColRun
section
namespace XYSort.RAM.PCols.Trial
open MS FP Finset
variable {n k M : ℕ} {D : Model n M k} {i : Fin D.F.ℓ} {s z v : Data}
    {T : Trial} {j : Fin k} {x : Fin (D.F.q i)} {r : Fin (D.draws i)}
theorem run_det (K : ℕ) : ClockDeterministic (run K) := by
  have a : ClockDeterministic (cell K) := Bool.and_eq_true_iff.mpr
    ⟨rfl,Bool.and_eq_true_iff.mpr ⟨Ratio.run_det K,rfl⟩⟩
  have b : ClockDeterministic (column K) := Bool.and_eq_true_iff.mpr
    ⟨rfl,Bool.and_eq_true_iff.mpr ⟨a,rfl⟩⟩
  have c : ClockDeterministic (choose K) := Bool.and_eq_true_iff.mpr
    ⟨rfl,Bool.and_eq_true_iff.mpr ⟨rfl,Bool.and_eq_true_iff.mpr
      ⟨Bool.and_eq_true_iff.mpr ⟨rfl,Bool.and_eq_true_iff.mpr ⟨b,rfl⟩⟩,rfl⟩⟩⟩
  have d : ClockDeterministic (sweep K) := Bool.and_eq_true_iff.mpr
    ⟨rfl,Bool.and_eq_true_iff.mpr ⟨c,rfl⟩⟩
  exact Bool.and_eq_true_iff.mpr ⟨rfl,Bool.and_eq_true_iff.mpr
    ⟨rfl,Bool.and_eq_true_iff.mpr ⟨rfl,d⟩⟩⟩

structure Placed (T : Trial) (D : Model n M k) (i : Fin D.F.ℓ) (s z : Data) : Prop where
  save : Saved s z 164
  flag : z.reg 190=0 ↔ T.Fits D i (fun _ _ => True)
  code : z.reg 190=0 → T.Writes D i (fun _ _ => True) z
  keep : ∀ r x, ¬Target D i (fun _ _ => True) r x → ∀ y,
    Code s T.p (T.addr (D:=D) i r x) y → Code z T.p (T.addr (D:=D) i r x) y
  frame : ∀ j, j<T.out ∨ T.base+n≤j → z.mem j=s.mem j

variable (U : Program) (X Y : Fin n → ℝ) (tape : ℕ → Fin (radix U n)) (s : Data)
set_option maxHeartbeats 1200000 in
theorem run_correct (h : T.Room D i (radix U n)) (b : Base n s) (a : Args T D i s)
    (frozen : Frozen s D T.q T.W) (live : Bool) (hit : live=true ↔ D.live (D.id i)) :
    ∃ t≤20+(if live then k*(35+D.draws i*(60+perEntry n)) else 0), ∃ z,
      Exec U X Y tape (run T.K) s t z ∧ T.Placed D i s z := by
  obtain ⟨v,ev,sv,mv,zero,start,pow,off⟩ := init_run U X Y tape s h b a frozen.choose_spec.choose_spec.2.ready
  have vb := sv.base b
  by_cases act : D.live (D.id i)
  · rw [if_pos (hit.mpr act)]
    unfold Model.live at act
    rw [if_pos act] at off
    obtain ⟨t,ht,z,ez,sz,out⟩ := sweep_run U X Y (dropTape (dropTape tape 9) 1) v h vb
      (a.keep sv (by decide)) act start off pow
      (frozen.move h.sp (fun p => (h.width p).1) (fun _ _ _ => congrFun mv _))
    refine ⟨9+(1+t+1),by omega,z,.seq ev (.ifFalse (by have := vb.2.2;omega) ez),
      fun j hj => (sz _ hj).trans (sv _ hj),?_,out.code,?_,?_⟩
    · rw [out.flag,zero];simp
    · intro r x no y val
      exact out.keep h r x no y (fun j hj => (congrFun mv _).trans (val j hj))
    · intro j hj
      have := h.front
      rw [out.frame j (by omega) ?_,mv]
      intro r x _
      have := h.endpos r x
      exact hj.imp (fun lt => by unfold addr;omega) (fun lo => by omega)
  · have no (r x) : ¬Target D i (fun _ _ => True) r x := by
      rintro ⟨j,_,p,_⟩;exact act ⟨j,p⟩
    unfold Model.live at act
    rw [if_neg act] at off
    exact ⟨9+(1+0),by omega,v,.seq ev (.ifTrue (by omega) .skip),sv,
      ⟨fun _ r x t => (no r x t).elim,fun _ => zero⟩,fun _ r x t => (no r x t).elim,
      fun _ _ _ _ val j hj => (congrFun mv _).trans (val j hj),fun _ _ => congrFun mv _⟩

end XYSort.RAM.PCols.Trial
end

-- Solutions.GapColGuard
section
namespace XYSort.RAM.GCols
open MS PJ.GP FP
variable {n p Q B a : ℕ} {s z : Data} {x : ℤ} [NeZero p]
theorem magnitude (h : 2*x.natAbs<p) :
    magWord (x : ZMod p).val p + signWord (x : ZMod p).val p=x.natAbs := by
  rcases split_signed h with ⟨h,e⟩|⟨h,e⟩ <;> rw [h] <;> omega

variable (U : Program) (X Y : Fin n → ℝ) (tape : ℕ → Fin (radix U n))
theorem under_run (one : s.reg 1=1) (four : s.reg 4=x.natAbs)
    (fit : x.natAbs<radix U n) (rB : s.reg 183=B) :
    ∃ d≤3, ∃ z, Exec U X Y tape under s d z ∧ z.mem=s.mem ∧ Steady s z ∧
      (z.reg 4=0 ↔ |x|≤(2:ℤ)^B) := by
  have e : |x|≤(2:ℤ)^B ↔ x.natAbs≤(2:ℕ)^B := by
    rw [← Int.natCast_natAbs];norm_cast
  by_cases pos : 1≤x.natAbs
  · let z := calculate U X Y (dropTape tape 1) s shrink
    have h : (x.natAbs-1) >>> B < radix U n :=
      (Nat.shiftRight_le _ _).trans_lt (by omega)
    refine ⟨3,le_rfl,z,.ifTrue (by omega) (straight_exec U X Y shrink _ _),rfl,?_,?_⟩
    · intro j hj;simp only [z,shrink,calculate,Prim.eval,Data.write,if_neg (show j≠4 by omega)]
    · simp (config:={decide:=true}) only [z,shrink,calculate,Prim.eval,Data.write,Op.eval,
        if_true,if_false,one,four,rB,PJ.dec pos fit,Nat.mod_eq_of_lt h]
      rw [Nat.shiftRight_eq_div_pow,Nat.div_eq_zero_iff_lt (by positivity : 0<(2:ℕ)^B),e]
      clear e
      omega
  · exact ⟨2,by decide,s,.ifFalse (by omega) .skip,rfl,fun _ _ => rfl,by rw [e,four,show x.natAbs=0 by omega];simp⟩

def GuardKeep (s z : Data) :=
  ∀ j, j<2 ∨ j=9 ∨ 21<j ∧ j≠189 → z.reg j=s.reg j

set_option maxHeartbeats 900000 in
theorem inspect_run (base : Base n s) (space : 2*p+2<radix U n)
    (fit : a<radix U n) (read : s.mem a=(x : ZMod p).val)
    (small : 2*x.natAbs<p) (idx : s.reg 2=0)
    (rp : s.reg 23=p) (ra : s.reg 29=a)
    (rQ : s.reg 140=Q) (rB : s.reg 183=B) (old : s.reg 189≤1) :
    ∃ k≤16, ∃ z, Exec U X Y tape inspect s k z ∧ z.mem=s.mem ∧ GuardKeep s z ∧
      z.reg 189≤1 ∧ (z.reg 189=0 ↔ s.reg 189=0 ∧ |x|≤(2:ℤ)^B) := by
  obtain ⟨v,ev,mv,sv,_,mv8,mv10⟩ := read_run U X Y tape s space (a:=a) (c:=0) (l:=0)
    (by omega) (by omega) base rp rQ ra (by rw [idx,Nat.zero_div]) (by rw [idx,Nat.zero_mod]) read
  let w := v.write (radix U n) 4 (v.reg 8+v.reg 10)
  have sw : Steady v w := fun j hj => if_neg (by omega)
  have mag : w.reg 4=x.natAbs := by
    change (v.reg 8+v.reg 10)%radix U n=_
    rw [mv8,mv10,magnitude small,Nat.mod_eq_of_lt (by omega)]
  have st := sv.trans sw
  obtain ⟨d,hd,b,eb,mb,sb,test⟩ := under_run U X Y (dropTape (dropTape tape 9) 1)
    ((st _ (by decide)).trans base.2.1) mag (by omega) ((st _ (by decide)).trans rB)
  have keep := st.trans sb
  have zero := (keep 9 (by decide)).trans base.2.2
  have flag := keep 189 (by decide)
  have mem : b.mem=s.mem := mb.trans mv
  by_cases good : b.reg 4=0
  · exact ⟨9+(1+(d+1)),by omega,b,
      .seq ev (.seq (.prim (.bin 4 .add 8 10)) (.seq eb (.ifTrue (by omega) .skip))),
      mem,fun j hj => keep j (by omega),by omega,by simp only [←test,good,flag,and_true]⟩
  · refine ⟨9+(1+(d+3)),by omega,b.write (radix U n) 189 1,
      .seq ev (.seq (.prim (.bin 4 .add 8 10)) (.seq eb (.ifFalse (by omega) (.prim (.const 189 1))))),
      mem,fun j hj => Eq.trans (if_neg (show j≠189 by omega)) (keep j (by omega)),?_,?_⟩
    · change 1%radix U n≤1;exact Nat.mod_le _ _
    · change 1%radix U n=0 ↔ _
      rw [Nat.mod_eq_of_lt (by omega : 1<radix U n),←test]
      omega

end XYSort.RAM.GCols
end

-- Solutions.GapColLift
section
namespace XYSort.RAM.GCols
open MS PJ.GP FP
variable {n S c a p B u off R : ℕ} {s z : Data}
structure LiftSpace (n S c a p B u off R : ℕ) : Prop where
  hn : 50000≤n
  len : off+S≤n^2
  cols : c≤n^2
  hc : 0<c
  hp : 2+u+B≤p
  start : 249*n^5≤a
  fit : a+S*c*p+p<R
  mid : n^4≤n^5
  high : n^2≤n^4
  big : 5000*n^4<n^10
  wide : 2*n^10+2<R
  stop : 1+S*c<R
  small : 50000≤n^2

theorem lift_space {U : Program} (hn : 50000≤n) (hf : 70≤U.factor) (len : off+S≤n^2)
    (cols : c≤n^2) (hc : 0<c) (hp : 2+u+B≤p) (start : 249*n^5≤a)
    (fit : a+S*c*p+p<radix U n) : LiftSpace n S c a p B u off (radix U n) := by
  have mid : n^4≤n^5 := Nat.pow_le_pow_right (by omega) (by decide)
  have high : n^2≤n^4 := Nat.pow_le_pow_right (by omega) (by decide)
  have small : 50000≤n^2 := hn.trans (Nat.le_self_pow (by decide) _)
  have le : 50000*n^4≤n^10 := by
    conv_rhs => rw [show n^10=n^6*n^4 by ring]
    exact Nat.mul_le_mul_right _ (hn.trans (Nat.le_self_pow (by decide) _))
  have h₁ : 50000*n^10≤n^11 := by
    rw [pow_succ' n 10];exact Nat.mul_le_mul_right _ hn
  have h₂ := radix_power_lt U n (by omega : 11≤U.factor+1)
  have h₃ := Nat.le_mul_of_pos_right (S*c) (show 0<p by omega)
  exact ⟨hn,len,cols,hc,hp,start,fit,mid,high,by omega,by omega,by omega,small⟩

structure LiftRegs (s : Data) (n S c a p B u off : ℕ) : Prop where
  base : Base n s
  sq : s.reg 22=n^2
  modulus : s.reg 23=n^10
  raw : s.reg 24=table n
  width : s.reg 27=p
  shift : s.reg 30=u
  bits : s.reg 140=p
  stop : s.reg 156=S*c
  dst : s.reg 181=a
  threshold : s.reg 183=B
  cols : s.reg 187=c
  off : s.reg 194=off

def LiftSaved (s z : Data) :=
  ∀ j, j<2 ∨ j=9 ∨ 157≤j ∧ j≠189 → z.reg j=s.reg j

theorem lift_det : ClockDeterministic lift := by rfl

variable (U : Program) (X Y : Fin n → ℝ) (tape : ℕ → Fin (radix U n))
set_option maxHeartbeats 1100000 in
theorem init_lift (sp : LiftSpace n S c a p B u off (radix U n)) (base : Base n s)
    (r181 : s.reg 181=a) (r182 : s.reg 182=p) (r183 : s.reg 183=B) (r184 : s.reg 184=u)
    (r186 : s.reg 186=S) (r187 : s.reg 187=c) (r194 : s.reg 194=off) :
    ∃ z, Exec U X Y tape (straight liftInit) s 12 z ∧ z.mem=s.mem ∧
      LiftRegs z n S c a p B u off ∧ LiftSaved s z ∧ z.reg 155=1 ∧ z.reg 189=0 := by
  obtain ⟨_,_,_,_,_,_,_,_,_,_,_,_,_⟩ := sp
  let z := calculate U X Y tape s liftInit
  have keep : LiftSaved s z := by
    intro j hj
    simp only [z,liftInit,calculate,Prim.eval,Data.write,if_false,
      show j≠3 by omega,show j≠22 by omega,show j≠23 by omega,show j≠24 by omega,
      show j≠27 by omega,show j≠30 by omega,show j≠140 by omega,show j≠155 by omega,
      show j≠156 by omega,show j≠189 by omega]
  refine ⟨z,straight_exec U X Y liftInit _ _,rfl,⟨base,?_,?_,?_,?_,?_,?_,?_,r181,r183,r187,r194⟩,keep,?_,?_⟩
  all_goals
    simp (config:={decide:=true}) only [z,liftInit,calculate,Prim.eval,Data.write,Op.eval,if_true,
      if_false,base.1,base.2.2,r182,r184,r186,r187,add_zero,table,
      show n*n=n^2 by ring,show n^2*n^2=n^4 by ring,show n^4*n=n^5 by ring,show n^5*n^5=n^10 by ring,
      Nat.mod_eq_of_lt (by omega : 1<radix U n),Nat.mod_eq_of_lt (by omega : 248<radix U n),
      Nat.mod_eq_of_lt (by omega : 248*n^5<radix U n),Nat.mod_eq_of_lt (by omega : n^2<radix U n),
      Nat.mod_eq_of_lt (by omega : n^4<radix U n),Nat.mod_eq_of_lt (by omega : n^5<radix U n),
      Nat.mod_eq_of_lt (by omega : n^10<radix U n),Nat.mod_eq_of_lt (by omega : S*c<radix U n),
      Nat.mod_eq_of_lt (by omega : p<radix U n),Nat.mod_eq_of_lt (by omega : u<radix U n),Nat.zero_mod]

def rawAddr (n off : ℕ) (t : Fin (S*c)) :=
  word n (off+(finProdFinEquiv.symm t).1.val) (finProdFinEquiv.symm t).2.val

theorem raw_below (sp : LiftSpace n S c a p B u off R) (t : Fin (S*c)) : rawAddr n off t<a := by
  have l := sp.len
  have f := extension (by have := sp.hn;omega : 5000≤n)
    (by omega : off+(finProdFinEquiv.symm t).1.val<n^2)
    ((finProdFinEquiv.symm t).2.isLt.trans_le sp.cols)
  have := sp.mid;have := sp.start
  unfold rawAddr word table
  omega

set_option maxHeartbeats 1300000 in
theorem addr_run (sp : LiftSpace n S c a p B u off (radix U n))
    (reg : LiftRegs s n S c a p B u off) (t : Fin (S*c)) (idx : s.reg 155=1+t.val) :
    ∃ z, Exec U X Y tape (straight liftAddr) s 10 z ∧ z.mem=s.mem ∧
      (∀ j, j<2 ∨ j=9 ∨ 21<j ∧ j≠28 ∧ j≠29 → z.reg j=s.reg j) ∧
      z.reg 2=0 ∧ z.reg 29=rawAddr n off t ∧ z.reg 28=a+t.val*p := by
  let i := (finProdFinEquiv.symm t).1.val
  let j := (finProdFinEquiv.symm t).2.val
  have below := raw_below sp t
  have x : i<S := (finProdFinEquiv.symm t).1.isLt
  have y : j<c := (finProdFinEquiv.symm t).2.isLt
  have cap := Nat.mul_le_mul_right p t.isLt.le
  obtain ⟨_,_,_,_,_,_,_,_,_,_,_,_,_⟩ := sp
  have g := extension (by omega : 5000≤n) (by omega : off+i<n^2) (by omega : j<n^2)
  change table n+((off+i)*n^2+j)<a at below
  refine ⟨_,straight_exec U X Y liftAddr tape s,rfl,?_,?_,?_,?_⟩
  · intro u hu
    simp only [liftAddr,calculate,Prim.eval,Data.write,if_false,
      show u≠2 by omega,show u≠3 by omega,show u≠4 by omega,
      show u≠5 by omega,show u≠28 by omega,show u≠29 by omega]
  all_goals
    simp (config:={decide:=true}) only [liftAddr,calculate,Prim.eval,Data.write,Op.eval,if_true,
      if_false,reg.base.2.1,idx,reg.sq,reg.cols,reg.raw,reg.off,reg.width,reg.dst,Nat.zero_mod,
      Cut.dec (by omega : t.val<radix U n),show t.val/c=i from rfl,show t.val%c=j from rfl,
      Nat.mod_eq_of_lt (by omega : i<radix U n),Nat.mod_eq_of_lt (by omega : j<radix U n),
      Nat.mod_eq_of_lt (by omega : off+i<radix U n),Nat.mod_eq_of_lt (by omega : (off+i)*n^2<radix U n),
      Nat.mod_eq_of_lt (by omega : (off+i)*n^2+j<radix U n),
      Nat.mod_eq_of_lt (by omega : table n+((off+i)*n^2+j)<radix U n),
      Nat.mod_eq_of_lt (by omega : t.val*p<radix U n),Nat.mod_eq_of_lt (by omega : a+t.val*p<radix U n)]
    <;> rfl

end XYSort.RAM.GCols
end

-- Solutions.GapColPlace
section
namespace XYSort.RAM.GCols
open MS PJ.GP Cut FP
variable {n S c a p B u off R : ℕ} {s z : Data}
    {A : Matrix (Fin S) (Fin c) ℤ}
def flatVal (A : Matrix (Fin S) (Fin c) ℤ) (t : Fin (S*c)) :=
  A (finProdFinEquiv.symm t).1 (finProdFinEquiv.symm t).2

structure StepOut (s z : Data) (n a p B u off : ℕ) (A : Matrix (Fin S) (Fin c) ℤ)
    (t : Fin (S*c)) : Prop where
  regs : LiftRegs z n S c a p B u off
  keep : LiftSaved s z
  cur : z.reg 155=s.reg 155
  flag : z.reg 189≤1
  test : z.reg 189=0 ↔ s.reg 189=0 ∧ |flatVal A t|≤(2:ℤ)^B
  frame : Frame s z (a+t.val*p) p
  code : Code z p (a+t.val*p) (flatVal A t*2^u)

variable (U : Program) (X Y : Fin n → ℝ) (tape : ℕ → Fin (radix U n))
set_option maxHeartbeats 1500000 in
theorem lift_step (sp : LiftSpace n S c a p B u off (radix U n))
    (reg : LiftRegs s n S c a p B u off) (t : Fin (S*c)) (idx : s.reg 155=1+t.val)
    (old : s.reg 189≤1) (small : (flatVal A t).natAbs≤2500*n^4)
    (raw : s.mem (rawAddr n off t)=(flatVal A t:ZMod (n^10)).val) :
    ∃ k≤100*p, ∃ z, Exec U X Y tape liftOne s k z ∧ StepOut s z n a p B u off A t := by
  have sm : 2*(flatVal A t).natAbs<n^10 := by have := sp.big;omega
  have hp := sp.hp
  have hfit := sp.fit
  haveI : NeZero (n^10) := ⟨by omega⟩
  have below := raw_below sp t
  have cap := Nat.mul_le_mul_right p t.isLt.le
  obtain ⟨v,ev,mv,sv,zero,addr,dst⟩ := addr_run U X Y tape sp reg t idx
  have bv : Base n v := ⟨(sv _ (by decide)).trans reg.base.1,(sv _ (by decide)).trans reg.base.2.1,
    (sv _ (by decide)).trans reg.base.2.2⟩
  let tau := dropTape tape 10
  obtain ⟨k,hk,w,ew,mw,sw,flag,test⟩ := inspect_run U X Y tau bv sp.wide
    (a:=rawAddr n off t) (x:=flatVal A t) (by omega) ((congrFun mv _).trans raw) sm zero
    ((sv _ (by decide)).trans reg.modulus) addr
    ((sv _ (by decide)).trans reg.bits) ((sv _ (by decide)).trans reg.threshold)
    ((sv _ (by decide)).trans_le old)
  have bw : Base n w := ⟨(sw _ (by decide)).trans bv.1,(sw _ (by decide)).trans bv.2.1,
    (sw _ (by decide)).trans bv.2.2⟩
  have keep (j : ℕ) (h : j<2 ∨ j=9 ∨ 21<j ∧ j≠28 ∧ j≠29 ∧ j≠189) : w.reg j=s.reg j :=
    (sw _ (by omega)).trans (sv _ (by omega))
  obtain ⟨z,ez,sz,mz,written⟩ := encode_flat U X Y (dropTape tau k) w (Q:=p) (a:=rawAddr n off t)
    (d:=a+t.val*p) (b:=u) (fun _ : Fin 1 => flatVal A t) (fun _ => sm) (by decide)
    (by omega) sp.wide (by omega) (by rw [one_mul];omega) (by
      intro j
      rw [mw,mv,show j.val=0 by omega,add_zero];exact raw)
    bw ((keep _ (by decide)).trans reg.modulus) ((keep _ (by decide)).trans reg.bits)
    ((keep _ (by decide)).trans (by rw [reg.width,one_mul])) ((sw _ (by decide)).trans dst)
    ((sw _ (by decide)).trans addr) ((keep _ (by decide)).trans reg.shift)
  have kz (j) (h : j<2 ∨ j=9 ∨ 21<j ∧ j≠28 ∧ j≠29 ∧ j≠189) : z.reg j=s.reg j :=
    (sz _ (by omega)).trans (keep _ h)
  refine ⟨10+(k+encodeTime 1 p),by unfold encodeTime PJ.tabTime;rw [one_mul];omega,z,
    .seq ev (.seq ew ez),
    ⟨⟨⟨(kz _ (by decide)).trans reg.base.1,(kz _ (by decide)).trans reg.base.2.1,
       (kz _ (by decide)).trans reg.base.2.2⟩,
       (kz _ (by decide)).trans reg.sq,
       (kz _ (by decide)).trans reg.modulus,
       (kz _ (by decide)).trans reg.raw,
       (kz _ (by decide)).trans reg.width,
       (kz _ (by decide)).trans reg.shift,
       (kz _ (by decide)).trans reg.bits,
       (kz _ (by decide)).trans reg.stop,
       (kz _ (by decide)).trans reg.dst,
       (kz _ (by decide)).trans reg.threshold,
       (kz _ (by decide)).trans reg.cols,
       (kz _ (by decide)).trans reg.off⟩,
     fun _ h => kz _ (by omega),kz _ (by decide),(sz _ (by decide)).trans_le flag,?_,?_,?_⟩⟩
  · rw [sz 189 (by decide),test,sv 189 (by decide)]
  · intro j hj
    rw [one_mul] at mz
    rw [mz _ hj,mw,mv]
  · have wr := written 0
    rw [mul_comm (flatVal A t)]
    simpa only [Fin.val_zero,zero_mul,add_zero] using wr

end XYSort.RAM.GCols
end

-- Solutions.GapColRect
section
namespace XYSort.RAM.GCols
open MS PJ.GP Cut FP
variable {n S c a p B u off R : ℕ} {s z v : Data}
    {A : Matrix (Fin S) (Fin c) ℤ}
structure LiftPrefix (s : Data) (n a p B u off : ℕ) (A : Matrix (Fin S) (Fin c) ℤ)
    (k : ℕ) (z : Data) : Prop where
  regs : LiftRegs z n S c a p B u off
  keep : LiftSaved s z
  flag : z.reg 189≤1
  test : z.reg 189=0 ↔ ∀ t : Fin (S*c), t.val<k → |flatVal A t|≤(2:ℤ)^B
  frame : Frame s z a (S*c*p)
  code : ∀ t : Fin (S*c), t.val<k → Code z p (a+t.val*p) (flatVal A t*2^u)

theorem LiftPrefix.next {t : Fin (S*c)}
    (pre : LiftPrefix s n a p B u off A t.val v)
    (post : StepOut v z n a p B u off A t) :
    LiftPrefix s n a p B u off A (t.val+1) z := by
  refine ⟨post.regs,fun j h => (post.keep j h).trans (pre.keep j h),post.flag,?_,?_,?_⟩
  · rw [post.test, pre.test]
    constructor
    · rintro ⟨hold,hnew⟩ i hi
      rcases lt_or_eq_of_le (Nat.lt_succ_iff.mp hi) with h|h
      · exact hold i h
      · rw [Fin.ext h];exact hnew
    · intro h
      exact ⟨fun i hi => h i (by omega),h t (by omega)⟩
  · intro j hj
    have r := Nat.mul_le_mul_right p (show t.val+1≤S*c from t.isLt)
    rw [Nat.succ_mul] at r
    rw [post.frame _ (by omega),pre.frame j hj]
  · intro i hi
    rcases lt_or_eq_of_le (Nat.lt_succ_iff.mp hi) with h|h
    · have r := Nat.mul_le_mul_right p (show i.val+1≤t.val from h)
      rw [Nat.succ_mul] at r
      exact code_move (pre.code i h) post.frame (Or.inl (by omega))
    · rw [Fin.ext h];exact post.code

theorem LiftPrefix.done (out : LiftPrefix s n a p B u off A (S*c) z) :
    (z.reg 189=0 ↔ ∀ i j, |A i j|≤(2:ℤ)^B) ∧
      Rect z p a (c*p) p (A.map fun x => x*2^u) := by
  constructor
  · rw [out.test]
    constructor
    · intro bound i j
      have b := bound (finProdFinEquiv (i,j)) (finProdFinEquiv (i,j)).isLt
      simpa only [flatVal, Equiv.symm_apply_apply] using b
    · intro bound t _
      exact bound _ _
  · intro i j
    have b := out.code (finProdFinEquiv (i,j)) (finProdFinEquiv (i,j)).isLt
    unfold flatVal at b
    rw [Equiv.symm_apply_apply] at b
    rw [show a+i.val*(c*p)+j.val*p=a+(j.val+c*i.val)*p by ring]
    exact b

variable (U : Program) (X Y : Fin n → ℝ) (tape : ℕ → Fin (radix U n))
set_option maxHeartbeats 1500000 in
theorem lift_run (base : MS.Base n s) (hn : 50000≤n) (hf : 70≤U.factor) (len : off+S≤n^2)
    (cols : c≤n^2) (hc : 0<c) (hp : 2+u+B≤p) (start : 249*n^5≤a) (fit : a+S*c*p+p<radix U n)
    (raw : ∀ i j, s.mem (word n (off+i.val) j.val)=(A i j:ZMod (n^10)).val)
    (small : ∀ i j, (A i j).natAbs≤2500*n^4)
    (r181 : s.reg 181=a) (r182 : s.reg 182=p) (r183 : s.reg 183=B) (r184 : s.reg 184=u)
    (r186 : s.reg 186=S) (r187 : s.reg 187=c) (r194 : s.reg 194=off) :
    ∃ t ≤ 1000*(S*c+1)*p, ∃ z, Exec U X Y tape lift s t z ∧ Base n z ∧
       (∀ j, 177≤j → j≠189 → z.reg j=s.reg j) ∧ Frame s z a (S*c*p) ∧
       z.reg 189 ≤ 1 ∧ (z.reg 189=0 ↔ ∀ i j, |A i j|≤(2:ℤ)^B) ∧
       Rect z p a (c*p) p (A.map fun x => x*2^u) := by
  have sp := lift_space hn hf len cols hc hp start fit
  obtain ⟨v,ev,mv,reg,keep,cur,flag⟩ :=
    init_lift U X Y tape sp base r181 r182 r183 r184 r186 r187 r194
  have bz : LiftPrefix s n a p B u off A 0 v :=
    ⟨reg,keep,by omega,⟨fun _ t h => by omega,fun _ => flag⟩,
      fun j _ => congrFun mv j,fun t h => by omega⟩
  obtain ⟨d,z,ez,_,hd,_,_,_,out⟩ := exec_range_bounds (cur:=155) (last:=156) (one:=1)
    (base:=1) (m:=S*c) U X Y (dropTape tape 12) v liftOne
    (LiftPrefix s n a p B u off A) (fun _ => 0) (fun _ => 100*p)
    (by decide) (by decide) (by omega) sp.stop cur (by rw [reg.stop];omega) reg.base.2.1 bz
    (by
      intro k hk w tau idx stop _ pre
      let t : Fin (S*c) := ⟨k,hk⟩
      have read : w.mem (rawAddr n off t)=(flatVal A t:ZMod (n^10)).val :=
        (pre.frame _ (Or.inl (raw_below sp t))).trans (raw _ _)
      obtain ⟨d,hd,z,ez,step⟩ := lift_step U X Y tau sp pre.regs t idx pre.flag (A:=A) (small _ _) read
      have post := pre.next step
      refine ⟨d,z,ez,Nat.zero_le _,hd,step.cur.trans idx,by rw [post.regs.stop];omega,
        post.regs.base.2.1,⟨⟨post.regs.base,post.regs.sq,
          post.regs.modulus,
          post.regs.raw,
          post.regs.width,
          post.regs.shift,
          post.regs.bits,
          post.regs.stop,
          post.regs.dst,
          post.regs.threshold,
          post.regs.cols,
          post.regs.off⟩,
        fun j h => Eq.trans (if_neg (show j≠155 by omega)) (post.keep j h),
        post.flag,post.test,post.frame,post.code⟩⟩)
  rw [rangeCost_const] at hd
  refine ⟨12+d,?_,z,.seq ev ez,out.regs.base,fun j h h' => out.keep j (by omega),
    out.frame,out.flag,out.done⟩
  nlinarith [Nat.mul_le_mul_left (S*c) (show 1≤p by omega)]

end XYSort.RAM.GCols
end

-- Solutions.PColBridge
section
namespace XYSort.RAM.PCols
open MS FP WLS Trial Finset
variable {n M k : ℕ} {T : Trial} {s v w z : Data} {D : Model n M k} {i : Fin D.F.ℓ}
theorem oracle_det (K : ℕ) : ClockDeterministic (oracle K) := Bool.and_eq_true_iff.mpr
  ⟨GCols.lift_det,Bool.and_eq_true_iff.mpr ⟨Trial.run_det K,rfl⟩⟩

theorem finish_run (U : Program) (X Y : Fin n → ℝ) (tape : ℕ → Fin (radix U n))
    (b : Base n w) (cap : 1<radix U n) :
    ∃ t≤3, ∃ z, Exec U X Y tape finish w t z ∧
        (∀ j, j≠189 → z.reg j=w.reg j) ∧ z.mem=w.mem ∧
        (z.reg 189=0 ↔ w.reg 189=0 ∧ w.reg 190=0) := by
  by_cases pos : w.reg 190≤w.reg 9
  · exact ⟨1+0,by decide,w,.ifTrue pos .skip,fun _ _ => rfl,rfl,by have := b.2.2;omega⟩
  let z := w.write (radix U n) 189 1
  refine ⟨1+1+1,by decide,z,.ifFalse pos (.prim (.const 189 1)),?_,rfl,?_⟩
  · intro j hj;simp only [z,Data.write,if_neg hj]
  · simp only [z,Data.write,if_true,Nat.mod_eq_of_lt cap];omega

theorem saved_aux (bs : Base n s) (bv : Base n v)
    (save : ∀ j, 177≤j → j≠189 → v.reg j=s.reg j) (j : ℕ)
    (hj : j<2 ∨ j=9 ∨ 177≤j ∧ j≠189) : v.reg j=s.reg j := by
  rcases hj with h|h|h
  · interval_cases j
    · exact bv.1.trans bs.1.symm
    · exact bv.2.1.trans bs.2.1.symm
  · subst j;exact bv.2.2.trans bs.2.2.symm
  exact save _ h.1 h.2

theorem Placed.combine {G : Matrix (Fin (D.draws i)) (Fin (D.F.q i)) ℤ}
    (pair : Compatible D i G) (placed : T.Placed D i v w)
    (rect : Rect v T.p T.out (D.F.q i*T.p) T.p (G.map fun x => x*2^T.u))
    (fit : Block.FitsInput (D.F.sampled D.y i) T.B)
    (r : Fin (D.draws i)) (x : Fin (D.F.q i)) :
    Code w T.p (T.addr (D:=D) i r x) (round (D.F.sampled D.y i r x * 2^T.u)) := by
  by_cases yes : Target D i (fun _ _ => True) r x
  · exact placed.code (placed.flag.mpr ((pair.fits T).mp fit).2) r x yes
  apply placed.keep r x yes
  rw [pair.eq r x yes]
  have hl : round ((G r x:ℝ) * 2^T.u)=G r x * 2^T.u := by
    have he : (G r x:ℝ) * 2^T.u=((G r x * (2:ℤ)^T.u:ℤ):ℝ) := by push_cast;rfl
    rw [he,round_intCast]
  rw [hl]
  exact rect r x

set_option maxHeartbeats 1200000 in
theorem bridge (U : Program) (X Y : Fin n → ℝ) (s : Data)
    (hn : 50000≤n) (hf : 70≤U.factor)
    (h : T.Room D i (radix U n)) (b : Base n s) (a : Args T D i s)
    (frozen : Frozen s D T.q T.W) (live : Bool) (hit : live=true ↔ D.live (D.id i))
    {G : Matrix (Fin (D.draws i)) (Fin (D.F.q i)) ℤ}
    (pair : Compatible D i G)
    (raw : ∀ j x, s.mem (GCols.word n (BlockDraw.off n D.F i.val+j.val) x.val)=(G j x:ZMod (n^10)).val)
    (small : ∀ j x, (G j x).natAbs≤2500*n^4)
    (r194 : s.reg 194=BlockDraw.off n D.F i.val)
    (pos : 0<D.F.q i) :
    ∃ z, Timed U X Y (oracle T.K) s z (oracleCost n k T.p (D.draws i) (D.F.q i) live) ∧
      Block.Keep s z ∧ (∀ j, j<T.out ∨ T.base+n≤j → z.mem j=s.mem j) ∧ z.reg 183=T.B ∧
      (z.reg 189=0 ↔ Block.FitsInput (D.F.sampled D.y i) T.B) ∧
      (Block.FitsInput (D.F.sampled D.y i) T.B → ∀ r x,
        Code z T.p (T.addr (D:=D) i r x) (round (D.F.sampled D.y i r x * 2^T.u))) := by
  have lim : 1<radix U n := by have := h.cap;omega
  let tape : ℕ → Fin (radix U n) := fun _ => ⟨0,by omega⟩
  have hp : 2+T.u+T.B≤T.p := by have := h.precision;omega
  have start : 249*n^5≤T.out := by have := h.front;omega
  have last : T.out+D.draws i*D.F.q i*T.p+T.p<radix U n := by
    have := h.dest;have := h.cap;have := h.small;omega
  have len : BlockDraw.off n D.F i.val+D.draws i≤n^2 := (h.sp.bounds.endpos i).trans
      (by have := BlockDraw.cap_bound n;omega)
  obtain ⟨t,ht,v,ev,bv,sv,fv,_,flag,grid⟩ := GCols.lift_run U X Y tape b hn hf len h.len pos
    hp start last raw small a.out a.p a.B a.u a.draws a.cols r194
  have av : Args T D i v := by
    cases a;constructor <;> (rw [sv _ (by decide) (by decide)];assumption)
  have fr : Frozen v D T.q T.W := frozen.move h.sp (fun p => (h.width p).1)
    (fun j _ hj => fv _ (Or.inl (by have := h.front;omega)))
  obtain ⟨u,hu,w,ew,pw⟩ := Trial.run_correct U X Y (dropTape tape t) v h bv av fr live hit
  obtain ⟨d,hd,z,ez,sz,mz,fz⟩ := finish_run U X Y (dropTape (dropTape tape t) u) (pw.save.base bv) lim
  refine ⟨z,timed_of (oracle_det T.K) (.seq ev (.seq ew ez)) (by unfold oracleCost;omega),?_,?_,?_,?_,?_⟩
  · intro j hj
    unfold Block.Fixed at hj
    rw [sz _ (by omega),pw.save _ (by omega),saved_aux b bv sv _ (by omega)]
  · intro j hj
    rw [mz,pw.frame _ hj,fv _ (by have := h.dest;omega)]
  · rw [sz _ (by decide),pw.save _ (by decide),av.B]
  · rw [fz,pw.save 189 (by decide),flag,pw.flag,pair.fits T]
  · intro fit r x l hl
    exact (congrFun mz _).trans (Placed.combine pair pw grid fit r x l hl)

end XYSort.RAM.PCols
end

-- Solutions.PColAccess
section
namespace XYSort.RAM.PCols
open MS FP WLS Block NormalSolve
variable {n M k q W K : ℕ} {s : Data} {D : Model n M k} {i : Fin D.F.ℓ}
theorem input_layout (U : Program) (hn : 50000≤n) (hf : 70≤U.factor) :
    n^6≤ inputAt n ∧ inputAt n+n^2≤ inputScratch n ∧ inputScratch n+n≤limit n ∧ limit n<radix U n := by
  have pow {i j : ℕ} (h : i≤j) : n^i≤n^j := Nat.pow_le_pow_right (by omega) h
  have two (i : ℕ) : 2*n^i≤n^(i+1) := by
    rw [pow_succ'];exact Nat.mul_le_mul_right _ (by omega)
  refine ⟨pow (by decide),?_,?_,radix_power_lt U n (by omega)⟩
  · unfold inputAt inputScratch
    have := pow (show 2≤50 by decide)
    have := (two 50).trans (pow (show 51≤52 by decide))
    omega
  · unfold inputScratch limit
    have := Nat.le_self_pow (by decide : 52≠0) n
    have := (two 52).trans (pow (show 53≤69 by decide))
    omega

theorem word_bound {N : ℕ} (sp : Space D N) (hc : D.F.q i≤n^2)
    (j : Fin (D.draws i)) (x : Fin (D.F.q i)) :
    GCols.word n (BlockDraw.off n D.F i.val+j.val) x.val<320*n^5 := by
  have row : BlockDraw.off n D.F i.val+j.val<n^2 := by
    have off : BlockDraw.off n D.F i.val+D.draws i≤n^2 :=
      (sp.bounds.endpos i).trans (by have := BlockDraw.cap_bound n;omega)
    omega
  have u := Nat.mul_le_mul_right (n^2) (Nat.succ_le_of_lt row)
  rw [Nat.succ_mul,show n^2*n^2=n^4 by ring] at u
  have := sp.high
  unfold GCols.word GCols.table
  omega

def test (K n q W B m : ℕ) : Trial := ⟨K,q,W,B,inputFrac n m B (Hpar n),inputWidth n m B (Hpar n),
    inputAt n,inputScratch n⟩

set_option maxHeartbeats 1200000 in
theorem access (U : Program) (X Y : Fin n → ℝ) (s : Data)
    (hn : 50000≤n) (hf : 70≤U.factor) (size : WidthOK n)
    (room : ratioRoom n K (radix U n))
    (sp : Space D (radix U n))
    (wid : 0<k → W≤n ∧ ratioHeight n q+2≤W ∧ (W:ℝ)≤(n:ℝ)^(4/5:ℝ))
    (frozen : Frozen s D q W)
    {G : Matrix (Fin (D.draws i)) (Fin (D.F.q i)) ℤ}
    (pair : Compatible D i G)
    (raw : ∀ j x, s.mem (GCols.word n (BlockDraw.off n D.F i.val+j.val) x.val)=(G j x:ZMod (n^10)).val)
    (small : ∀ j x, (G j x).natAbs≤2500*n^4)
    (live : Fin D.F.ℓ → Bool) (hit : live i=true ↔ D.live (D.id i))
    (spec : Sizes n (D.draws i) (D.F.q i) (Hpar n) (minorRatio (D.F.sampled D.y i)) (live i)) :
    Block.Oracle U X Y (oracle K) (AllBlocks.Holds n q k W D.F D.id s i) (D.F.sampled D.y i)
      (minorRatio (D.F.sampled D.y i)) (Hpar n) (AllBlocks.price n k D.F D.y live i) := by
  intro B lo hi v holds ask
  let T := test K n q W B (D.draws i)
  obtain ⟨p,area,_⟩ := size spec lo hi
  have bound : (T.p:ℝ)≤(n:ℝ)^(4/5:ℝ) := by rwa [show (4/5:ℝ)=8/10 by norm_num]
  have tiny : T.p≤n := by
    have := bound.trans (Real.rpow_le_rpow_of_exponent_le
      (by exact_mod_cast (show 1≤n by omega)) (by norm_num : (4/5:ℝ)≤1))
    rw [Real.rpow_one] at this
    exact Nat.cast_le.mp this
  have nc : D.F.q i≤n^2 := (spec.columns.trans (spec.basic (by omega)).2.1).trans
    (Nat.le_self_pow (by decide) _)
  obtain ⟨first,last,high,cap⟩ := input_layout U hn hf
  have room' : T.Room D i (radix U n) :=
    ⟨sp,room,nc,wid,bound,tiny,le_rfl,first,(Nat.add_le_add_left area _).trans last,high.trans_lt cap⟩
  have args : T.Args D i v := ⟨holds.idx,ask.addr,ask.width,ask.bits,ask.frac,ask.scratch,
    ask.rows,ask.cols,holds.lab,holds.ratio,holds.piv,holds.wide⟩
  have froz : Frozen v D T.q T.W := frozen.move sp (fun pos => (wid pos).1)
    (fun j _ hj => holds.low j (by omega))
  have current (j x) : v.mem (GCols.word n (BlockDraw.off n D.F i.val+j.val) x.val)=
      (G j x:ZMod (n^10)).val := (holds.low _ (word_bound sp nc j x)).trans (raw j x)
  obtain ⟨z,⟨t,ht,exec⟩,keep,frame,bits,flag,out⟩ := bridge U X Y v hn hf room' ask.base args
    froz (live i) hit pair current small holds.pos spec.pos
  refine ⟨z,⟨t,ht.trans ?_,exec⟩,keep,?_,bits,flag,out⟩
  · apply Nat.add_le_add_right
    apply Nat.add_le_add_right
    exact Nat.mul_le_mul_left _ (input_mono _ _ _ hi)
  · intro j hj
    exact frame j (hj.imp_right (le_trans high))

end XYSort.RAM.PCols
end

-- Solutions.PColOracle
section
namespace XYSort.RAM.PCols
open MS FP WLS Block Finset BlockDraw Cut Cut.Columns Blocks
open scoped Classical
variable {n M k q W K : ℕ} {G : Type} [Fintype G] {good : Finset (Fin M)}
    {A : Plan M G} {c : Fin M → G → ℤ}
    {R : RowPartition (A.kept n (Hpar n) good) (A.block (Hpar n)) k}
    {e : Order A n} {y : (physical n A c R e).Tape n}
    {rank : A.P → ℕ}
local notation "F" => (physical n A c R e)
local notation "DM" => (model n A c R e y rank)
set_option maxHeartbeats 1200000 in
theorem available (U : Program) (X Y : Fin n → ℝ) (s : Data)
    (hn : 50000≤n) (hf : 70≤U.factor) (size : WidthOK n)
    (room : ratioRoom n K (radix U n))
    (sp : Space DM (radix U n))
    (wid : 0<A.P.card → W≤n ∧ ratioHeight n q+2≤W ∧ (W:ℝ)≤(n:ℝ)^(4/5:ℝ))
    (mass : ∀ t∈good, Forest.mass (c t)≤n^4)
    (frozen : Frozen s DM q W)
    (gap : ∀ i : Fin k, ∀ j : Fin (count n F i), ∀ x,
      s.mem (GCols.word n (off n F i.val+j.val) x.val)=((GCols.gapMatrix n A c R e y i j x:ZMod (n^10))).val)
    (est : AllBlocks.Estimate n A.P.card F y (fun i => AllBlocks.active A n (R.id i))) :
    AllBlocks.Available U X Y (oracle K) q A.P.card W F y R.id
      (fun i => AllBlocks.active A n (R.id i)) s := by
  intro i
  exact access (D:=DM) (i:=i) (G:=GCols.gapMatrix n A c R e y i)
    U X Y s hn hf size room sp wid frozen (compatible (y:=y) (rank:=rank) i) (gap i)
    (GCols.gapMatrix_small (y:=y) mass i)
    (fun i => AllBlocks.active A n (R.id i)) (model_hit (y:=y) (rank:=rank) i) (est.sizes i)

end XYSort.RAM.PCols
end

-- Solutions.GramAfter
section
namespace XYSort.RAM.Request
open MS Finset Endpt GapQueries Blocks Cross Signed Gap Gap.OpMap Filter FP.GB
set_option exponentiation.threshold 1100
variable {n M K W q H : ℕ} {s z v : Data} {J G : Finset (Fin M)}
    {P Q : Fin M → IndexPair n} {ε : ℝ} {tag : Fin M → Fin (matchingCount n)}
    {D : HeavyData n M K} {T : RoundTape n} {hp : 0<n}
    {B : Batches tag P Q (lightR n) K} {α : Fin M → Fin M → ℚ}
    {U : Program} {S : Fast.Scheme} {δ : Fin M → ℝ}
    {L : Bins.Layout (Bins.enumTimes (G∪J)) δ}
noncomputable section
open Cut Cut.Columns
local notation "A₀" => (selectedPlan tag P Q D T hp G J α L)
local notation "F₀" => (goodRows tag P Q D T hp)
local notation "C₀" => (compactGaps P Q (transforms tag P Q D T hp) (G∪J))
variable {l : ℕ} {rowsPart : RowPartition (((selectedPlan tag P Q D T hp G J α L)).kept n (Hpar n) (goodRows tag P Q D T hp)) (((selectedPlan tag P Q D T hp G J α L)).block (Hpar n)) l}
    {e : Order (selectedPlan tag P Q D T hp G J α L) n} {y : (physical n (selectedPlan tag P Q D T hp G J α L) (compactGaps P Q (transforms tag P Q D T hp) (G∪J)) rowsPart e).Tape n}
local notation "D₀" => (physical n A₀ C₀ rowsPart e)
local notation "g₀" => (matrixRows tag P Q D T hp)
local notation "q₀" => (Finset.card (sources D T))
set_option quotPrecheck false in
local notation "r₀" => (fun j : J => Fin.val (Cut.Columns.pidx (show J⊆G∪J from subset_union_right) j))
local notation "m₀" => (PCols.model n A₀ C₀ rowsPart e y r₀)
local notation "a₀" => (arena S H n q₀ J.card)
local notation "f₀" => (G∪J)
local notation "dbl₀" => (Dual.fullMap tag P Q D T hp (Bins.enumTimes f₀))
local notation "view₀" => (GCols.model (α:=α) (w:=formWeights tag P Q D T hp J)
  (rep:=reps n L) (r:=chosenPeriod n L (formWeights tag P Q D T hp J) F₀)
  n L C₀ rowsPart e y tag P Q dbl₀)
local notation "wid₀" => (fullWidth S H n q₀ J.card)
local notation "live₀" => (fun i => AllBlocks.active A₀ n (rowsPart.id i))
local notation "ker₀" => (PCols.kernel g₀ J)
local notation "den₀" => (PCols.den g₀ J)
variable {h : Sampled S H s v tag P Q D T hp G J α L rowsPart e y}
theorem Panel.frozen (p : Panel h z) : PCols.Frozen z m₀ q₀ wid₀ := by
  by_cases zero : J.card=0
  · obtain ⟨d,N,a,b⟩ := p.pivots
    refine ⟨d,N,a,b.ready,?_,?_⟩
    · change 0<J.card → _
      intro pos
      omega
    · intro _ j
      have : j.val<J.card := j.isLt
      omega
  · rw [fullWidth,if_neg zero]
    exact p.pivots

end
end XYSort.RAM.Request
end

-- Solutions.GramOracle
section
namespace XYSort.RAM.Request
open MS Finset Endpt GapQueries Blocks Cross Signed Gap Gap.OpMap Filter FP.GB
set_option exponentiation.threshold 1100
variable {n M K W q H : ℕ} {s z v : Data} {J G : Finset (Fin M)}
    {P Q : Fin M → IndexPair n} {ε : ℝ} {tag : Fin M → Fin (matchingCount n)}
    {D : HeavyData n M K} {T : RoundTape n} {hp : 0<n}
    {B : Batches tag P Q (lightR n) K} {α : Fin M → Fin M → ℚ}
    {U : Program} {S : Fast.Scheme} {δ : Fin M → ℝ}
    {L : Bins.Layout (Bins.enumTimes (G∪J)) δ}
noncomputable section
open Cut Cut.Columns
local notation "A₀" => (selectedPlan tag P Q D T hp G J α L)
local notation "F₀" => (goodRows tag P Q D T hp)
local notation "C₀" => (compactGaps P Q (transforms tag P Q D T hp) (G∪J))
variable {l : ℕ} {rowsPart : RowPartition (((selectedPlan tag P Q D T hp G J α L)).kept n (Hpar n) (goodRows tag P Q D T hp)) (((selectedPlan tag P Q D T hp G J α L)).block (Hpar n)) l}
    {e : Order (selectedPlan tag P Q D T hp G J α L) n} {y : (physical n (selectedPlan tag P Q D T hp G J α L) (compactGaps P Q (transforms tag P Q D T hp) (G∪J)) rowsPart e).Tape n}
local notation "D₀" => (physical n A₀ C₀ rowsPart e)
local notation "g₀" => (matrixRows tag P Q D T hp)
local notation "q₀" => (Finset.card (sources D T))
local notation "a₀" => (arena S H n q₀ J.card)
local notation "f₀" => (G∪J)
local notation "dbl₀" => (Dual.fullMap tag P Q D T hp (Bins.enumTimes f₀))
local notation "view₀" => (GCols.model (α:=α) (w:=formWeights tag P Q D T hp J)
  (rep:=reps n L) (r:=chosenPeriod n L (formWeights tag P Q D T hp J) F₀)
  n L C₀ rowsPart e y tag P Q dbl₀)
local notation "wid₀" => (fullWidth S H n q₀ J.card)
local notation "live₀" => (fun i => AllBlocks.active A₀ n (rowsPart.id i))
local notation "ker₀" => (PCols.kernel g₀ J)
local notation "den₀" => (PCols.den g₀ J)
variable {h : Sampled S H s v tag P Q D T hp G J α L rowsPart e y}


end
end XYSort.RAM.Request
end

section
open XYSort XYSort.RAM XYSort.RAM.Request
open MS Finset Endpt GapQueries Blocks Cross Signed Gap Gap.OpMap Filter FP.GB
set_option exponentiation.threshold 1100
variable {n M K W q H : ℕ} {s z v : Data} {J G : Finset (Fin M)}
    {P Q : Fin M → IndexPair n} {ε : ℝ} {tag : Fin M → Fin (matchingCount n)}
    {D : HeavyData n M K} {T : RoundTape n} {hp : 0<n}
    {B : Batches tag P Q (lightR n) K} {α : Fin M → Fin M → ℚ}
    {U : Program} {S : Fast.Scheme} {δ : Fin M → ℝ}
    {L : Bins.Layout (Bins.enumTimes (G∪J)) δ}
noncomputable section
open Cut Cut.Columns
local notation "A₀" => (selectedPlan tag P Q D T hp G J α L)
local notation "F₀" => (goodRows tag P Q D T hp)
local notation "C₀" => (compactGaps P Q (transforms tag P Q D T hp) (G∪J))
variable {l : ℕ} {rowsPart : RowPartition (((selectedPlan tag P Q D T hp G J α L)).kept n (Hpar n) (goodRows tag P Q D T hp)) (((selectedPlan tag P Q D T hp G J α L)).block (Hpar n)) l}
    {e : Order (selectedPlan tag P Q D T hp G J α L) n} {y : (physical n (selectedPlan tag P Q D T hp G J α L) (compactGaps P Q (transforms tag P Q D T hp) (G∪J)) rowsPart e).Tape n}
local notation "D₀" => (physical n A₀ C₀ rowsPart e)
local notation "g₀" => (matrixRows tag P Q D T hp)
local notation "q₀" => (Finset.card (sources D T))
local notation "a₀" => (arena S H n q₀ J.card)
local notation "f₀" => (G∪J)
local notation "dbl₀" => (Dual.fullMap tag P Q D T hp (Bins.enumTimes f₀))
local notation "view₀" => (GCols.model (α:=α) (w:=formWeights tag P Q D T hp J)
  (rep:=reps n L) (r:=chosenPeriod n L (formWeights tag P Q D T hp J) F₀)
  n L C₀ rowsPart e y tag P Q dbl₀)
local notation "wid₀" => (fullWidth S H n q₀ J.card)
local notation "live₀" => (fun i => AllBlocks.active A₀ n (rowsPart.id i))
local notation "ker₀" => (PCols.kernel g₀ J)
local notation "den₀" => (PCols.den g₀ J)
variable {h : Sampled S H s v tag P Q D T hp G J α L rowsPart e y}
theorem solution (p : Post h z) (X Y : Fin n → ℝ)
    (old : Recovered U s B D T hp G J α) (ph : Supported S H n U)
    (hm : M≤n^2) (size : FP.WLS.Block.WidthOK n)
    (room : PCols.ratioRoom n H (radix U n))
    (width : ∀ q k : ℕ, q≤sourceLimit n → 0<k → k≤q →
      ((arena S H n q k).q:ℝ)≤(n:ℝ)^(51/100:ℝ)) :
    AllBlocks.Available U X Y (PCols.oracle H) q₀ J.card wid₀ D₀ y rowsPart.id live₀ z := by
  have hn := ph.large
  have hw (pos : 0<J.card) :
      wid₀≤n ∧ PCols.ratioHeight n q₀+2≤wid₀ ∧ (wid₀:ℝ)≤(n:ℝ)^(4/5:ℝ) := by
    have le := old.selection.basis.size
    have qle := old.selection.system.inputCount.le
    refine ⟨?_,p.width,?_⟩
    · rw [fullWidth,if_neg pos.ne']
      exact ph.ad.width _ _ qle pos le
    · rw [fullWidth,if_neg pos.ne']
      refine (width _ _ qle pos le).trans (Real.rpow_le_rpow_of_exponent_le ?_ ?_)
      · exact_mod_cast (by omega : 1≤n)
      · norm_num
  exact PCols.available U X Y z hn ph.toPhase.factor size room (h.pcolSpace ph hm old) hw
    (fun t ht => (Nat.le_add_left _ _).trans (p.mass _ ht)) p.toPanel.frozen p.gaps p.estimate
end
end
