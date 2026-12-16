-- Prove2me | solution 1 for XYSort.RAM.Request.gather_run
-- status  : ACCEPTED   (prove)
-- author  : @orz
-- created : 2026-12-16T10:02:30.376561+00:00
-- url     : https://prove2.me/submissions/609cbc18-8de6-4f8f-a157-2a907032596f

import Definitions.hex_5f.hex_c9.Def_XYSortInterfaces
import Theorems.hex_dc.hex_d2.Thm_XYSort_RAM_Request_buildPlan_run

-- Solutions.WordSample
section
namespace XYSort
open Finset
namespace WordDraw
variable {ι : Type} [Fintype ι] [DecidableEq ι] {B : ℕ}
variable (k : ι → ℕ) (hk : ∀ i, 0 < k i)
/-- One fresh radix-B word per coordinate. The coordinate is accepted only
in the initial whole number of equal-length blocks. -/
def accept (w : ι → Fin B) : Prop :=
  ∀ i, (w i).val < B / k i * k i

def accepted (B : ℕ) (k : ι → ℕ) (hk : ∀ i, 0 < k i)
    (event : Finset (∀ i, Fin (k i))) : Finset (ι → Fin B) :=
  univ.filter fun w => (∀ i, (w i).val < B / k i * k i) ∧ draw k hk w ∈ event

def failures (B : ℕ) (k : ι → ℕ) (hk : ∀ i, 0 < k i)
    (event : Finset (∀ i, Fin (k i))) : Finset (ι → Fin B) :=
  univ.filter fun w => ¬(∀ i, (w i).val < B / k i * k i) ∨ draw k hk w ∈ event

omit [Fintype ι] [DecidableEq ι] in
private theorem combine_lt (v : ∀ i, Fin (k i)) (q : ∀ i, Fin (B / k i)) (i : ι) :
    (v i).val + (q i).val * k i < B / k i * k i := by
  have h := Nat.mul_le_mul_right (k i) (show (q i).val+1 ≤ B / k i from (q i).isLt)
  rw [Nat.succ_mul] at h
  omega

def combine (B : ℕ) (k : ι → ℕ) (v : ∀ i, Fin (k i)) (q : ∀ i, Fin (B / k i))
    (i : ι) : Fin B :=
  ⟨(v i).val + (q i).val * k i, (combine_lt k v q i).trans_le (Nat.div_mul_le_self B _)⟩

omit [Fintype ι] [DecidableEq ι] in
theorem draw_combine (v : ∀ i, Fin (k i)) (q : ∀ i, Fin (B / k i)) :
    draw k hk (combine B k v q) = v := by
  funext i
  apply Fin.ext
  exact (Nat.add_mul_mod_self_right _ _ _).trans (Nat.mod_eq_of_lt (v i).isLt)

omit [Fintype ι] [DecidableEq ι] in
include hk in
private theorem div_combine (v : ∀ i, Fin (k i)) (q : ∀ i, Fin (B / k i)) (i : ι) :
    (combine B k v q i).val / k i = (q i).val := by
  change ((v i).val + (q i).val * k i) / k i = (q i).val
  rw [Nat.add_mul_div_right _ _ (hk i),Nat.div_eq_of_lt (v i).isLt,zero_add]

/-- Every successful output has exactly the same number of preimages.
Thus conditioning all words on acceptance gives the product of the
independent uniform draws even with different coordinate sizes. -/
theorem accepted_count (B : ℕ) (k : ι → ℕ) (hk : ∀ i, 0 < k i)
    (event : Finset (∀ i, Fin (k i))) :
    (accepted B k hk event).card = event.card * Fintype.card (∀ i, Fin (B / k i)) := by
  let C := event ×ˢ (univ : Finset (∀ i, Fin (B / k i)))
  have count : C.card = event.card * Fintype.card (∀ i, Fin (B / k i)) := by
    unfold C; rw [card_product,card_univ]
  rw [← count]
  symm
  refine card_bij (fun p _ => combine B k p.1 p.2) ?_ ?_ ?_
  · intro p hp
    exact mem_filter.mpr ⟨mem_univ _,combine_lt k p.1 p.2,
      by rw [draw_combine]; exact (mem_product.mp hp).1⟩
  · rintro ⟨v,q⟩ _ ⟨v',q'⟩ _ he
    change combine B k v q = combine B k v' q' at he
    apply Prod.ext
    · exact (draw_combine k hk v q).symm.trans
        ((congrArg (draw k hk) he).trans (draw_combine k hk v' q'))
    · funext i
      apply Fin.ext
      exact (div_combine k hk v q i).symm.trans
        ((congrArg (fun w => (w i).val / k i) he).trans (div_combine k hk v' q' i))
  · intro w hw
    obtain ⟨ha,hv⟩ := (mem_filter.mp hw).2
    let q : ∀ i, Fin (B / k i) := fun i =>
      ⟨(w i).val / k i,(Nat.div_lt_iff_lt_mul (hk i)).mpr (ha i)⟩
    refine ⟨(draw k hk w,q),mem_product.mpr ⟨hv,mem_univ _⟩,?_⟩
    exact funext fun i => Fin.ext (Nat.mod_add_div' (w i).val (k i))

def miss (B : ℕ) (k : ι → ℕ) (i : ι) : Finset (ι → Fin B) :=
  univ.filter fun w => B / k i * k i ≤ (w i).val

/-- Swapping a fresh word into coordinate i and saving its offset in
the leftover block shows that the chance of that rejection is at most kᵢ/B. -/
theorem miss_count (B : ℕ) (k : ι → ℕ) (hk : ∀ i, 0 < k i) (i : ι) :
    (miss B k i).card * B ≤ k i * Fintype.card (ι → Fin B) := by
  let T := miss B k i ×ˢ (univ : Finset (Fin B))
  let U := range (k i) ×ˢ (univ : Finset (ι → Fin B))
  let p := B / k i * k i
  let f (z : (ι → Fin B) × Fin B) := ((z.1 i).val - p,Function.update z.1 i z.2)
  have h : T.card ≤ U.card := by
    apply card_le_card_of_injOn f
    · intro z hz
      have upper : B < p + k i := Nat.lt_div_mul_add (hk i)
      have good : (z.1 i).val - p < k i := by have := hk i; omega
      exact mem_product.mpr ⟨mem_range.mpr good,mem_univ _⟩
    · rintro ⟨x,b⟩ hx ⟨y,c⟩ hy he
      have hi : p ≤ (x i).val := (mem_filter.mp (mem_product.mp hx).1).2
      have hj : p ≤ (y i).val := (mem_filter.mp (mem_product.mp hy).1).2
      have sub : (x i).val - p = (y i).val - p := congrArg Prod.fst he
      have eq : Function.update x i b = Function.update y i c := congrArg Prod.snd he
      apply Prod.ext
      · funext j
        by_cases e : j = i
        · subst j; exact Fin.ext (show (x i).val = (y i).val by omega)
        · simpa [e] using congrFun eq j
      · simpa using congrFun eq i
  simpa only [T,U,card_product,card_univ,Fintype.card_fin,card_range] using h

theorem accepted_fraction (B : ℕ) (k : ι → ℕ) (hk : ∀ i, 0 < k i)
    (event : Finset (∀ i, Fin (k i))) :
    (accepted B k hk event).card * Fintype.card (∀ i, Fin (k i)) ≤
      event.card * Fintype.card (ι → Fin B) := by
  rw [accepted_count,mul_assoc]
  apply Nat.mul_le_mul_left
  simp only [Fintype.card_pi,Fintype.card_fin,← prod_mul_distrib]
  exact prod_le_prod (fun _ _ => Nat.zero_le _) (fun i _ => Nat.div_mul_le_self B (k i))

/-- A single union bound pays for all rejections and the original event
on independent draws, with no factor from conditioning. -/
theorem probability (B : ℕ) (k : ι → ℕ) (hk : ∀ i, 0 < k i) (hb : 0 < B)
    (bad : Finset (∀ i, Fin (k i))) :
    ((failures B k hk bad).card:ℝ) / Fintype.card (ι → Fin B) ≤
      (bad.card:ℝ) / Fintype.card (∀ i, Fin (k i)) + ∑ i, (k i:ℝ)/B := by
  let T := accepted B k hk bad
  let U := univ.biUnion (miss B k)
  have sub : failures B k hk bad ⊆ T ∪ U := by
    intro w hw
    by_cases h : accept k w
    · exact mem_union_left _ (mem_filter.mpr ⟨mem_univ _,h,((mem_filter.mp hw).2.resolve_left
        (not_not.mpr h))⟩)
    · unfold accept at h
      obtain ⟨i,hi⟩ := not_forall.mp h
      exact mem_union_right _ (mem_biUnion.mpr
        ⟨i,mem_univ _,mem_filter.mpr ⟨mem_univ _,le_of_not_gt hi⟩⟩)
  have base : (0:ℝ) < B := Nat.cast_pos.mpr hb
  have words : (0:ℝ) < Fintype.card (ι → Fin B) := by
    rw [Fintype.card_fun,Fintype.card_fin]; positivity
  have outputs : (0:ℝ) < Fintype.card (∀ i, Fin (k i)) := by
    rw [Fintype.card_pi]
    exact Nat.cast_pos.mpr (prod_pos (fun i _ => by simpa using hk i))
  have hc : ((failures B k hk bad).card:ℝ) ≤ (T.card:ℝ) + ∑ i, ((miss B k i).card:ℝ) := by
    exact_mod_cast (card_le_card sub).trans ((card_union_le _ _).trans
      (Nat.add_le_add_left card_biUnion_le T.card))
  apply (div_le_div_of_nonneg_right hc words.le).trans
  rw [add_div]
  apply add_le_add
  · apply (div_le_div_iff₀ words outputs).mpr
    exact_mod_cast accepted_fraction B k hk bad
  · simp_rw [div_eq_mul_inv,sum_mul]
    apply sum_le_sum
    intro i _
    rw [← div_eq_mul_inv,← div_eq_mul_inv]
    apply (div_le_div_iff₀ words base).mpr
    exact_mod_cast miss_count B k hk i

end WordDraw
end XYSort
end

-- Solutions.Binning
section
namespace XYSort.Blocks
open Finset
variable {M : ℕ}
/-- Section 5.4. Start at the first listed time and remove all listed gaps
strictly below twice its gap. Repeating on the tail produces successive
nonempty bins. An unlisted time inherits the bin of the last listed time
at or before it, even when its own gap lies far above the bin. -/
theorem binning (A : Finset (Fin M)) (δ : Fin M → ℝ)
    (hmono : Monotone δ) (hpos : ∀ t ∈ A, 0 < δ t) :
    ∃ (N : ℕ) (μ : ℕ → ℝ) (bin : Fin M → ℕ),
      N ≤ A.card ∧
      (∀ i, i+1 < N → 2 * μ i ≤ μ (i+1)) ∧
      (∀ i < N, 0 < μ i) ∧
      Monotone bin ∧
      (∀ t, (∃ j ∈ A, j ≤ t) → bin t < N ∧ μ (bin t) ≤ δ t) ∧
      (∀ t ∈ A, δ t < 2 * μ (bin t)) ∧
      (∀ i < N, ∃ j ∈ A, bin j = i ∧ μ i = δ j ∧ ∀ k ∈ A, bin k = i → j ≤ k) ∧
      (∀ t j, j ∈ A → j ≤ t → (∀ k ∈ A, k ≤ t → k ≤ j) → bin j = bin t) := by
  induction A using Finset.strongInductionOn with
  | _ A ih =>
    by_cases hA : A.Nonempty
    · let l := A.min' hA
      have hl : l ∈ A := A.min'_mem hA
      have hmin (t) (ht : t ∈ A) : l ≤ t := A.min'_le t ht
      let B := A.filter fun t => 2 * δ l ≤ δ t
      have hB : B ⊂ A := filter_ssubset.mpr
        ⟨l,hl,(lt_mul_of_one_lt_left (hpos l hl) one_lt_two).not_ge⟩
      obtain ⟨N,μ,bin,hN,hd,hμ,hm,hb,hu,hfirst,hlast⟩ :=
        ih B hB (fun t ht => hpos t (hB.1 ht))
      let E := fun t => ∃ j ∈ B, j ≤ t
      have tailMem (t) (ht : t ∈ A) (he : E t) : t ∈ B := by
        obtain ⟨j,hj,hjt⟩ := he
        exact mem_filter.mpr ⟨ht,(mem_filter.mp hj).2.trans (hmono hjt)⟩
      let bin' := fun t => if E t then bin t + 1 else 0
      let μ' : ℕ → ℝ := fun i => Nat.casesOn i (δ l) μ
      refine ⟨N+1,μ',bin',hN.trans_lt (card_lt_card hB),?_,?_,?_,?_,?_,?_,?_⟩
      · rintro (_|i) hi
        · obtain ⟨j,hj,_,he,_⟩ := hfirst 0 (Nat.lt_of_succ_lt_succ hi)
          change 2 * δ l ≤ μ 0
          rw [he]
          exact (mem_filter.mp hj).2
        · exact hd i (Nat.lt_of_succ_lt_succ hi)
      · rintro (_|i) hi
        · exact hpos l hl
        · exact hμ i (Nat.lt_of_succ_lt_succ hi)
      · intro i j hij
        unfold bin'
        by_cases he : E i
        · have he' : E j := by
            obtain ⟨k,hk,hki⟩ := he
            exact ⟨k,hk,hki.trans hij⟩
          rw [if_pos he,if_pos he']
          exact Nat.succ_le_succ (hm hij)
        · rw [if_neg he]
          exact Nat.zero_le _
      · rintro t ⟨j,hj,hjt⟩
        unfold bin'
        by_cases he : E t
        · rw [if_pos he]
          exact ⟨Nat.succ_lt_succ (hb t he).1,(hb t he).2⟩
        · rw [if_neg he]
          exact ⟨Nat.zero_lt_succ _,hmono ((hmin _ hj).trans hjt)⟩
      · intro t ht
        unfold bin'
        by_cases he : E t
        · rw [if_pos he]
          exact hu t (tailMem t ht he)
        · rw [if_neg he]
          exact lt_of_not_ge (fun h => he ⟨t,mem_filter.mpr ⟨ht,h⟩,le_rfl⟩)
      · rintro (_|i) hi
        · have hne : ¬ E l := fun he =>
            (lt_mul_of_one_lt_left (hpos l hl) one_lt_two).not_ge (mem_filter.mp (tailMem l hl he)).2
          exact ⟨l,hl,if_neg hne,rfl,fun k hk _ => hmin k hk⟩
        · obtain ⟨j,hj,he,hej,hjmin⟩ := hfirst i (Nat.lt_of_succ_lt_succ hi)
          have hEj : E j := ⟨j,hj,le_rfl⟩
          refine ⟨j,hB.1 hj,by simp [bin',hEj,he],hej,?_⟩
          intro k hk hk'
          unfold bin' at hk'
          split at hk'
          · next hEk => exact hjmin k (tailMem k hk hEk) (Nat.succ.inj hk')
          · contradiction
      · intro t j hj hjt hjmax
        unfold bin'
        by_cases he : E t
        · have he' : E j := by
            obtain ⟨k,hk,hkt⟩ := he
            exact ⟨k,hk,hjmax k (hB.1 hk) hkt⟩
          rw [if_pos he',if_pos he,hlast t j (tailMem j hj he') hjt
            (fun k hk => hjmax k (hB.1 hk))]
        · have he' : ¬ E j := by
            rintro ⟨k,hk,hkj⟩
            exact he ⟨k,hk,hkj.trans hjt⟩
          rw [if_neg he',if_neg he]
    · refine ⟨0,fun _ => 0,fun _ => 0,?_⟩
      simp [not_nonempty_iff_eq_empty.mp hA,monotone_const]

end XYSort.Blocks
end

-- Solutions.Pivots
section
namespace XYSort
open Finset Module
variable {m q : ℕ}
namespace PivotBasis
variable {g : Fin m → Fin q → ℚ} {good P : Finset (Fin m)} {α : Fin m → Fin m → ℚ}
/-- The change of variables works simultaneously for every good row. -/
theorem assignment (h : PivotBasis g good P α) (v : Fin m → ℚ) :
    ∃ u : Fin q → ℚ, ∀ t ∈ good, ∑ i, g t i * u i = ∑ j ∈ P, α t j * v j := by
  obtain ⟨u,hu⟩ := h.realize v
  refine ⟨u,?_⟩
  intro t ht
  have eq (i : Fin q) : g t i = ∑ j ∈ P, α t j * g j i := by
    simpa [Finset.sum_apply] using congrFun (h.expansion _ ht).symm i
  simp_rw [eq, sum_mul, mul_assoc]
  rw [sum_comm]
  apply sum_congr rfl
  intro j hj
  rw [← mul_sum,hu j hj]

end PivotBasis
end XYSort
end

-- Solutions.OrderCount
section
namespace XYSort
open Finset
variable {n : ℕ}
def IsSumRank (r : Cell n → ℕ) : Prop :=
  Function.Injective r ∧ (∀ p, r p < n^2) ∧
    ∃ A B : Fin n → ℤ, ∀ p q : Cell n, r p < r q ↔
      val A B p < val A B q ∨
      (val A B p = val A B q ∧ (p.1 < q.1 ∨ (p.1 = q.1 ∧ p.2 < q.2)))

end XYSort
end

-- Solutions.AllRanks
section
namespace XYSort
open Finset
noncomputable def allRanks (n : ℕ) : Finset (Cell n → ℕ) := by
  classical
  exact (univ.image fun r : Cell n → Fin (n^2) => fun p => (r p).val).filter IsSumRank

variable {n : ℕ}
@[simp] theorem mem_allRanks {r : Cell n → ℕ} : r ∈ allRanks n ↔ IsSumRank r := by
  classical
  unfold allRanks
  rw [mem_filter]
  exact ⟨And.right, fun h => ⟨mem_image.mpr ⟨fun p => ⟨r p,h.2.1 p⟩,mem_univ _,rfl⟩,h⟩⟩

private theorem mem_predecessors (A B : Fin n → ℤ) (p q : Cell n) :
    p ∈ predecessors A B q ↔ before A B p q := by
  classical
  simp [predecessors]

private theorem before_total (A B : Fin n → ℤ) (p q : Cell n) (h : p ≠ q) :
    before A B p q ∨ before A B q p := by
  have hh : p.1 ≠ q.1 ∨ p.2 ≠ q.2 := by
    by_contra! he
    exact h (Prod.ext he.1 he.2)
  unfold before
  omega

private theorem sumRank_lt (A B : Fin n → ℤ) (p q : Cell n) (h : before A B p q) :
    sumRank A B p < sumRank A B q := by
  apply card_lt_card
  constructor
  · intro x hx
    rw [mem_predecessors] at hx ⊢
    unfold before at *
    omega
  · intro hsub
    have hself := (mem_predecessors A B p p).mp (hsub ((mem_predecessors A B p q).mpr h))
    unfold before at hself
    omega

theorem sumRank_lt_iff (A B : Fin n → ℤ) (p q : Cell n) :
    sumRank A B p < sumRank A B q ↔ val A B p < val A B q ∨
      (val A B p = val A B q ∧ (p.1 < q.1 ∨ (p.1 = q.1 ∧ p.2 < q.2))) := by
  refine ⟨fun h => ?_,sumRank_lt A B p q⟩
  have hne : p ≠ q := ne_of_apply_ne (sumRank A B) h.ne
  exact (before_total A B p q hne).resolve_right fun h' => h.asymm (sumRank_lt A B q p h')

theorem sumRank_mem (A B : Fin n → ℤ) : sumRank A B ∈ allRanks n := by
  apply mem_allRanks.mpr
  refine ⟨?_,?_,A,B,sumRank_lt_iff A B⟩
  · intro p q he
    by_contra hne
    rcases before_total A B p q hne with h | h
    · exact (sumRank_lt A B p q h).ne he
    · exact (sumRank_lt A B q p h).ne he.symm
  · intro p
    have h : predecessors A B p ⊂ univ := by
      refine ⟨subset_univ _,fun hs => ?_⟩
      have hself := (mem_predecessors A B p p).mp (hs (mem_univ p))
      unfold before at hself
      omega
    simpa [sumRank,Cell,Fintype.card_prod,pow_two] using card_lt_card h

end XYSort
end

-- Solutions.BinCuts
section
namespace XYSort
open Finset
theorem mem_allowedCuts {N c : ℕ} {W : ℕ → ℕ} :
    c ∈ allowedCuts N W ↔ c + 1 < N ∧ binScan W (c+1) = 0 ∧ binReverse N W (c+1) = 0 := by
  simp only [allowedCuts, forbiddenCuts, mem_sdiff, mem_range, mem_filter]
  omega

end XYSort
end

-- Solutions.BlockFeasible
section
namespace XYSort
open Finset
open scoped Classical
namespace Blocks
variable {P G : Type} [Fintype P] [Fintype G]
variable {C : Finset ℕ} {W : ℕ → ℕ} {μ : ℕ → ℝ}
variable {n ℓ b : ℕ} {g : ℝ}
theorem sum_binWeight {ι : Type} (S : Finset ι) (p w : ι → ℕ) (B : Finset ℕ) :
    ∑ i ∈ B, binWeight S p w i = ∑ j ∈ S with p j ∈ B, w j := by
  simp only [binWeight, sum_filter]
  rw [sum_comm]
  apply sum_congr rfl
  intro i _
  rw [sum_ite_eq]

end Blocks
end XYSort
end

-- Solutions.Blocks
section
namespace XYSort
open Finset
/-- Inclusive left endpoint, zero for the initial block. -/
def blockStart (N : ℕ) (C : Finset ℕ) (b : ℕ) : ℕ :=
  ((blockEnds N C).filter (· < b)).sup id

variable {N i a b H r : ℕ} {C : Finset ℕ} {W : ℕ → ℕ}
theorem mem_blockEnds : b ∈ blockEnds N C ↔ b ≤ N ∧ 0 < b ∧ (b = N ∨ b-1 ∈ C) := by
  simp [blockEnds]

theorem end_le_start (ha : a ∈ blockEnds N C) (hab : a < b) : a ≤ blockStart N C b :=
  le_sup (f := id) (mem_filter.mpr ⟨ha,hab⟩)

theorem block_membership (hb : b ∈ blockEnds N C) :
    b ≤ N ∧ blockStart N C b < b ∧
    (blockStart N C b = 0 ∨ blockStart N C b - 1 ∈ C) ∧
    (b = N ∨ b - 1 ∈ C) ∧
    ∀ c ∈ Ico (blockStart N C b) (b-1), c ∉ C := by
  obtain ⟨hN,hb',hcut⟩ := mem_blockEnds.mp hb
  have prev : blockStart N C b < b ∧ (blockStart N C b = 0 ∨ blockStart N C b - 1 ∈ C) := by
    unfold blockStart
    by_cases h : ((blockEnds N C).filter (· < b)).Nonempty
    · obtain ⟨a,ha,hmax⟩ := exists_mem_eq_sup _ h id
      obtain ⟨ha,hlt⟩ := mem_filter.mp ha
      rw [hmax]
      exact ⟨hlt,Or.inr ((mem_blockEnds.mp ha).2.2.resolve_left (by omega))⟩
    · rw [not_nonempty_iff_eq_empty.mp h,sup_empty]
      exact ⟨hb',Or.inl rfl⟩
  refine ⟨hN,prev.1,prev.2,hcut,?_⟩
  intro c hc h
  obtain ⟨h₁,h₂⟩ := mem_Ico.mp hc
  have hc' : c+1 ∈ blockEnds N C :=
    mem_blockEnds.mpr ⟨by omega,by omega,Or.inr (by simpa using h)⟩
  have := end_le_start hc' (show c+1 < b by omega)
  omega

theorem blockOf_mem (C : Finset ℕ) (hi : i < N) :
    blockOf N C i ∈ blockEnds N C ∧ i ∈ Ico (blockStart N C (blockOf N C i)) (blockOf N C i) := by
  let S := (blockEnds N C).filter (i < ·)
  have h : S.Nonempty :=
    ⟨N,mem_filter.mpr ⟨mem_blockEnds.mpr ⟨le_rfl,by omega,Or.inl rfl⟩,hi⟩⟩
  have he : blockOf N C i = S.min' h := dif_pos h
  rw [he]
  obtain ⟨hm,hi'⟩ := mem_filter.mp (min'_mem S h)
  refine ⟨hm,mem_Ico.mpr ⟨Finset.sup_le ?_,hi'⟩⟩
  intro a ha
  obtain ⟨ha,hlt⟩ := mem_filter.mp ha
  exact le_of_not_gt (fun hia => hlt.not_ge (min'_le S a (mem_filter.mpr ⟨ha,hia⟩)))

theorem block_disjoint (N : ℕ) (C : Finset ℕ) :
    (blockEnds N C : Set ℕ).PairwiseDisjoint fun b => Ico (blockStart N C b) b := by
  intro a ha b hb hne
  refine disjoint_left.mpr ?_
  intro i hi hj
  obtain ⟨hi₁,hi₂⟩ := mem_Ico.mp hi
  obtain ⟨hj₁,hj₂⟩ := mem_Ico.mp hj
  rcases lt_or_gt_of_ne hne with h | h
  · exact hi₂.not_ge ((end_le_start ha h).trans hj₁)
  · exact hj₂.not_ge ((end_le_start hb h).trans hi₁)

theorem blockOf_eq (hb : b ∈ blockEnds N C) (hi : i ∈ Ico (blockStart N C b) b) :
    blockOf N C i = b := by
  have ⟨he,hm⟩ := blockOf_mem C ((mem_Ico.mp hi).2.trans_le (mem_blockEnds.mp hb).1)
  by_contra h
  exact disjoint_left.mp (block_disjoint N C he hb h) hm hi

/-- Any term from a different, no later bin is separated by a selected cut. -/
theorem earlier_cut (hab : a ≤ b) (hb : b < N) (hne : blockOf N C a ≠ blockOf N C b) :
    ∃ c ∈ C, a ≤ c ∧ c < b := by
  obtain ⟨he,hm⟩ := blockOf_mem C hb
  obtain ⟨hl,hr⟩ := mem_Ico.mp hm
  have ha : a < blockStart N C (blockOf N C b) :=
    lt_of_not_ge (fun h => hne (blockOf_eq he (mem_Ico.mpr ⟨h,hab.trans_lt hr⟩)))
  have hcut := (block_membership he).2.2.1.resolve_left (by omega)
  exact ⟨_,hcut,by omega,by omega⟩

theorem same_block_iff (hab : a ≤ b) (hb : b < N) :
    blockOf N C a = blockOf N C b ↔ ¬ ∃ c ∈ C, a ≤ c ∧ c < b := by
  constructor
  · rintro he ⟨c,hc,ha,hb'⟩
    have hm := (blockOf_mem C (hab.trans_lt hb)).2
    rw [he] at hm
    obtain ⟨hend,hmb⟩ := blockOf_mem C hb
    have := (mem_Ico.mp hm).1
    have := (mem_Ico.mp hmb).2
    exact (block_membership hend).2.2.2.2 c (mem_Ico.mpr (by omega)) hc
  · exact fun h => by_contra fun hn => h (earlier_cut hab hb hn)

end XYSort
end

-- Solutions.BlockSystem
section
namespace XYSort.Blocks
open Finset
variable {G : Type} [Fintype G] {M q N n H k a : ℕ}
    {good P : Finset (Fin M)} {α : Fin M → Fin M → ℚ}
/-- The original form is unchanged by the relabelling of coordinates. -/
theorem eval_reindex {m : Fin N → ℕ} (e : Listed m ≃ G) (x : G → ℝ) (c : G → ℤ) :
    Forest.eval (x ∘ e) (c ∘ e) = Forest.eval x c :=
  e.sum_comp (fun i => (c i : ℝ) * x i)

theorem mass_reindex {m : Fin N → ℕ} (e : Listed m ≃ G) (c : G → ℤ) :
    Forest.mass (c ∘ e) = Forest.mass c :=
  e.sum_comp (fun i => (c i).natAbs)

namespace Plan
end Plan
end XYSort.Blocks
end

-- Solutions.PivotLift
section
namespace XYSort.Blocks
open Finset
private theorem clear_pivot_denominators {q : ℕ} (x : Fin q → ℚ) :
    ∃ (s : ℤ) (u : Fin q → ℤ), 0 < s ∧ ∀ i, (u i : ℝ) = (s : ℝ) * (x i : ℝ) := by
  let d (i : Fin q) : ℤ := (x i).den
  let u (i : Fin q) := (∏ j ∈ univ.erase i, d j) * (x i).num
  have hd (i : Fin q) : 0 < d i := Nat.cast_pos.mpr (x i).den_pos
  refine ⟨∏ i, d i,u,prod_pos (fun i _ => hd i),?_⟩
  intro i
  have eq : (d i : ℝ) * (x i : ℝ) = ((x i).num : ℝ) := by
    simpa only [d, Rat.cast_mul, Rat.cast_intCast, Rat.cast_natCast, Int.cast_natCast] using
      congrArg (fun z : ℚ => (z : ℝ)) (Rat.den_mul_eq_num (x i))
  unfold u
  rw [← prod_erase_mul univ d (mem_univ i),Int.cast_mul,Int.cast_mul,mul_assoc,eq]

/-- Lift the pivot values back to integer coordinates. A single positive
multiplier works for all good comparisons, including dependent rows. -/
theorem lift_integer {M q : ℕ} {good P : Finset (Fin M)}
    {g : Fin M → Fin q → ℤ} {α : Fin M → Fin M → ℚ}
    (h : PivotBasis (ratRows g) good P α) (v : P → ℤ) :
    ∃ (s : ℤ) (u : Fin q → ℤ), 0 < s ∧ ∀ t ∈ good,
      Forest.eval (fun i => (u i : ℝ)) (g t) =
        (s:ℝ) * ∑ j : P, (α t j : ℝ) * (v j : ℝ) := by
  let w (j : Fin M) : ℤ := if hj : j ∈ P then v ⟨j,hj⟩ else 0
  obtain ⟨x,hx⟩ := h.assignment (fun j => (w j : ℚ))
  obtain ⟨s,u,hs,hu⟩ := clear_pivot_denominators x
  refine ⟨s,u,hs,?_⟩
  intro t ht
  have eq : ∑ i, (g t i : ℝ) * (x i : ℝ) = ∑ j ∈ P, (α t j : ℝ) * (w j : ℝ) := by
    simpa only [ratRows, Rat.cast_sum, Rat.cast_mul, Rat.cast_intCast] using
      congrArg (fun z : ℚ => (z : ℝ)) (hx t ht)
  calc
    _ = (s : ℝ) * ∑ i, (g t i : ℝ) * (x i : ℝ) := by
      rw [Forest.eval,mul_sum]
      exact sum_congr rfl fun i _ => by rw [hu,mul_left_comm]
    _ = _ := by
      rw [eq,← sum_coe_sort P (fun j => (α t j : ℝ) * (w j : ℝ))]
      simp [w]

end XYSort.Blocks
end

-- Solutions.Shifts
section
namespace XYSort.Blocks
open Finset
open scoped Classical
/-- Shift in bits, with r the bit bounds and V the pivot weights of blocks. -/
def shift (ℓ : ℕ) (r V : ℕ → ℕ) : ℕ → ℕ
  | 0 => 0
  | i+1 => shift ℓ r V i + r i + V i + V (i+1) + 100 * ℓ

variable {n ℓ N i j b : ℕ} {r V W : ℕ → ℕ} {C : Finset ℕ}
theorem shift_step :
    shift ℓ r V (i+1) = shift ℓ r V i + r i + V i + V (i+1) + 100 * ℓ := rfl

theorem shift_gap (ℓ : ℕ) (r V : ℕ → ℕ) (hij : i < j) :
    shift ℓ r V i + r i + (∑ k ∈ Icc i j, V k) + 100 * ℓ ≤ shift ℓ r V j := by
  induction j,hij using Nat.le_induction with
  | base =>
    rw [shift_step, sum_Icc_succ_top (by omega), Icc_self, sum_singleton]
    omega
  | succ j hj ih =>
    rw [shift_step, sum_Icc_succ_top (by omega)]
    omega

theorem blockNo_mono (C : Finset ℕ) : Monotone (blockNo C) := by
  intro a b hab
  exact card_le_card (monotone_filter_right _ fun _ _ h => lt_of_lt_of_le h hab)

theorem blockNo_eq {a : ℕ} (hab : a ≤ b) :
    blockNo C a = blockNo C b ↔ localBin C b a := by
  have sub : C.filter (· < a) ⊆ C.filter (· < b) :=
    monotone_filter_right _ fun _ _ h => lt_of_lt_of_le h hab
  constructor
  · intro h
    refine ⟨hab,?_⟩
    rintro ⟨c,hc,ha,hb⟩
    have he := eq_of_subset_of_card_le sub (le_of_eq h.symm)
    have hm : c ∈ C.filter (· < b) := mem_filter.mpr ⟨hc,hb⟩
    rw [← he] at hm
    exact (mem_filter.mp hm).2.not_ge ha
  · rintro ⟨_,hn⟩
    unfold blockNo
    apply le_antisymm (card_le_card sub)
    apply card_le_card
    intro c hc
    obtain ⟨hc,hb⟩ := mem_filter.mp hc
    exact mem_filter.mpr ⟨hc,lt_of_not_ge (fun ha => hn ⟨c,hc,ha,hb⟩)⟩

theorem blockNo_iff_blockOf {a : ℕ} (hab : a ≤ b) (hb : b < N) :
    blockNo C a = blockNo C b ↔ blockOf N C a = blockOf N C b := by
  rw [blockNo_eq hab, same_block_iff hab hb]
  exact and_iff_right hab

/-- Aggregate the bin weights into consecutive block weights. -/
def blockWeight (N : ℕ) (C : Finset ℕ) (W : ℕ → ℕ) : ℕ → ℕ :=
  binWeight (range N) (blockNo C) W

theorem blockWeight_interval {a : ℕ} (C : Finset ℕ) (W : ℕ → ℕ) (hb : b < N) :
    ∑ i ∈ Icc a b, W i ≤ ∑ k ∈ Icc (blockNo C a) (blockNo C b), blockWeight N C W k := by
  rw [blockWeight, sum_binWeight]
  apply sum_le_sum_of_subset
  intro i hi
  obtain ⟨ha,h⟩ := mem_Icc.mp hi
  exact mem_filter.mpr ⟨mem_range.mpr (h.trans_lt hb),
    mem_Icc.mpr ⟨blockNo_mono C ha,blockNo_mono C h⟩⟩

/-- Shifted contribution from any earlier block. The spare 100ℓ bits
absorb the polynomial coefficient and the number of summands. -/
theorem earlier_shift {α x : ℝ} (hn : 0 < n) (hℓ : n ≤ 2^ℓ) (hij : i < j)
    (hα : |α| ≤ (n:ℝ)^4 * 2^(∑ k ∈ Icc i j, V k))
    (hx : |x| ≤ 2^(r i)) :
    |α * ((2:ℝ)^(shift ℓ r V i) * x)| ≤ 2^(shift ℓ r V j) / (n:ℝ)^50 := by
  have hnr : (n:ℝ) ≤ 2^ℓ := by exact_mod_cast hℓ
  have hgap := shift_gap ℓ r V hij
  rw [le_div_iff₀ (by positivity), abs_mul, abs_mul, abs_of_pos (by positivity : (0:ℝ) < 2^(shift ℓ r V i))]
  calc
    _ ≤ ((n:ℝ)^4 * 2^(∑ k ∈ Icc i j, V k)) * (2^(shift ℓ r V i) * 2^(r i)) *
        (n:ℝ)^50 := by gcongr
    _ = (2:ℝ)^(shift ℓ r V i + r i + (∑ k ∈ Icc i j, V k)) * (n:ℝ)^54 := by
      rw [pow_add,pow_add]; ring
    _ ≤ (2:ℝ)^(shift ℓ r V i + r i + (∑ k ∈ Icc i j, V k)) * ((2:ℝ)^ℓ)^54 := by gcongr
    _ ≤ _ := by
      rw [← pow_mul, ← pow_add]
      exact pow_le_pow_right₀ (by norm_num) (by omega)

/-- Shift prescribed for a bin, shared by all bins of its block. -/
def binShift (ℓ N : ℕ) (C : Finset ℕ) (r W : ℕ → ℕ) (a : ℕ) : ℕ :=
  shift ℓ r (blockWeight N C W) (blockNo C a)

variable {P G : Type} [Fintype P] [Fintype G]
/-- A family of terms (pivots or gaps) after shifting is bounded below by
its local sum times the block scale, less a term for each variable. -/
theorem shift_family
    (hn : 0 < n) (hℓ : n ≤ 2^ℓ) (hb : b < N)
    (p : P → ℕ) (α v : P → ℝ)
    (hp : ∀ k, α k ≠ 0 → p k ≤ b)
    (hα : ∀ k, α k ≠ 0 → |α k| ≤ (n:ℝ)^4 * 2^(∑ i ∈ Icc (p k) b, W i))
    (hv : ∀ k, α k ≠ 0 → |v k| ≤ 2^(r (blockNo C (p k)))) :
    let f := binShift ℓ N C r W
    (2:ℝ)^(f b) * (∑ k with localBin C b (p k), α k * v k) -
        Fintype.card P * (2^(f b) / (n:ℝ)^50) ≤
      ∑ k, α k * (2^(f (p k)) * v k) := by
  intro f
  let E : ℝ := 2^(f b) / (n:ℝ)^50
  have hE : 0 ≤ E := by unfold E; positivity
  rw [sum_filter,mul_sum,← card_univ, ← nsmul_eq_mul, ← sum_const, ← sum_sub_distrib]
  apply sum_le_sum
  intro k _
  by_cases h : α k = 0
  · simp [h, show (0:ℝ) ≤ 2^(f b) / (n:ℝ)^50 from hE]
  have hl := hp k h
  split_ifs with hs
  · have eq : f (p k) = f b := by
      dsimp [f, binShift]
      rw [(blockNo_eq hl).mpr hs]
    rw [eq, mul_left_comm]
    exact sub_le_self _ hE
  · rw [mul_zero, zero_sub]
    have hij : blockNo C (p k) < blockNo C b :=
      lt_of_le_of_ne (blockNo_mono C hl) (fun he => hs ((blockNo_eq hl).mp he))
    have hα' : |α k| ≤ (n:ℝ)^4 * 2^(∑ i ∈ Icc (blockNo C (p k)) (blockNo C b),
        blockWeight N C W i) :=
      (hα k h).trans (mul_le_mul_of_nonneg_left
        (pow_le_pow_right₀ (by norm_num) (blockWeight_interval C W hb)) (by positivity))
    exact (abs_le.mp (earlier_shift hn hℓ hij hα' (hv k h))).1

/-- Combining the blocks, Section 5.6. For a local row with margin one,
reinserting all earlier pivot and gap terms preserves strict positivity.
The same shift function is used for every row and both families. -/
theorem shifted_row
    (hn : 0 < n) (hℓ : n ≤ 2^ℓ) (hb : b < N)
    (hcount : Fintype.card P + Fintype.card G < n^50)
    (p : P → ℕ) (s : G → ℕ) (α : P → ℝ) (c : G → ℤ) (v : P → ℝ) (D : G → ℝ)
    (hp : ∀ k, α k ≠ 0 → p k ≤ b)
    (hα : ∀ k, α k ≠ 0 → |α k| ≤ 2^(∑ i ∈ Icc (p k) b, W i))
    (hc : Forest.mass c ≤ n^4)
    (hs : ∀ k, c k ≠ 0 → s k ≤ b)
    (hv : ∀ k, α k ≠ 0 → |v k| ≤ 2^(r (blockNo C (p k))))
    (hD : ∀ k, c k ≠ 0 → |D k| ≤ 2^(r (blockNo C (s k))))
    (hlocal : 1 ≤ blockForm C b p s α c v D) :
    let f := binShift ℓ N C r W
    0 < (∑ k, α k * (2^(f (p k)) * v k)) + ∑ k, (c k : ℝ) * (2^(f (s k)) * D k) := by
  intro f
  have ha : ∀ k, α k ≠ 0 → |α k| ≤ (n:ℝ)^4 * 2^(∑ i ∈ Icc (p k) b, W i) := by
    intro k hk
    have hpw : (1:ℝ) ≤ (n:ℝ)^4 := by exact_mod_cast Nat.one_le_pow 4 n hn
    exact (hα k hk).trans (le_mul_of_one_le_left (by positivity) hpw)
  have hg : ∀ k, (c k : ℝ) ≠ 0 → |(c k : ℝ)| ≤ (n:ℝ)^4 * 2^(∑ i ∈ Icc (s k) b, W i) := by
    intro k _
    have hm : (c k).natAbs ≤ n^4 :=
      (single_le_sum (f := fun i => (c i).natAbs) (fun _ _ => Nat.zero_le _) (mem_univ k)).trans hc
    rw [← Int.cast_abs,← Int.natCast_natAbs,Int.cast_natCast]
    exact le_trans (by exact_mod_cast hm : ((c k).natAbs:ℝ) ≤ (n:ℝ)^4)
      (le_mul_of_one_le_right (by positivity) (one_le_pow₀ (by norm_num)))
  have A := shift_family hn hℓ hb p α v hp ha hv
  have B := shift_family (C := C) (r := r) hn hℓ hb s (fun k => c k) D
    (fun k h => hs k (by exact_mod_cast h)) hg (fun k h => hD k (by exact_mod_cast h))
  have small : ((Fintype.card P:ℝ) + Fintype.card G) * (2^(f b) / (n:ℝ)^50) < 2^(f b) := by
    have hnr : (Fintype.card P:ℝ) + Fintype.card G < (n:ℝ)^50 := by exact_mod_cast hcount
    exact (mul_lt_mul_of_pos_right hnr (by positivity : 0 < (2:ℝ)^(f b) / (n:ℝ)^50)).trans_eq
      (mul_div_cancel₀ _ (by positivity))
  unfold blockForm at hlocal
  have large := mul_le_mul_of_nonneg_left hlocal (by positivity : 0 ≤ (2:ℝ)^(f b))
  dsimp only [f] at small large ⊢
  linarith only [A,B,small,large]

end XYSort.Blocks
end

-- Solutions.Restore
section
namespace XYSort.Blocks
open Finset
variable {n M H k a q : ℕ} {G : Type} [Fintype G] {A : Plan M G}
    {good : Finset (Fin M)} {time : G → Fin M} {g : Fin M → Fin q → ℤ} {c : Fin M → G → ℤ}
def bitBudget {ι : Type} [Fintype ι] (b : ι → ℕ) (v : ι → ℤ) (j : ℕ) :=
  (univ.filter (fun i => b i = j)).sup (fun i => Nat.clog 2 (v i).natAbs)

theorem enough_bits {ι : Type} [Fintype ι] (b : ι → ℕ) (v : ι → ℤ) (i : ι) :
    |(v i : ℝ)| ≤ 2 ^ bitBudget b v (b i) := by
  have h : Nat.clog 2 (v i).natAbs ≤ bitBudget b v (b i) :=
    le_sup (f := fun j => Nat.clog 2 (v j).natAbs) (mem_filter.mpr ⟨mem_univ _,rfl⟩)
  have t := (Nat.le_pow_clog (by decide : 1 < 2) (v i).natAbs).trans
    (Nat.pow_le_pow_right (by decide) h)
  rw [← Int.cast_abs,← Int.natCast_natAbs,Int.cast_natCast]
  exact_mod_cast t

/-- Recover one integer assignment for all locally satisfied rows, using
the same powers of two for all rows and one shared positive denominator. -/
theorem Valid.restore (h : Valid A n H k a good time g c)
    (hn : 0 < n) (hcount : q + Fintype.card G < n^50)
    (hc : ∀ t ∈ good, Forest.mass (c t) ≤ n^4)
    (hs : ∀ t ∈ good, ∀ i, c t i ≠ 0 → time i ≤ t)
    (v : A.P → ℤ) (z : ∀ i, ℕ → Fin (A.m i) → ℤ) :
    ∃ (u : Fin q → ℤ) (d : G → ℤ), ∀ t ∈ good,
      1 ≤ A.form H a c t (fun j => (v j : ℝ)) (fun i r j => (z i r j : ℝ)) →
      0 < Forest.eval (fun i => (u i : ℝ)) (g t) + Forest.eval (fun j => (d j : ℝ)) (c t) := by
  let D := fun j : Listed A.m => ∑ r ∈ range a, z j.1 r (A.rep j.1 r j.2)
  let p := fun j : A.P => A.bin j
  let b := blockNo (A.cuts H)
  let r := fun j => max (bitBudget (b ∘ p) v j) (bitBudget (b ∘ gapBin) D j)
  let f := binShift (ell n) A.N (A.cuts H) r A.W
  let V := fun j => (2:ℤ)^(f (p j)) * v j
  let d' := fun i => (2:ℤ)^(f (gapBin i)) * D i
  obtain ⟨s,u,spos,hu⟩ := lift_integer h.basis V
  let d := fun i : G => s * d' (A.e.symm i)
  refine ⟨u,d,?_⟩
  intro t ht margin
  have size : Fintype.card A.P + Fintype.card (Listed A.m) < n^50 := by
    rw [Fintype.card_coe,Fintype.card_congr A.e]
    exact (Nat.add_le_add_right h.basis.size _).trans_lt hcount
  have caus (j : A.P) (ne : (A.α t j : ℝ) ≠ 0) : j.val ≤ t := by
    by_contra! hj
    exact ne (by rw [h.basis.causal t j (Or.inr hj),Rat.cast_zero])
  have vold (j : A.P) : |(v j : ℝ)| ≤ 2^(r (b (p j))) :=
    (enough_bits (b ∘ p) v j).trans (pow_le_pow_right₀ (by norm_num) (le_max_left _ _))
  have dold (i : Listed A.m) : |(D i : ℝ)| ≤ 2^(r (b (gapBin i))) :=
    (enough_bits (b ∘ gapBin) D i).trans (pow_le_pow_right₀ (by norm_num) (le_max_right _ _))
  have heq : (fun i => (D i : ℝ)) =
      represented A.rep a (fun i r j => (z i r j : ℝ)) := by
    funext j
    simp [D,represented]
  have he : n ≤ 2^ell n := (show n ≤ 2*n by omega).trans (Nat.le_pow_clog (by decide) _)
  have sh := shifted_row (C := A.cuts H) (W := A.W) (r := r) hn he (h.rowBin t ht) size
    p gapBin (fun j => (A.α t j : ℝ)) (c t ∘ A.e) (fun j => (v j : ℝ)) (fun i => (D i : ℝ))
    (fun j hj => h.mono (caus j hj))
    (fun j hj => h.coeff t ht j (mem_filter.mpr ⟨j.property,caus j hj⟩))
    ((mass_reindex A.e (c t)).le.trans (hc t ht))
    (fun i hi => (h.gapBin_eq i).le.trans (h.mono (hs t ht (A.e i) hi)))
    (fun j _ => vold j) (fun i _ => dold i) (by rw [heq]; exact margin)
  have hD : Forest.eval (fun j => (d j : ℝ)) (c t) =
      (s:ℝ) * ∑ i, (c t (A.e i):ℝ) * (d' i : ℝ) := by
    rw [← eval_reindex A.e,Forest.eval,mul_sum]
    apply sum_congr rfl
    intro i _
    simp only [Function.comp_apply,d,Equiv.symm_apply_apply,Int.cast_mul,mul_left_comm]
  rw [hu t ht,hD,← mul_add]
  apply mul_pos (Int.cast_pos.mpr spos)
  simpa only [V,d',Int.cast_mul,Int.cast_pow,Int.cast_ofNat,Function.comp_apply,f] using sh

end XYSort.Blocks
end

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

theorem pivot_mem {t : Fin M} (ht : blockNo (A.cuts H) (A.bin t) = b)
    (j : A.P) (hj : j ∈ A.pivotTerms H t) : Sum.inl j ∈ A.cols H a b := by
  have local' := (mem_filter.mp hj).2
  refine mem_union_left _ (mem_image_of_mem _ (mem_filter.mpr ⟨mem_univ _,?_⟩))
  exact ((blockNo_eq local'.1).mpr local').trans ht

theorem gap_mem {t : Fin M} (ht : blockNo (A.cuts H) (A.bin t) = b)
    (i : Listed A.m) (hi : i ∈ A.gapTerms H t) (r : ℕ) (hr : r ∈ range a) :
    A.chosen i r ∈ A.cols H a b := by
  have local' := (mem_filter.mp hi).2
  refine mem_union_right _ (mem_biUnion.mpr ⟨i.1,mem_filter.mpr ⟨mem_univ _,?_⟩,
    mem_biUnion.mpr ⟨r,hr,?_⟩⟩)
  · exact ((blockNo_eq local'.1).mpr local').trans ht
  · exact mem_image_of_mem _ (mem_image_of_mem _ (mem_univ i.2))

theorem coeff_sum (c : Fin M → G → ℤ) {t : Fin M}
    (ht : blockNo (A.cuts H) (A.bin t) = b) (f : A.Coord → ℝ) :
    ∑ x ∈ A.cols H a b, (A.coeff H a c t x : ℝ) * f x =
      A.form H a c t (fun j => f (.inl j)) (fun i r j => f (A.repCol i r j)) := by
  simp only [coeff,Rat.cast_add,Rat.cast_sum,apply_ite Rat.cast,Rat.cast_zero,Rat.cast_intCast,
    add_mul,sum_add_distrib,sum_mul,ite_mul,zero_mul]
  unfold form blockForm
  congr 1
  · rw [sum_comm]
    refine sum_congr rfl ?_
    intro j hj
    rw [sum_ite_eq,if_pos (A.pivot_mem ht j hj)]
  · rw [sum_comm]
    refine sum_congr rfl ?_
    intro i hi
    rw [sum_comm,represented,mul_sum]
    refine sum_congr rfl ?_
    intro r hr
    rw [sum_ite_eq,if_pos (A.gap_mem ht i hi r hr)]
    rfl

theorem eval_of_coord (c : Fin M → G → ℤ) {t : Fin M}
    (ht : blockNo (A.cuts H) (A.bin t) = b)
    (x : Fin (A.cols H a b).card → ℝ) (f : A.Coord → ℝ)
    (hf : ∀ j : A.cols H a b, f j = x (A.index H a b j)) :
    ∑ j, (A.matrix H a b c t j : ℝ) * x j =
      A.form H a c t (fun j => f (.inl j)) (fun i r j => f (A.repCol i r j)) := by
  rw [← A.coeff_sum c ht,← sum_coe_sort (A.cols H a b),← (A.index H a b).sum_comp]
  apply sum_congr rfl
  intro j _
  rw [matrix,Equiv.symm_apply_apply,hf]

/-- Embed a block vector by setting other coordinates to zero. -/
noncomputable def assign (H a b : ℕ) (x : Fin (A.cols H a b).card → ℝ)
    (j : A.Coord) : ℝ :=
  if hj : j ∈ A.cols H a b then x (A.index H a b ⟨j,hj⟩) else 0

/-- Combine independently chosen block vectors. -/
noncomputable def assignAll (H a : ℕ) (x : ∀ b, Fin (A.cols H a b).card → ℝ)
    (j : A.Coord) : ℝ :=
  A.assign H a (A.coordBlock H j) (x _) j

theorem eval_all (c : Fin M → G → ℤ) {t : Fin M}
    (ht : blockNo (A.cuts H) (A.bin t) = b) (x : ∀ b, Fin (A.cols H a b).card → ℝ) :
    ∑ j, (A.matrix H a b c t j : ℝ) * x b j =
      A.form H a c t (fun j => A.assignAll H a x (.inl j))
        (fun i r j => A.assignAll H a x (A.repCol i r j)) := by
  apply A.eval_of_coord c ht
  intro j
  unfold assignAll
  rw [A.coordBlock_eq j.property]
  exact dif_pos j.property

end Plan
namespace Valid
variable [Fintype G] {A : Plan M G} {good : Finset (Fin M)}
  {time : G → Fin M} {g : Fin M → Fin q → ℤ} {c : Fin M → G → ℤ}
/-- For each block there is one vector with margin one on all its retained
rows. Consequently the same vector works for every sample with repetitions. -/
theorem unit_margin (h : Valid A n H k a good time g c) (b : ℕ) :
    ∃ x : Fin (A.cols H a b).card → ℝ, ∀ t ∈ good, t ∉ A.lost n H good →
      blockNo (A.cuts H) (A.bin t) = b → 1 ≤ ∑ j, (A.matrix H a b c t j : ℝ) * x j := by
  obtain ⟨v,z,hpos⟩ := h.feasible
  let f : A.Coord → ℝ := Sum.elim v (fun j => z j.1 j.2.1 j.2.2)
  let x := fun j => f ((A.index H a b).symm j).val
  let score := fun t => A.form H a c t v z
  let S := good \ A.lost n H good
  have pos (t) (ht : t ∈ S) : 0 < score t :=
    hpos t (mem_sdiff.mp ht).1 (mem_sdiff.mp ht).2
  let scale := ∑ t ∈ S, 1 / score t
  refine ⟨fun j => x j * scale,?_⟩
  intro t ht hk hb
  have hmem : t ∈ S := mem_sdiff.mpr ⟨ht,hk⟩
  have hle : 1 / score t ≤ scale := single_le_sum
    (f := fun i => 1 / score i) (fun i hi => div_nonneg zero_le_one (pos i hi).le) hmem
  have heq : ∑ j, (A.matrix H a b c t j : ℝ) * x j = score t := by
    exact A.eval_of_coord c hb x f (by intro j; simp [x])
  simp only [← mul_assoc,← sum_mul,heq]
  exact (mul_div_cancel₀ 1 (pos _ hmem).ne').symm.le.trans
    (mul_le_mul_of_nonneg_left hle (pos _ hmem).le)

/-- A block carrying at least one remaining comparison has at least one variable. -/
theorem cols_pos (h : Valid A n H k a good time g c) {t : Fin M}
    (ht : t ∈ good) (hkeep : t ∉ A.lost n H good)
    (hb : blockNo (A.cuts H) (A.bin t) = b) : 1 ≤ (A.cols H a b).card := by
  obtain ⟨x,hx⟩ := h.unit_margin b
  have hy := hx _ ht hkeep hb
  by_contra! hz
  have he : (A.cols H a b).card = 0 := by omega
  have : IsEmpty (Fin (A.cols H a b).card) := by rw [he]; infer_instance
  simp at hy
  exact not_lt_of_ge hy zero_lt_one

end Valid
end XYSort.Blocks
namespace XYSort.Blocks.Plan
open Finset
variable {G : Type} {M H a : ℕ} (A : Plan M G)
  {r : ℕ → ℕ} {x : ∀ b, Fin (A.cols H a b).card → ℝ}
theorem assign_integer (hx : ∀ b j, ∃ z : ℤ, x b j = z) (i : A.Coord) :
    ∃ z : ℤ, A.assignAll H a x i = z := by
  unfold assignAll assign
  split
  · exact hx _ _
  · exact ⟨0,Int.cast_zero.symm⟩

end XYSort.Blocks.Plan
end

-- Solutions.ActiveBlocks
section
namespace XYSort.Blocks
open Finset
variable {M k : ℕ} {S : Finset (Fin M)} {b : Fin M → ℕ}
/-- Place each block's own vector at its original label, with zero vectors
at all other labels. The dimensions may vary between blocks. -/
theorem RowPartition.extend {d : ℕ → ℕ} (h : RowPartition S b k)
    (x : ∀ i, Fin (d (h.id i)) → ℤ) :
    ∃ z : ∀ t, Fin (d t) → ℤ, ∀ i, z (h.id i) = x i := by
  let y := fun i (j : ℕ) => if hj : j < d (h.id i) then x i ⟨j,hj⟩ else 0
  let z := Function.extend h.id y (fun _ _ => 0)
  refine ⟨fun t j => z t j.val,?_⟩
  intro i
  funext j
  change z (h.id i) j.val = x i j
  unfold z
  rw [h.inj.extend_apply]
  exact dif_pos j.isLt

end XYSort.Blocks
end

-- Solutions.RestoreMatrix
section
namespace XYSort.Blocks
open Finset
variable {M q H n k a l : ℕ} {G : Type} [Fintype G] {A : Plan M G}
    {good : Finset (Fin M)} {time : G → Fin M} {g : Fin M → Fin q → ℤ} {c : Fin M → G → ℤ}
theorem Valid.restore_matrix (h : Valid A n H k a good time g c)
    (hn : 0 < n) (hcount : q + Fintype.card G < n^50)
    (hc : ∀ t ∈ good, Forest.mass (c t) ≤ n^4)
    (hs : ∀ t ∈ good, ∀ i, c t i ≠ 0 → time i ≤ t)
    (R : RowPartition (A.kept n H good) (A.block H) l)
    (x : ∀ i, Fin (A.cols H a (R.id i)).card → ℤ) :
    ∃ (u : Fin q → ℤ) (d : G → ℤ), ∀ i j,
      1 ≤ ∑ r, (A.matrix H a (R.id i) c (R.row i j) r : ℝ) * (x i r : ℝ) →
      0 < Forest.eval (fun t => (u t : ℝ)) (g (R.row i j)) +
        Forest.eval (fun t => (d t : ℝ)) (c (R.row i j)) := by
  obtain ⟨y,hy⟩ := R.extend (d := fun b => (A.cols H a b).card) x
  let Y := fun b j => (y b j : ℝ)
  choose V hV using A.assign_integer (H := H) (a := a) (x := Y) (fun b j => ⟨y b j,rfl⟩)
  obtain ⟨u,d,ok⟩ := h.restore hn hcount hc hs
    (fun j => V (.inl j)) (fun i r j => V (A.repCol i r j))
  refine ⟨u,d,?_⟩
  intro i j margin
  apply ok _ (mem_sdiff.mp (R.mem i j)).1
  have eq := A.eval_all (H := H) (t := R.row i j) (b := R.id i) c (R.label i j) Y
  simp only [hV,Y,hy] at eq
  exact margin.trans_eq eq

end XYSort.Blocks
end

-- Solutions.RoundBudget
section
namespace XYSort
theorem clog_four (n : ℕ) : Nat.clog 2 (4*n) ≤ ell n + 1 := by
  apply Nat.clog_le_of_le_pow
  rw [pow_succ]
  have h : 2*n ≤ 2^ell n := Nat.le_pow_clog (by decide) _
  omega

end XYSort
end

-- Solutions.LightChoices
section
namespace XYSort
theorem lightDen_range {n H : ℕ} (hH : 0 < H) (h : H^4 ≤ n) :
    (lightDen n H)^2 * H^4 ≤ n ∧ n < 4 * (lightDen n H)^2 * H^4 := by
  have hp : 0 < H^4 := by positivity
  have hq : 0 < n / H^4 := Nat.div_pos h hp
  have eq : (lightDen n H)^2 = 4^Nat.log 4 (n / H^4) := by
    unfold lightDen
    rw [← pow_mul,mul_comm,pow_mul]
    rfl
  rw [eq]
  constructor
  · exact (Nat.le_div_iff_mul_le hp).mp (Nat.pow_log_le_self 4 hq.ne')
  · have hlt := Nat.lt_pow_succ_log_self (by decide : 1 < 4) (n / H^4)
    rw [pow_succ 4, mul_comm _ 4] at hlt
    exact lt_of_not_ge (fun he => hlt.not_ge ((Nat.le_div_iff_mul_le hp).mpr he))

end XYSort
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

-- Solutions.Claim32
section
namespace XYSort
open Finset Filter
theorem parameter_bounds {n : ℕ} (hn : 2 ≤ n) :
    2 ≤ ell n ∧ 2 ≤ sampleDenom n ∧ scales n ≤ 2*ell n ∧ Real.log n ≤ (ell n:ℝ) := by
  have he : 2 ≤ ell n := by
    change 1 < Nat.clog 2 (2*n)
    rw [Nat.lt_clog_iff_pow_lt (by decide)]
    omega
  have hd : 2 ≤ sampleDenom n := by
    have hl := Nat.pow_le_pow_left he 2
    exact le_trans (by decide : 2 ≤ ((2:ℕ)^2)^4) (Nat.pow_le_pow_left hl 4)
  have ht : 2*n ≤ 2^ell n := Nat.le_pow_clog (by decide) _
  refine ⟨he,hd,?_,?_⟩
  · apply Nat.clog_le_of_le_pow
    rw [mul_comm 2, pow_mul]
    have hl : sampleLength n ≤ n^2+1 := Nat.div_le_self _ _
    exact hl.trans ((show n^2+1 ≤ (2*n)^2 by nlinarith).trans (Nat.pow_le_pow_left ht _))
  · have h : (n:ℝ) ≤ (2:ℝ)^ell n := by exact_mod_cast (show n ≤ 2^ell n by omega)
    have hp : 0 < n := by omega
    apply (Real.log_le_log (by positivity) h).trans
    rw [Real.log_pow]
    have h2 : Real.log 2 ≤ 1 := by linarith [Real.log_le_sub_one_of_pos (show (0:ℝ)<2 by norm_num)]
    exact mul_le_of_le_one_right (by positivity) h2

end XYSort
end

-- Solutions.ColoredStage
section
namespace XYSort
open Finset Filter
variable {n s b q : ℕ}
theorem sampleLength_le (hn : 2 ≤ n) : sampleLength n ≤ n^2 := by
  have hd := (parameter_bounds hn).2.1
  apply Nat.le_of_lt_succ
  apply (Nat.div_lt_iff_lt_mul (by omega : 0 < sampleDenom n)).mpr
  exact lt_mul_of_one_lt_right (by positivity) hd

end XYSort
end

-- Solutions.ModelLists
section
namespace XYSort.Signed
open Finset
variable {n M : ℕ}
/-- The offset works also for an empty list. -/
def offset (A : Fin n → ℤ) : ℤ := ↑(univ.sup fun j => (A j).natAbs)

theorem translated (A : Fin n → ℤ) (j : Fin n) : 0 ≤ A j + offset A := by
  have h := le_sup (f := fun k => (A k).natAbs) (mem_univ j)
  unfold offset
  omega

/-- The paper uses indices starting from one, so the combined perturbation
ranges from 1 through n². -/
def lexCode (p : Cell n) : ℕ := p.1.val * n + p.2.val + 1

theorem lexCode_bound (p : Cell n) : lexCode p ≤ n^2 := by
  have h := Nat.mul_le_mul_right n (show p.1.val+1 ≤ n from p.1.isLt)
  rw [Nat.succ_mul] at h
  rw [pow_two]
  unfold lexCode
  omega

theorem lexCode_lt (p q : Cell n) (h : p.1 < q.1 ∨ p.1 = q.1 ∧ p.2 < q.2) :
    lexCode p < lexCode q := by
  unfold lexCode
  rcases h with ht | ⟨he,ht⟩
  · have hh := Nat.mul_le_mul_right n (show p.1.val + 1 ≤ q.1.val from ht)
    rw [Nat.succ_mul] at hh
    omega
  · rw [he]; omega

def modelA (A : Fin n → ℤ) (j : Fin n) : ℤ :=
  (A j + offset A) * ((n:ℤ)^2+1) + (j.val:ℤ)*n

def modelB (B : Fin n → ℤ) (j : Fin n) : ℤ :=
  (B j + offset B) * ((n:ℤ)^2+1) + j.val + 1

theorem model_val (A B : Fin n → ℤ) (p : Cell n) :
    val (modelA A) (modelB B) p =
      (val A B p + offset A + offset B) * ((n:ℤ)^2+1) + (lexCode p:ℤ) := by
  simp [val,modelA,modelB,lexCode]
  ring

theorem model_nonneg (A B : Fin n → ℤ) (j : Fin n) :
    0 ≤ modelA A j ∧ 0 ≤ modelB B j := by
  have ha := translated A j
  have hb := translated B j
  unfold modelA modelB
  constructor <;> positivity

/-- The new sums have exactly the old lexicographically tie-broken order. -/
theorem model_strict (A B : Fin n → ℤ) (p q : Cell n)
    (h : sumRank A B p < sumRank A B q) :
    val (modelA A) (modelB B) p < val (modelA A) (modelB B) q := by
  rw [model_val,model_val]
  rcases (sumRank_lt_iff A B p q).mp h with h | ⟨he,ht⟩
  · have scaled := mul_le_mul_of_nonneg_right (show val A B p + 1 ≤ val A B q by omega)
      (show (0:ℤ) ≤ (n:ℤ)^2+1 by positivity)
    have cap : (lexCode p:ℤ) ≤ (n:ℤ)^2 := by exact_mod_cast lexCode_bound p
    linarith only [scaled,cap,Int.natCast_nonneg (lexCode q)]
  · rw [he]
    exact add_lt_add_right (Int.ofNat_lt.mpr (lexCode_lt p q ht)) _

theorem model_injective (A B : Fin n → ℤ) : Function.Injective (val (modelA A) (modelB B)) := by
  intro p q he
  rcases lt_trichotomy (sumRank A B p) (sumRank A B q) with h|h|h
  · exact ((model_strict A B p q h).ne he).elim
  · exact (mem_allRanks.mp (sumRank_mem A B)).1 h
  · exact ((model_strict A B q p h).ne he.symm).elim

end XYSort.Signed
end

-- Solutions.BlockReduction
section
namespace XYSort
open Finset Filter Signed Blocks
namespace Family
variable {M n : ℕ} (D : Family M)
end Family
variable {n M : ℕ} {P Q : Fin M → IndexPair n} {good : Finset (Fin M)}
  {U : Finset (Input n)} {G : Finset (Fin M)} {Φ : Input n → Coord n M → ℤ}
theorem cover_loss (S E L : Finset (Fin M)) (h : S ⊆ (univ \ good) ∪ L ∪ E) :
    S.card ≤ (M - good.card) + L.card + E.card := by
  have h1 := (card_le_card h).trans (card_union_le _ _)
  apply (h1.trans (Nat.add_le_add_right (card_union_le _ _) _)).trans
  simp only [card_sdiff_of_subset (subset_univ _),card_univ,Fintype.card_fin,le_refl]

end XYSort
end

-- Solutions.TapePrefix
section
namespace XYSort
open Finset
/-- Each accepted prefix can be followed by any suffix. -/
theorem tapePrefix_card {B m k : ℕ} (h : m ≤ m+k) (A : Finset (Fin m → Fin B)) :
    (univ.filter fun w => tapePrefix (B := B) h w ∈ A).card =
      A.card * Fintype.card (Fin k → Fin B) := by
  rw [← card_univ,← card_product]
  apply card_equiv (Fin.appendEquiv m k).symm
  intro w
  simp only [mem_filter,mem_univ,true_and,mem_product,and_true]
  rfl

/-- A uniform random tape of length t restricts to a uniform tape of
every smaller length. The event need only depend on the prefix. -/
theorem prefix_fraction {B m t : ℕ} (hb : 0 < B) (h : m ≤ t)
    (A : Finset (Fin m → Fin B)) :
    ((univ.filter fun w => tapePrefix (B := B) h w ∈ A).card : ℝ) /
      Fintype.card (Fin t → Fin B) = (A.card : ℝ) / Fintype.card (Fin m → Fin B) := by
  obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le h
  have : Nonempty (Fin k → Fin B) := ⟨fun _ => ⟨0,hb⟩⟩
  have pos : 0 < (Fintype.card (Fin k → Fin B) : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
  rw [tapePrefix_card h A, Fintype.card_congr (Fin.appendEquiv (α := Fin B) m k).symm,
    Fintype.card_prod, Nat.cast_mul, Nat.cast_mul, mul_div_mul_right _ _ pos.ne']

/-- Reading any distinct slots of a uniform tape gives the same distribution
as a fresh tape of the corresponding length, even for nonconsecutive slots. -/
theorem slots_fraction {B m t : ℕ} (hb : 0 < B) (slots : Fin m → Fin t)
    (hi : Function.Injective slots) (A : Finset (Fin m → Fin B)) :
    ((univ.filter fun w : Fin t → Fin B => (w ∘ slots) ∈ A).card : ℝ) /
      Fintype.card (Fin t → Fin B) = (A.card : ℝ) / Fintype.card (Fin m → Fin B) := by
  have h : m ≤ t := by simpa using Fintype.card_le_of_injective slots hi
  obtain ⟨σ,hσ⟩ := Equiv.Perm.exists_extending_pair (Fin.castLE h) slots
    (Fin.castLEEmb h).injective hi
  have same : (univ.filter fun w : Fin t → Fin B => (w ∘ slots) ∈ A).card =
      (univ.filter fun w => tapePrefix (B := B) h w ∈ A).card := by
    let e : Equiv.Perm (Fin t → Fin B) := Equiv.arrowCongr σ.symm (Equiv.refl _)
    apply card_equiv e
    intro w
    have spec : tapePrefix h (e w) = w ∘ slots := by
      funext i
      change w (σ (Fin.castLE h i)) = w (slots i)
      rw [hσ]
    simp only [mem_filter,mem_univ,spec]
  rw [same]
  exact prefix_fraction hb h A

end XYSort
end

-- Solutions.JointSlots
section
namespace XYSort
open Finset
variable {I J : Type*} [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J]
    {B t s : ℕ}
/-- The index set of the requested slots need not itself be an interval. -/
theorem indexed_slots (hb : 0 < B) (f : I → Fin t) (hf : Function.Injective f)
    (A : Finset (I → Fin B)) :
    ((univ.filter fun w : Fin t → Fin B => w ∘ f ∈ A).card : ℝ) /
      Fintype.card (Fin t → Fin B) = (A.card : ℝ) / Fintype.card (I → Fin B) := by
  let e := Fintype.equivFin I
  let move := e.arrowCongr (Equiv.refl (Fin B))
  have h := slots_fraction hb (f ∘ e.symm) (hf.comp e.symm.injective) (A.map move.toEmbedding)
  have back (w : Fin t → Fin B) : move.symm (w ∘ (f ∘ e.symm)) = w ∘ f := by
    funext i
    change w (f (e.symm (e i))) = _
    rw [e.symm_apply_apply]
    rfl
  simp only [mem_map_equiv,back,card_map,← Fintype.card_congr move] at h
  exact h

end XYSort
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
theorem off_zero (n : ℕ) (F : Family M) : off n F 0=0 := by simp [off]

theorem off_end (n : ℕ) (F : Family M) : off n F F.ℓ=∑ i, count n F i := by simp [off]

theorem off_next (n : ℕ) (F : Family M) (i : Fin F.ℓ) :
    off n F (i.val+1)=off n F i.val+count n F i := by
  have eq : (univ.filter fun j : Fin F.ℓ => j.val < i.val+1) =
      insert i (univ.filter fun j : Fin F.ℓ => j.val < i.val) := by
    ext j; simp only [mem_insert,mem_filter,mem_univ,true_and,Fin.ext_iff];omega
  unfold off; rw [eq,sum_insert (by simp),add_comm]

theorem off_mono (n : ℕ) (F : Family M) : Monotone (off n F) := by
  intro i j h
  apply sum_le_sum_of_subset
  intro x hx; exact mem_filter.mpr ⟨mem_univ _,((mem_filter.mp hx).2).trans_le h⟩

theorem off_le (n : ℕ) (F : Family M) (i : ℕ) : off n F i ≤ ∑ j, count n F j :=
  sum_le_sum_of_subset (filter_subset _ _)

theorem cap_bound (n : ℕ) : cut n + capacity n = n^2 := by unfold cut capacity cut; omega

theorem Bounds.endpos (b : Bounds n F) (i : Fin F.ℓ) :
    off n F i.val + count n F i ≤ capacity n := by
  rw [← off_next]; exact (off_le _ _ _).trans b.fits

abbrev Slot (n : ℕ) (F : Family M) := Σ i, Fin (count n F i)

def slot (b : Bounds n F) (s : Slot n F) : Fin (capacity n) :=
  ⟨off n F s.1.val+s.2.val,(Nat.add_lt_add_left s.2.isLt _).trans_le (b.endpos s.1)⟩

theorem slot_inj (b : Bounds n F) : Function.Injective (slot b) := by
  rintro ⟨i,u⟩ ⟨j,v⟩ h
  have eq : off n F i.val+u.val=off n F j.val+v.val := congrArg Fin.val h
  rcases lt_trichotomy i j with d|d|d
  · have le := off_mono n F (show i.val+1 ≤ j.val from d)
    rw [off_next] at le; omega
  · subst j; rw [show u=v from Fin.ext (by omega)]
  · have le := off_mono n F (show j.val+1 ≤ i.val from d)
    rw [off_next] at le; omega

def tapeEquiv (n : ℕ) (F : Family M) :
    (∀ s : Slot n F, Fin (F.m s.1)) ≃ F.Tape n where
  toFun f i j := f ⟨i,j⟩
  invFun y s := y s.1 s.2
  left_inv _ := rfl
  right_inv _ := rfl

def draw (U : Program) (b : Bounds n F) (w : Coins U n) : F.Tape n :=
  fun i j => ⟨(w (slot b ⟨i,j⟩)).val % F.m i, Nat.mod_lt _ (b.pos i)⟩

theorem probability (U : Program) (b : Bounds n F) (hf : 70 ≤ U.factor) (hn : 2 ≤ n)
    (B : Finset (F.Tape n)) :
    ∃ bad : Finset (Coins U n),
      (bad.card:ℝ)/Fintype.card (Coins U n) ≤ (B.card:ℝ)/Fintype.card (F.Tape n) + 1/(n:ℝ)^8 ∧
      ∀ w ∉ bad, draw U b w ∉ B := by
  classical
  let k : Slot n F → ℕ := fun s => F.m s.1
  have p (s) : 0 < k s := b.pos s.1
  let E := B.map (tapeEquiv n F).symm.toEmbedding
  let A := WordDraw.failures (radix U n) k p E
  refine ⟨univ.filter (fun w : Coins U n => w ∘ slot b ∈ A),?_,?_⟩
  · rw [indexed_slots (radix_pos U n) _ (slot_inj b)]
    apply (WordDraw.probability _ k p (radix_pos U n) E).trans
    unfold E
    rw [card_map,Fintype.card_congr (tapeEquiv n F)]
    apply add_le_add le_rfl
    have card : Fintype.card (Slot n F) ≤ n^2 :=
      (Fintype.card_le_of_injective _ (slot_inj b)).trans
        ((Fintype.card_fin _).le.trans (Nat.sub_le _ _))
    have bound : ∑ i, k i ≤ n^4 := by
      apply (sum_le_sum (s:=univ) (fun i _ => b.rows (i : Slot n F).1)).trans
      rw [sum_const,smul_eq_mul,card_univ]
      apply (Nat.mul_le_mul_right (n^2) card).trans
      exact le_of_eq (by ring)
    rw [←sum_div,←Nat.cast_sum]
    have rad : n^12 < radix U n := radix_power_lt U n (by omega)
    have pos := radix_pos U n
    have np : 0 < n := by omega
    rw [div_le_div_iff₀ (by positivity) (by positivity),one_mul]
    exact_mod_cast (Nat.mul_le_mul_right (n^8) bound).trans
      ((show n^4*n^8=n^12 by ring).le.trans rad.le)
  · intro w hw fail
    apply hw
    exact mem_filter.mpr ⟨mem_univ _,mem_filter.mpr
      ⟨mem_univ _,Or.inr (mem_map_equiv.mpr fail)⟩⟩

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

/-- Integer evaluation of each expression on the two sets of retained coordinates. -/
noncomputable def raw (Φ : Input n → MixedCoord n M K → ℤ)
    (U : Finset (Source n K)) (G : Finset (Fin M)) (u : Fin U.card → ℤ) (d : G → ℤ)
    (p : Input n) : ℤ :=
  (∑ j, Φ p (.inl (coordOf U j)) * u j) + ∑ j : G, Φ p (.inr j.val) * d j

theorem raw_difference (P Q : Fin M → IndexPair n) (Φ : Input n → MixedCoord n M K → ℤ)
    (U : Finset (Source n K)) (G : Finset (Fin M)) (u : Fin U.card → ℤ) (d : G → ℤ)
    (i : Fin M) :
    let x := fun j => raw Φ U G u d (false,j)
    let y := fun j => raw Φ U G u d (true,j)
    Forest.eval (fun j => (u j:ℝ)) (compactInputs P Q Φ U i) +
      Forest.eval (fun j => (d j:ℝ)) (compactGaps P Q Φ G i) =
      (val x y (P i) : ℝ) - (val x y (Q i) : ℝ) := by
  simp only [Forest.eval,compactInputs,compactGaps,row,Pi.add_apply,Pi.sub_apply,
    val,raw,Int.cast_sub,Int.cast_add,Int.cast_sum,Int.cast_mul,
    sub_mul,add_mul,sum_sub_distrib,sum_add_distrib]
  ring

theorem model_lists (P Q : Fin M → IndexPair n) (Φ : Input n → MixedCoord n M K → ℤ)
    (U : Finset (Source n K)) (G : Finset (Fin M)) (u : Fin U.card → ℤ) (d : G → ℤ) :
    ∃ A B : Fin n → ℤ, (∀ j, 0 ≤ A j ∧ 0 ≤ B j) ∧ Function.Injective (val A B) ∧
      ∀ i, 0 < Forest.eval (fun j => (u j:ℝ)) (compactInputs P Q Φ U i) +
        Forest.eval (fun j => (d j:ℝ)) (compactGaps P Q Φ G i) →
        sumRank A B (Q i) < sumRank A B (P i) := by
  let x := fun j => raw Φ U G u d (false,j)
  let y := fun j => raw Φ U G u d (true,j)
  refine ⟨modelA x,modelB y,model_nonneg x y,model_injective x y,?_⟩
  intro i hi
  rw [raw_difference,sub_pos] at hi
  apply (sumRank_lt_iff _ _ _ _).mpr
  left
  apply model_strict
  apply (sumRank_lt_iff _ _ _ _).mpr
  exact .inl (Int.cast_lt.mp hi)

end XYSort.Cross
end

-- Solutions.FamilyMinors
section
namespace XYSort.Family
open Finset Blocks NormalSolve
variable {M q n H k a b w : ℕ} {G : Type} [Fintype G] {A : Plan M G}
    {good : Finset (Fin M)} {time : G → Fin M} {g : Fin M → Fin q → ℤ}
    {c : Fin M → G → ℤ} {D : Family M}
theorem OfPlan.count (plan : D.OfPlan A n H a good c) :
    (∑ i, D.q i) ≤ A.P.card + a * Fintype.card G := by
  obtain ⟨l,R,rfl⟩ := plan
  exact A.total_cols H a R.id R.inj

end XYSort.Family
end

-- Solutions.LightLaw
section
namespace XYSort.RAM.Request
open Finset
open scoped Classical
variable {n M : ℕ} {U : Program}
theorem den_le (hn : 16 ≤ n) : den n ≤ n := by
  obtain ⟨hp,_,_,h4⟩ := rootCeil_bounds (p:=1000) hn (by decide)
  have hs := (lightDen_range hp h4).1
  have pos := den_pos n
  exact (Nat.le_mul_of_pos_right _ pos).trans
    ((show den n * den n ≤ (den n)^2 * (rootCeil n 1000)^4 by
      rw [← sq]; exact Nat.le_mul_of_pos_right _ (by positivity)).trans hs)

end XYSort.RAM.Request
end

-- Solutions.LightSweep
section
namespace XYSort.RAM.Request
open MS
variable {n M : ℕ} {U : Program} {s z : Data} {tag : Fin M → Fin (matchingCount n)}
    {P Q : Fin M → IndexPair n}
def Kept (s z : Data) := ∀ j, j<2 ∨ j=9 ∨ 25≤j → z.reg j=s.reg j

theorem Kept.trans {a : Data} (h : Kept s a) (g : Kept a z) : Kept s z :=
  fun j hj => (g j hj).trans (h j hj)

theorem Kept.base (h : Kept s z) (b : Base n s) : Base n z :=
  ⟨(h _ (by decide)).trans b.1,(h _ (by decide)).trans b.2.1,(h _ (by decide)).trans b.2.2⟩

end XYSort.RAM.Request
end

-- Solutions.LightRootRAM
section
namespace XYSort.RAM.Request
open MS
set_option exponentiation.threshold 1100
variable {n : ℕ} {U : Program} {s z : Data}
theorem hpar_le (hn : 32≤n) : Hpar n ≤ n := by
  obtain ⟨p,_,_,h⟩ := rootCeil_bounds (p:=1000) (n:=n) (by omega) (by decide)
  exact (show rootCeil n 1000 ≤ _ by simpa using Nat.pow_le_pow_right p (by decide : 1≤4)).trans h

theorem hpar_fits (sp : Space U n) (hn : 2^1000≤n) : (Hpar n)^1000 < radix U n := by
  have p := sp.hn
  obtain ⟨pos,_,low,_⟩ := rootCeil_bounds (p:=1000) (n:=n) (by omega) (by decide)
  change (Hpar n-1)^1000<n at low
  have two : 2 ≤ Hpar n := by
    by_contra! h
    have large := (rootCeil_bounds (p:=1000) (n:=n) (by omega) (by decide)).2.1
    change n ≤ (Hpar n)^1000 at large
    have a := large.trans (Nat.pow_le_pow_left (show Hpar n≤1 by omega) 1000)
    rw [one_pow] at a
    omega
  have rad := sp.rad
  calc
    _ ≤ (2*(Hpar n-1))^1000 := Nat.pow_le_pow_left (by omega) _
    _ = 2^1000*(Hpar n-1)^1000 := mul_pow _ _ _
    _ ≤ n*n := Nat.mul_le_mul hn low.le
    _ < radix U n := by rw [←sq];omega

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

def rootTime (n : ℕ) := 4+((1+4005+1)*Hpar n+2)

private theorem pow_run (i : ℕ) (r6 : s.reg 6=i) (r11 : s.reg 11=1000) (one : s.reg 1=1)
    (fit : (i+1)^1000 < radix U n) (room : 1001 < radix U n) :
    ∃ z, Exec U X Y tape power s 4005 z ∧ Kept s z ∧ z.mem=s.mem ∧
      z.reg 6=i+1 ∧ z.reg 7=(i+1)^1000 ∧ z.reg 8=s.reg 8 ∧ z.reg 11=1000 := by
  have ir : i+1 < radix U n :=
    lt_of_le_of_lt (by simpa using Nat.pow_le_pow_right (Nat.succ_pos i) (by decide : 1≤1000)) fit
  let a := calculate U X Y tape s powStart
  have ar (j : ℕ) (hj : j≠6 ∧ j≠7 ∧ j≠10) : a.reg j=s.reg j := by
    simp only [a,powStart,calculate,Prim.eval,Data.write,hj.1,hj.2.1,hj.2.2,if_false]
  have a6 : a.reg 6=i+1 := by
    simp [a,powStart,calculate,Prim.eval,Data.write,Op.eval,one,r6,Nat.mod_eq_of_lt ir]
  let I (k : ℕ) (b : Data) := Kept s b ∧ b.mem=s.mem ∧ b.reg 6=i+1 ∧
    b.reg 7=(i+1)^k ∧ b.reg 8=s.reg 8
  have init : I 0 a := ⟨fun j hj => ar _ (by omega),rfl,a6,Nat.mod_eq_of_lt (by omega),ar _ (by decide)⟩
  obtain ⟨z,ez,_,l,_,k,m,x,y,h⟩ :=
    exec_range U X Y (dropTape tape 3) a (.bin 7 .mul 7 6) I 1 (cur:=10) (last:=11) (one:=1)
      (base:=1) (m:=1000) (by decide) (by decide) (by decide) room
      (Nat.mod_eq_of_lt (by omega)) ((ar _ (by decide)).trans r11) ((ar _ (by decide)).trans one)
      init (by
        intro j hj b t r10 last unit inv
        obtain ⟨keep,mem,b6,b7,b8⟩ := inv
        refine ⟨_,.prim _,r10,last,unit,?_,mem,b6,?_,b8⟩
        · intro r hr
          simp only [Prim.eval,Data.write,show r≠7 by omega,show r≠10 by omega,if_false]
          exact keep _ hr
        · change (b.reg 7*b.reg 6)%radix U n=(i+1)^(j+1)
          rw [b7,b6,←Nat.pow_succ,Nat.mod_eq_of_lt
            ((Nat.pow_le_pow_right (Nat.succ_pos i) (show j+1≤1000 from hj)).trans_lt fit)])
  exact ⟨z,.seq (straight_exec U X Y powStart tape s) ez,k,m,x,y,h,l⟩

set_option maxHeartbeats 800000 in
theorem root_run (sp : Space U n) (hn : 2^1000≤n) (base : Base n s) :
    ∃ z, Exec U X Y tape root s (rootTime n) z ∧ Kept s z ∧ z.mem=s.mem ∧ z.reg 6=Hpar n := by
  have hn' := sp.hn
  have rad := sp.rad
  have small := sp.small
  have huge := Nat.pow_le_pow_left hn' 2
  have room : 1001<radix U n := by omega
  have fit := hpar_fits sp hn
  obtain ⟨_,high,low,_⟩ := rootCeil_bounds (p:=1000) (n:=n) (by omega) (by decide)
  change n ≤ (Hpar n)^1000 at high
  change (Hpar n-1)^1000 < n at low
  let I (i : ℕ) (a : Data) := Kept s a ∧ a.mem=s.mem ∧ a.reg 6=i ∧
    a.reg 7=i^1000 ∧ a.reg 8=n-1 ∧ a.reg 11=1000
  let a := calculate U X Y tape s rootInit
  have sub : (n+radix U n-1)%radix U n=n-1 := by
    rw [show n+radix U n-1=n-1+radix U n by omega,Nat.add_mod_right,Nat.mod_eq_of_lt (by omega)]
  have init : I 0 a := by
    refine ⟨?_,rfl,?_,?_,?_,Nat.mod_eq_of_lt (by omega)⟩
    · intro j hj
      simp only [a,rootInit,calculate,Prim.eval,Data.write,show j≠6 by omega,show j≠7 by omega,
        show j≠8 by omega,show j≠11 by omega,if_false]
    all_goals simp [a,rootInit,calculate,Prim.eval,Data.write,Op.eval,base.1,base.2.1,sub]
  obtain ⟨z,ez,st,mem,hz,_⟩ :=
    iterate U X Y (dropTape tape 4) a 7 8 power 4005 (Hpar n) I init (by
      rintro d ⟨_,_,_,r7,r8,_⟩
      omega) (by
      rintro i hi d ⟨keep,mem,r6,r7,r8,r11⟩
      have lt := (Nat.pow_le_pow_left (show i≤Hpar n-1 by omega) 1000).trans_lt low
      refine ⟨by omega,?_⟩
      intro t
      obtain ⟨e,ee,ke,me,e6,e7,e8,e11⟩ :=
        pow_run U X Y t d i r6 r11 ((keep _ (by decide)).trans base.2.1)
          ((Nat.pow_le_pow_left (show i+1≤Hpar n from hi) 1000).trans_lt fit) room
      exact ⟨e,ee,keep.trans ke,me.trans mem,e6,e7,e8.trans r8,e11⟩)
  exact ⟨z,.seq (straight_exec U X Y rootInit tape s) ez,st,mem,hz⟩

end XYSort.RAM.Request
end

-- Solutions.LightScale
section
namespace XYSort.RAM.Request
open MS
variable {n : ℕ} {U : Program} {s z : Data}
def quotient (n : ℕ) := n/(Hpar n)^4

def level (n : ℕ) := Nat.log 4 (quotient n)

def denTime (n : ℕ) := 6+(4*level n+2)

def logTime (n : ℕ) := 4+(4*ell n+2)

theorem level_le (n : ℕ) : level n ≤ n :=
  (Nat.log_le_self _ _).trans (Nat.div_le_self _ _)

theorem four_clog (hn : 32≤n) : Nat.clog 2 (4*n) = ell n + 1 := by
  have p : 0<ell n := Nat.clog_pos (by decide) (by omega)
  have lt : 2^(ell n-1) < 2*n := Nat.pow_lt_of_lt_clog (show ell n-1<ell n by omega)
  have step : 2^ell n < 4*n := by
    rw [← show ell n-1+1=ell n from Nat.sub_add_cancel p, pow_succ]
    omega
  exact le_antisymm (clog_four _) ((Nat.lt_clog_iff_pow_lt (by decide : 1<2)).mpr step)

theorem ell_space (hn : 32≤n) : 2^ell n < 4*n ∧ ell n ≤ 4*n := by
  have lt : 2^ell n < 4*n := Nat.pow_lt_of_lt_clog (by rw [four_clog hn];omega)
  exact ⟨lt,(Nat.lt_two_pow_self.trans lt).le⟩

variable (U : Program) (X Y : Fin n → ℝ)
    (tape : ℕ → Fin (radix U n)) (s : Data)
set_option maxHeartbeats 850000 in
theorem den_run (sp : Space U n) (base : Base n s) (r6 : s.reg 6=Hpar n) :
    ∃ z, Exec U X Y tape denCmd s (denTime n) z ∧ Kept s z ∧ z.mem=s.mem ∧ z.reg 4=den n := by
  obtain ⟨hn,_,small,mid,big,rad⟩ := sp
  obtain ⟨hpos,_,_,h4⟩ := rootCeil_bounds (p:=1000) (n:=n) (by omega) (by decide)
  change (Hpar n)^4≤n at h4
  change 0<Hpar n at hpos
  have q : 0<quotient n := Nat.div_pos h4 (by positivity)
  have bound : quotient n ≤ n := Nat.div_le_self _ _
  have h2 : (Hpar n)^2 ≤ n := (Nat.pow_le_pow_right hpos (by decide : 2≤4)).trans h4
  have d : 2^level n ≤ n := den_le (by omega)
  have p : 4^level n ≤ n := (Nat.pow_log_le_self _ q.ne').trans bound
  have q' : quotient n < 4^(level n+1) := Nat.lt_pow_succ_log_self (by decide) _
  let I (i : ℕ) (a : Data) := Kept s a ∧ a.mem=s.mem ∧ a.reg 4=2^i ∧
    a.reg 6=quotient n ∧ a.reg 7=4^(i+1) ∧ a.reg 8=4
  let a := calculate U X Y tape s denInit
  have init : I 0 a := by
    refine ⟨?_,rfl,Nat.mod_eq_of_lt (by omega),?_,Nat.mod_eq_of_lt (by omega),Nat.mod_eq_of_lt (by omega)⟩
    · intro j hj
      simp only [a,denInit,calculate,Prim.eval,Data.write,show j≠4 by omega,show j≠6 by omega,
        show j≠7 by omega,show j≠8 by omega,if_false]
    · have e : (Hpar n)^2*(Hpar n)^2=(Hpar n)^4 := by ring
      have sq' := (sq (Hpar n)).symm
      have mc : quotient n < radix U n := by omega
      unfold quotient at mc
      simp (config := {decide := true}) only [a,denInit,calculate,Prim.eval,Data.write,Op.eval,if_true,if_false,
        r6,base.1,sq',e,Nat.mod_eq_of_lt (show (Hpar n)^2<radix U n by omega),
        Nat.mod_eq_of_lt (show (Hpar n)^4<radix U n by omega),Nat.mod_eq_of_lt mc,quotient]
  obtain ⟨z,ez,st,mem,hz,_⟩ :=
    iterate U X Y (dropTape tape 6) a 7 6 (straight denBody) 2 (level n) I init (by
      rintro b ⟨_,_,_,b6,b7,_⟩
      omega) (by
      rintro i hi b ⟨keep,mem,b4,b6,b7,b8⟩
      have inc : i+1≤level n := hi
      have l2 := (Nat.pow_le_pow_right (by decide : 0<2) inc).trans d
      have l4 := (Nat.pow_le_pow_right (by decide : 0<4) inc).trans (Nat.pow_log_le_self 4 q.ne')
      refine ⟨by omega,?_⟩
      intro t
      refine ⟨_,straight_exec U X Y denBody t b,?_,mem,?_,b6,?_,b8⟩
      · intro r hr
        simp only [denBody,calculate,Prim.eval,Data.write,show r≠4 by omega,show r≠7 by omega,if_false]
        exact keep _ hr
      · change (b.reg 4+b.reg 4)%radix U n=_
        rw [b4,←Nat.mul_two,←Nat.pow_succ,Nat.mod_eq_of_lt (by omega)]
      · change (b.reg 7*b.reg 8)%radix U n=_
        rw [b7,b8,Nat.mod_eq_of_lt (by omega),←Nat.pow_succ])
  exact ⟨z,.seq (straight_exec U X Y denInit tape s) ez,st,mem,hz⟩

set_option maxHeartbeats 850000 in
theorem log_run (sp : Space U n) (base : Base n s) (r4 : s.reg 4=den n) :
    ∃ z, Exec U X Y tape logCmd s (logTime n) z ∧ Kept s z ∧ z.mem=s.mem ∧
      z.reg 3=2*n ∧ z.reg 4=den n ∧ z.reg 5=ell n := by
  obtain ⟨hn,_,small,mid,big,rad⟩ := sp
  obtain ⟨pow,le⟩ := ell_space hn
  have final : 2*n ≤ 2^ell n := Nat.le_pow_clog (by decide) _
  let I (i : ℕ) (a : Data) := Kept s a ∧ a.mem=s.mem ∧ a.reg 3=2*n ∧ a.reg 4=den n ∧
    a.reg 5=i ∧ a.reg 6=2*n-1 ∧ a.reg 7=2^i
  let a := calculate U X Y tape s logInit
  have sub : (2*n+radix U n-1)%radix U n=2*n-1 := by
    rw [show 2*n+radix U n-1=2*n-1+radix U n by omega,Nat.add_mod_right,Nat.mod_eq_of_lt (by omega)]
  have init : I 0 a := by
    refine ⟨?_,rfl,?_,r4,Nat.zero_mod _,?_,Nat.mod_eq_of_lt (by omega)⟩
    · intro j hj
      simp only [a,logInit,calculate,Prim.eval,Data.write,show j≠3 by omega,show j≠5 by omega,
        show j≠6 by omega,show j≠7 by omega,if_false]
    all_goals simp (config := {decide := true}) only [a,logInit,calculate,Prim.eval,Data.write,Op.eval,if_true,
      if_false,base.1,base.2.1,←two_mul,Nat.mod_eq_of_lt (show 2*n<radix U n by omega),sub]
  obtain ⟨z,ez,st,mem,h3,h4,h5,_⟩ :=
    iterate U X Y (dropTape tape 4) a 7 6 (straight logBody) 2 (ell n) I init (by
      rintro b ⟨_,_,_,_,_,b6,b7⟩
      omega) (by
      rintro i hi b ⟨keep,mem,b3,b4,b5,b6,b7⟩
      have lt : 2^i < 2*n := Nat.pow_lt_of_lt_clog hi
      have b1 := (keep 1 (by decide)).trans base.2.1
      refine ⟨by omega,?_⟩
      intro t
      refine ⟨_,straight_exec U X Y logBody t b,?_,mem,b3,b4,?_,b6,?_⟩
      · intro r hr
        simp only [logBody,calculate,Prim.eval,Data.write,show r≠5 by omega,show r≠7 by omega,if_false]
        exact keep _ hr
      · change (b.reg 5+b.reg 1)%radix U n=_
        rw [b5,b1,Nat.mod_eq_of_lt (by omega)]
      · change (b.reg 7+b.reg 7)%radix U n=_
        rw [b7,Nat.mod_eq_of_lt (by omega),←Nat.mul_two,←Nat.pow_succ])
  exact ⟨z,.seq (straight_exec U X Y logInit tape s) ez,st,mem,h3,h4,h5⟩

end XYSort.RAM.Request
end

-- Solutions.BlockDrawData
section
namespace XYSort.RAM.BlockDraw
open Finset MS
variable {n M t : ℕ} {F : Family M} {U : Program} {s z y : Data}
structure Input (n : ℕ) (F : Family M) (s : Data) : Prop where
  length : s.reg 38=F.ℓ
  rows : ∀ i, s.mem (sizes n+i.val)=F.m i
  cols : ∀ i, s.mem (sizes n+n^2+i.val)=F.q i

structure Regs (n : ℕ) (s : Data) : Prop where
  dst : s.reg 18=pool n
  src : s.reg 19=coins n
  lens : s.reg 20=BlockDraw.lens n
  ptr : s.reg 21=out n
  cols : s.reg 22=sizes n+n^2
  rows : s.reg 23=sizes n
  log : s.reg 24=ell n^2
  root : s.reg 25=Hpar n

theorem Regs.stays (r : Regs n s) (h : Stable s z 17) : Regs n z := by
  obtain ⟨a,b,c,d,e,f,g,l⟩ := r
  constructor <;> rw [h _ (by decide)] <;> assumption

theorem stable_base (base : Base n s) (h : Stable s z t) : Base n z :=
  ⟨(h _ (by omega)).trans base.1,(h _ (by omega)).trans base.2.1,
    (h _ (by omega)).trans base.2.2⟩

theorem Seed.move {w : Coins U n} (seed : Seed w s) (sp : Space U n)
    (h : ∀ j, j < out n → z.mem j=s.mem j) : Seed w z := by
  have := sp.seed; have := sp.left; have := cap_bound n
  intro j; exact (h _ (by omega)).trans (seed j)

theorem Input.move (src : Input n F s) (sp : Space U n) (b : Bounds n F)
    (r : z.reg 38=s.reg 38) (h : ∀ j, j < out n → z.mem j=s.mem j) : Input n F z := by
  have := sp.left; have := b.num
  exact ⟨r.trans src.length,fun i => (h _ (by omega)).trans (src.rows i),
    fun i => (h _ (by omega)).trans (src.cols i)⟩

theorem bounds_q (hn : 32 ≤ n) (b : Bounds n F) (i : Fin F.ℓ) :
    F.q i ≤ n^2 ∧ F.q i * Hpar n ≤ n^2 ∧ count n F i ≤ n^2 := by
  have h : count n F i ≤ n^2 := by have := b.endpos i; have := cap_bound n;omega
  have hp : 0 < Hpar n := (rootCeil_bounds (by omega) (by decide : 8≤1000)).1
  have he : 0 < ell n := Nat.clog_pos (by decide) (by omega)
  have le : F.q i * Hpar n ≤ n^2 := (Nat.le_mul_of_pos_right _ (pow_pos he 2)).trans h
  exact ⟨(Nat.le_mul_of_pos_right _ hp).trans le,le,h⟩

end XYSort.RAM.BlockDraw
end

-- Solutions.UnionFind
section
namespace XYSort.RAM.UF
open MS
variable {N a x y r h n : ℕ} {s z : Data}
theorem base_eq {k : ℕ} (b : Base n s) (m : Stable s z k) : Base n z :=
  ⟨(m 0 (by omega)).trans b.1,(m 1 (by omega)).trans b.2.1,(m 9 (by omega)).trans b.2.2⟩

end XYSort.RAM.UF
end

-- Solutions.BatchStep
section
namespace XYSort.RAM.Gap.Batch
open MS
variable {M n q r t : ℕ} {s z : Data} {k : Event M → ℕ}
theorem spaces (hn : 30 ≤ n) :
    30*n ≤ n^2 ∧ 30*n^2 ≤ n^3 ∧ 30*n^3 ≤ n^4 ∧ 30*n^4 ≤ n^5 ∧ 30*n^5 ≤ n^6 := by
  have h (m : ℕ) : 30*n^m ≤ n^(m+1) := by
    rw [pow_succ']; exact Nat.mul_le_mul_right _ hn
  exact ⟨by simpa using h 1,h 2,h 3,h 4,h 5⟩

end XYSort.RAM.Gap.Batch
end

-- Solutions.UnionPaths
section
namespace XYSort.RAM.UF
open MS Forest Finset
variable {N h k m : ℕ} {s z : Data} {V I : Type} [DecidableEq V] [Fintype V]
  {enc : V ≃ Fin N} {l r : ℕ → V} {e : ℕ → I → ℤ} {S : Forest.State V I}
  {U : Finset V}
theorem Built.size (w : Built s h enc S e m k U) :
    U.card = (roots S).card + k ∧ roots S ⊆ U := by
  induction w with
  | start => exact ⟨by omega,Subset.rfl⟩
  | add _ hx _ _ ih =>
    exact ⟨by rw [card_insert_of_notMem hx,ih.1]; omega,
      Subset.trans ih.2 (subset_insert _ _)⟩

theorem Built.move (w : Built s h enc S e m k U)
    (mem : ∀ i, h ≤ i → i<h+4*k → z.mem i=s.mem i) : Built z h enc S e m k U := by
  induction w with
  | start => exact .start
  | @add k U x y b _ hx hy op ih =>
    have eq : ticket z h k=ticket s h k := mem _ (by unfold addr; omega) (by unfold addr; omega)
    refine .add (ih (fun j hj hj' => mem j hj (by omega))) hx hy (b:=b)
      ⟨?_,?_,?_,op.bit,by rw [eq]; exact op.bound,by rw [eq]; exact op.equation⟩
    · exact (mem _ (by unfold addr; omega) (by unfold addr; omega)).trans op.child
    · exact (mem _ (by unfold addr; omega) (by unfold addr; omega)).trans op.par
    · exact (mem _ (by unfold addr; omega) (by unfold addr; omega)).trans op.flag

end XYSort.RAM.UF
end

-- Solutions.UnionAdjoint
section
namespace XYSort.RAM.UF
open MS Forest Finset
variable {N h k m d n : ℕ} {s z : Data} {V I : Type} [DecidableEq V] [Fintype V]
  {enc : V ≃ Fin N} {e : ℕ → I → ℤ} {S : Forest.State V I}
  {U : Finset V} {p : V → ℤ} {l r : ℕ → V}
theorem Built.bound (w : Built s h enc S e m k U) : k ≤ N := by
  have hc := card_le_univ U
  rw [Fintype.card_congr enc,Fintype.card_fin] at hc
  have := w.size.1
  omega

end XYSort.RAM.UF
end

-- Solutions.UnionPackets
section
namespace XYSort.RAM.Gap.OpMap
open Finset Cross Signed MS UF
variable {n q h a k j m : ℕ} {s z : Data}
  {R : ℕ → Fin q → ℤ} {F : ℕ → Fin q → ℤ} {cmd : Cmd}
theorem Packets.move (ok : Packets s n a k R F)
    (mem : ∀ i, a ≤ i → i<a+4*k → z.mem i=s.mem i) : Packets z n a k R F := by
  intro i hi
  rw [mem _ (by unfold addr;omega) (by unfold addr;omega),
    mem _ (by unfold addr;omega) (by unfold addr;omega),
    mem _ (by unfold addr;omega) (by unfold addr;omega),
    mem _ (by unfold addr;omega) (by unfold addr;omega)]
  exact ok i hi

end XYSort.RAM.Gap.OpMap
end

-- Solutions.UnionLayer
section
namespace XYSort.RAM.UF
open Forest Finset
variable {n N m h k : ℕ} {s : Data} {V I J : Type} [DecidableEq V] [Fintype V]
  {enc : V ≃ Fin N} {S : Forest.State V I} {e : ℕ → I → ℤ} {U : Finset V}
end XYSort.RAM.UF
namespace XYSort.RAM.Gap.OpMap
open Finset Cross Signed MS UF
open scoped Classical
variable {n M K q h m k : ℕ} {s z : Data} {tag : Fin M → Fin (matchingCount n)}
  {P Q : Fin M → IndexPair n} {D : HeavyData n M K} {T : RoundTape n}
  {σ : Fin q ≃ ↥(sources D T)} {R : ℕ → Fin q → ℤ} {G : Vertex n → Fin q → ℤ}
  {l r : ℕ → Vertex n} {e : ℕ → MixedCoord n M K → ℤ}
theorem Layer.move (old : Layer s h R G)
    (mem : ∀ i, h ≤ i → i≤sizePtr n h → z.mem i=s.mem i) : Layer z h R G := by
  obtain ⟨S,F,m,k,eq,zero,sz,pr,packet⟩ := old
  have bound := pr.bound
  unfold sizePtr packetBase at *
  refine ⟨S,F,m,k,eq,zero,(mem _ (by omega) le_rfl).trans sz,
    pr.move (fun j hj hj' => mem j hj (by omega)),?_⟩
  intro j hj
  have eq : ticket z h j=ticket s h j := mem _ (by unfold addr;omega) (by unfold addr;omega)
  dsimp only;rw [eq]
  exact packet.move (z:=z) (fun i hi hi' => mem i (by omega) (by omega)) j hj

end XYSort.RAM.Gap.OpMap
end

-- Solutions.UnionCallbacks
section
namespace XYSort.RAM.Gap.OpMap
open Finset Cross Signed MS UF
variable {n M q : ℕ} {s z : Data} {tag : Fin M → Fin (matchingCount n)}
  {P Q : Fin M → IndexPair n} {G : Vertex n → Fin q → ℤ}
theorem Compiled.copy (ok : Compiled s tag P Q G) (hn : 30≤n) (hm : M≤n^2)
    (low : ∀ i, i<20*n^5 → z.mem i=s.mem i)
    (p0 : ∀ i, 100*n^5 ≤ i → i≤sizePtr n (100*n^5) → z.mem i=s.mem i)
    (p1 : ∀ i, 101*n^5 ≤ i → i≤sizePtr n (101*n^5) → z.mem i=s.mem i) :
    Compiled z tag P Q G := by
  obtain ⟨U,aux,main,links⟩ := ok
  refine ⟨U,aux.move p0,main.move p1,?_⟩
  obtain ⟨a,b,c,d,_⟩ := Batch.spaces hn
  have hs := sampleLength_le (by omega : 2≤n)
  intro i
  have hi := i.isLt
  have l := links i
  dsimp only at l ⊢
  rw [low _ (by omega),low (1+2*n^2+s.mem (n^3+i.val)) (by omega),
    low (1+21*n^2+_) (by omega),low (1+4*n^2+s.mem (1+2*n^2+_)) (by omega),
    low (1+4*n^2+_) (by omega)]
  exact l

end XYSort.RAM.Gap.OpMap
end

-- Solutions.CutSetup
section
namespace XYSort.RAM.Cut
open MS Finset Filter Blocks
variable {n M N R : ℕ} {s z : Data}
set_option exponentiation.threshold 1100
structure Size (n M N R : ℕ) : Prop where
  hn : 300≤n
  sq : n≤n^2
  mid : 2*n^2≤n^5
  cube : n*n^2≤n^5
  high : 300*n^5≤n^60
  space : 5*n^60<R
  hm : M≤n^2
  hb : N≤n^2
  pos : 0<Hpar n
  small : Hpar n≤n
  win : J n≤Hpar n

theorem size (A : Program) (ha : 70≤A.factor) (hn : 300≤n) (hm : M≤n^2) (hb : N≤n^2)
    (win : J n≤Hpar n) : Size n M N (radix A n) := by
  have p : 0<n := by omega
  have grow (j : ℕ) : 300*n^j ≤ n^(j+1) := by rw [pow_succ'];exact Nat.mul_le_mul_right _ hn
  have cb : n*n^2 ≤ n^5 := by rw [←pow_succ'];exact Nat.pow_le_pow_right p (by decide)
  exact ⟨hn,by simpa using Nat.pow_le_pow_right p (by decide : 1≤2),
    (Nat.mul_le_mul_right _ (by omega : 2≤n)).trans cb,cb,
    (grow 5).trans (Nat.pow_le_pow_right p (by decide)),
    ((Nat.mul_le_mul_right _ (by omega : 5≤300)).trans (grow 60)).trans_lt
      (radix_power_lt A n (by omega)),hm,hb,
    (rootCeil_bounds (p:=1000) (n:=n) (by omega) (by decide)).1,
    Request.hpar_le (by omega),win⟩

structure Regs (n M N : ℕ) (s : Data) : Prop where
  base : Base n s
  weights : s.reg 22=230*n^5
  forward : s.reg 23=231*n^5
  backward : s.reg 24=232*n^5
  hist : s.reg 25=233*n^5
  lost : s.reg 26=235*n^5
  good : s.reg 27=12*n^5
  bins : s.reg 28=223*n^5
  window : s.reg 29=J n
  sq : s.reg 30=n^2
  ext : s.reg 31=229*n^5
  rows : s.reg 34=M
  count : s.reg 36=N
  period : s.reg 37=Hpar n

theorem Regs.move (r : Regs n M N s) (h : Stable s z 21) : Regs n M N z :=
  ⟨⟨(h _ (by decide)).trans r.base.1,(h _ (by decide)).trans r.base.2.1,
    (h _ (by decide)).trans r.base.2.2⟩,(h _ (by decide)).trans r.weights,
    (h _ (by decide)).trans r.forward,(h _ (by decide)).trans r.backward,
    (h _ (by decide)).trans r.hist,(h _ (by decide)).trans r.lost,
    (h _ (by decide)).trans r.good,(h _ (by decide)).trans r.bins,
    (h _ (by decide)).trans r.window,(h _ (by decide)).trans r.sq,
    (h _ (by decide)).trans r.ext,(h _ (by decide)).trans r.rows,
    (h _ (by decide)).trans r.count,(h _ (by decide)).trans r.period⟩

variable (A : Program) (X Y : Fin n → ℝ) (tape : ℕ → Fin (radix A n))
set_option maxHeartbeats 1500000 in
theorem setup_run (sp : Size n M N (radix A n)) (base : Base n s) (rows : s.reg 34=M)
    (count : s.reg 36=N) (per : s.reg 37=Hpar n) (log : s.reg 38=ell n) :
    ∃ z, Exec A X Y tape (straight setup) s 21 z ∧ Stable s z 31 ∧ z.mem=s.mem ∧ Regs n M N z := by
  obtain ⟨h₁,h₂,h₃,_,h₄,h₅,_,_,_,h₆,h₇⟩ := sp
  have fit (x : ℕ) (h : x<300) : x<radix A n := by omega
  have addr (x : ℕ) (h : x<300) : x*n^5<radix A n :=
    (Nat.mul_le_mul_right (n^5) h.le).trans_lt (by omega)
  have f2 : n^2<radix A n := by omega
  have f4 : n^4<radix A n := (Nat.pow_le_pow_right (by omega : 0<n) (show 4≤5 by decide)).trans_lt (by omega)
  have f5 : n^5<radix A n := by omega
  have fj : 100*ell n<radix A n := by unfold J at h₇;omega
  refine ⟨_,straight_exec A X Y setup tape s,?_,rfl,base,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,rows,count,per⟩
  · intro j hj
    simp only [setup,calculate,Prim.eval,Data.write,show j≠3 by omega,show j≠22 by omega,
      show j≠23 by omega,show j≠24 by omega,show j≠25 by omega,show j≠26 by omega,show j≠27 by omega,
      show j≠28 by omega,show j≠29 by omega,show j≠30 by omega,show j≠31 by omega,if_false]
  all_goals
    simp (config:={decide:=true}) only [setup,calculate,Prim.eval,Data.write,Op.eval,if_true,if_false,
      base.1,log,←sq,show (n^2)^2=n^4 by ring,show n^4*n=n^5 by ring,Nat.mod_eq_of_lt f2,
      Nat.mod_eq_of_lt f4,Nat.mod_eq_of_lt f5,Nat.mod_eq_of_lt fj,J,
      Nat.mod_eq_of_lt (fit 230 (by decide)),Nat.mod_eq_of_lt (fit 231 (by decide)),
      Nat.mod_eq_of_lt (fit 232 (by decide)),Nat.mod_eq_of_lt (fit 233 (by decide)),
      Nat.mod_eq_of_lt (fit 235 (by decide)),Nat.mod_eq_of_lt (fit 12 (by decide)),
      Nat.mod_eq_of_lt (fit 223 (by decide)),Nat.mod_eq_of_lt (fit 229 (by decide)),
      Nat.mod_eq_of_lt (fit 100 (by decide)),Nat.mod_eq_of_lt (addr 230 (by decide)),
      Nat.mod_eq_of_lt (addr 231 (by decide)),Nat.mod_eq_of_lt (addr 232 (by decide)),
      Nat.mod_eq_of_lt (addr 233 (by decide)),Nat.mod_eq_of_lt (addr 235 (by decide)),
      Nat.mod_eq_of_lt (addr 12 (by decide)),Nat.mod_eq_of_lt (addr 223 (by decide)),
      Nat.mod_eq_of_lt (addr 229 (by decide))]

end XYSort.RAM.Cut
end

-- Solutions.CutLoop
section
namespace XYSort.RAM.Cut
open MS Finset
variable {n M N stop m : ℕ} {s z : Data}
theorem dec {i R : ℕ} (h : i<R) : (1+i+R-1)%R=i := by
  rw [show 1+i+R-1=i+R by omega,Nat.add_mod_right,Nat.mod_eq_of_lt h]

theorem minus {i j R : ℕ} (h : j ≤ i) (g : i<R) : (i+R-j)%R=i-j := by
  rw [show i+R-j=i-j+R by omega,Nat.add_mod_right,Nat.mod_eq_of_lt (by omega)]

variable (A : Program) (X Y : Fin n → ℝ) (tape : ℕ → Fin (radix A n))
set_option maxHeartbeats 600000 in
theorem each_stable (body : Cmd) (bound : ℕ) (r : Base n s) (last : s.reg stop=m)
    (big : 21<stop) (space : 1+m<radix A n) (I : ℕ → (ℕ → ℕ) → Prop) (init : I 0 s.mem)
    (step : ∀ i < m, ∀ (a : Data) (w : ℕ → Fin (radix A n)),
      Stable s a 21 → a.reg 2=1+i → I i a.mem →
      ∃ k ≤ bound, ∃ z, Exec A X Y w body a k z ∧ Stable a z 21 ∧ z.reg 2=1+i ∧ I (i+1) z.mem) :
    ∃ t ≤ (bound+3)*m+3, ∃ z, Exec A X Y tape (each stop body) s t z ∧ Stable s z 21 ∧ I m z.mem := by
  let a := s.write (radix A n) 2 1
  let J' (i) (z : Data) := Stable s z 21 ∧ I i z.mem
  have init' : J' 0 a := ⟨fun _ _ => if_neg (by omega),init⟩
  have body' (i : ℕ) (hi : i<m) (v : Data) (w : ℕ → Fin (radix A n))
      (idx : v.reg 2=1+i) (lv : v.reg stop=1+m-1) (one : v.reg 1=1) (old : J' i v) :
      ∃ k z, Exec A X Y w body v k z ∧ 0≤k ∧ k≤bound ∧ z.reg 2=1+i ∧ z.reg stop=1+m-1 ∧
        z.reg 1=1 ∧ J' (i+1) (z.write (radix A n) 2 (1+i+1)) := by
    obtain ⟨k,hk,z,ez,sz,zi,inv⟩ := step i hi v w old.1 idx old.2
    refine ⟨k,z,ez,Nat.zero_le _,hk,zi,(sz _ (by omega)).trans lv,(sz _ (by decide)).trans one,?_,inv⟩
    intro j hj
    simp only [Data.write,if_neg (show j≠2 by omega)]
    exact (sz _ hj).trans (old.1 _ hj)
  obtain ⟨k,z,ez,_,hk,_,_,_,inv⟩ :=
    exec_range_bounds (cur:=2) (last:=stop) (one:=1) (base:=1) (m:=m)
      A X Y (dropTape tape 1) a body J' (fun _ => 0) (fun _ => bound) (by omega) (by decide)
      (by omega) space (Nat.mod_eq_of_lt (by omega))
      (by rw [init'.1 _ (by omega),last];omega) r.2.1 init' body'
  rw [rangeCost_const] at hk
  exact ⟨1+k,by omega,z,.seq (.prim (.const 2 1)) ez,inv⟩

set_option maxHeartbeats 600000 in
theorem each_run (body : Cmd) (bound : ℕ) (r : Regs n M N s) (last : s.reg stop=m)
    (big : 21<stop) (space : 1+m<radix A n) (I : ℕ → (ℕ → ℕ) → Prop) (init : I 0 s.mem)
    (step : ∀ i < m, ∀ (a : Data) (w : ℕ → Fin (radix A n)),
      Regs n M N a → a.reg 2=1+i → I i a.mem →
      ∃ k ≤ bound, ∃ z, Exec A X Y w body a k z ∧ Stable a z 21 ∧ z.reg 2=1+i ∧ I (i+1) z.mem) :
    ∃ t ≤ (bound+3)*m+3, ∃ z, Exec A X Y tape (each stop body) s t z ∧ Stable s z 21 ∧ I m z.mem := by
  exact each_stable A X Y tape body bound r.base last big space I init
    (fun i hi a w h => step i hi a w (r.move h))

end XYSort.RAM.Cut
end

-- Solutions.CutCount
section
namespace XYSort.RAM.Cut
open MS Finset
variable {n M N b k H : ℕ} {s : Data} {C : Finset ℕ}
open scoped Classical
theorem flag_lt {R : ℕ} (sp : Size n M N R) {r i : ℕ} (hr : r<Hpar n) (hi : i<M) :
    235*n^5 ≤ flag n r i ∧ flag n r i < 236*n^5 := by
  have h := Nat.mul_le_mul_right (n^2) (show r+1≤n from hr.trans_le sp.small)
  rw [Nat.succ_mul] at h
  obtain ⟨_,_,_,_,_,_,_,_,_,_,_⟩ := sp;unfold flag;omega

theorem flag_eq {i j r q : ℕ} (hi : i<n^2) (hj : j<n^2) (eq : flag n r i=flag n q j) :
    r=q ∧ i=j := by
  have h : r*n^2+i=q*n^2+j := Nat.add_left_cancel eq
  rcases lt_trichotomy r q with d|d|d
  · have t := Nat.mul_le_mul_right (n^2) d;rw [Nat.succ_mul] at t;omega
  · subst q; exact ⟨rfl,Nat.add_left_cancel h⟩
  · have t := Nat.mul_le_mul_right (n^2) d;rw [Nat.succ_mul] at t;omega

end XYSort.RAM.Cut
end

-- Solutions.CutWindow
section
namespace XYSort.RAM.Cut
open MS Finset
open scoped Classical
variable {n M N i b : ℕ} {s a z : Data} {W : ℕ → ℕ} {good : Finset (Fin M)} {bin : Fin M → ℕ}
def before (S : Finset (Fin M)) (j : ℕ) := (S.filter fun i => i.val<j).card

theorem before_zero (S : Finset (Fin M)) : before S 0=0 := by simp [before]

theorem before_full (S : Finset (Fin M)) : before S M=S.card := by
  unfold before;rw [filter_true_of_mem (fun i _ => i.isLt)]

theorem before_le (S : Finset (Fin M)) (j) : before S j≤M :=
  (card_le_univ _).trans_eq (Fintype.card_fin _)

theorem before_succ (S : Finset (Fin M)) (j : Fin M) :
    before S (j.val+1)=before S j.val+if j∈S then 1 else 0 := by
  by_cases h : j∈S
  · have eq : S.filter (fun i => i.val<j.val+1) = insert j (S.filter fun i => i.val<j.val) := by
      ext i
      simp only [mem_filter,mem_insert]
      by_cases x : i=j
      · subst i;simp [h]
      · have ne : i.val≠j.val := fun d => x (Fin.ext d)
        simp [x,show i.val<j.val+1 ↔ i.val<j.val by omega]
    unfold before
    rw [eq,card_insert_of_notMem (by simp),if_pos h]
  · have eq : S.filter (fun i => i.val<j.val+1) = S.filter fun i => i.val<j.val := by
      ext i
      simp only [mem_filter]
      apply and_congr_right;intro hi
      have ne : i.val≠j.val := fun e => h (Fin.ext e ▸ hi)
      omega
    unfold before
    rw [eq,if_neg h,add_zero]

end XYSort.RAM.Cut
end

-- Solutions.BinLayout
section
namespace XYSort.RAM.Bins
open Finset
variable {M m : ℕ} {e : Fin m → Fin M} {δ : Fin M → ℝ}
theorem layout_exists (he : StrictMono e) (hd : Monotone δ) (pos : ∀ i, 0<δ i) :
    Nonempty (Layout e δ) := by
  classical
  by_cases zero : m=0
  · subst m
    have empty : listed e=∅ := by simp [listed]
    refine ⟨0,fun _ => 0,fun _ => 0,fun _ => 0,le_rfl,fun _ _ => rfl,?_,?_,monotone_const,?_,?_,
      fun _ _ _ _ _ => rfl,?_,fun _ => le_rfl,fun _ i => Fin.elim0 i⟩
    all_goals simp [empty]
  obtain ⟨N,μ,bin,hN,d,p,mono,lower,upper,first,last⟩ :=
    Blocks.binning (listed e) δ hd (fun i _ => pos i)
  have size : N≤m :=
    hN.trans (card_image_le.trans (by rw [card_univ,Fintype.card_fin]))
  have pick (b : ℕ) : ∃ l : ℕ, l≤m ∧
      (b<N → ∃ i : Fin m, i.val=l ∧ bin (e i)=b ∧ μ b=δ (e i)) ∧
      ∀ i : Fin m, l ≤ i.val ↔ b≤bin (e i) := by
    by_cases hb : b<N
    · obtain ⟨j,hj,bj,mj,minj⟩ := first b hb
      obtain ⟨k,_,rfl⟩ := mem_image.mp hj
      refine ⟨k.val,k.isLt.le,fun _ => ⟨k,rfl,bj,mj⟩,fun i => ⟨fun h =>
        bj.symm.trans_le (mono (he.monotone h)),?_⟩⟩
      intro h
      by_contra! lt
      have lt' : i<k := lt
      have eq := le_antisymm ((mono (he lt').le).trans_eq bj) h
      exact (he lt').not_ge (minj _ (listed_mem e _) eq)
    · refine ⟨m,le_rfl,fun h => (hb h).elim,?_⟩
      intro i
      have := (lower (e i) ⟨_,listed_mem e i,le_rfl⟩).1
      omega
  choose lo bound existsI up using pick
  let i : Fin m := ⟨0,by omega⟩
  have := (lower (e i) ⟨_,listed_mem e i,le_rfl⟩).1
  exact ⟨N,μ,bin,lo,size,by omega,d,p,mono,lower,upper,last,existsI,bound,up⟩

namespace Layout
end Layout
end XYSort.RAM.Bins
end

-- Solutions.BinState
section
namespace XYSort.RAM.Bins
open MS GapQueries
variable {M n m : ℕ} {e : Fin m → Fin M} {δ : Fin M → ℝ}
    {P : Program} {s z : Data} {U V : Fin M → Cell n}
structure Space (P : Program) (n M m : ℕ) : Prop where
  hn : 5000≤n
  rows : M≤n^2
  len : m≤M
  small : n≤n^2
  third : 30*n^2≤n^3
  fifth : 5000*n^3≤n^5
  room : 224*n^5<radix P n

theorem space_of (hf : 70≤P.factor) (hn : 5000≤n) (hm : M≤n^2) (h : m≤M) :
    Space P n M m := by
  have a : 30*n^2≤n^3 := by rw [pow_succ' n 2]; exact Nat.mul_le_mul_right _ (by omega)
  have b : 5000*n^3≤n^5 := by
    rw [show n^5=n^2*n^3 by ring]
    exact Nat.mul_le_mul_right _ (hn.trans (by rw [sq];exact Nat.le_mul_of_pos_left _ (by omega)))
  have c : 224*n^5 ≤ n^6 := by rw [pow_succ' n 5];exact Nat.mul_le_mul_right _ (by omega)
  exact ⟨hn,hm,h,by rw [sq];exact Nat.le_mul_of_pos_right _ (by omega),
    a,b,c.trans_lt (radix_power_lt P n (by omega))⟩

theorem record_range (sp : Space P n M m) (i : Fin m) :
    214*n^5≤record n i.val ∧ record n i.val+1<215*n^5 := by
  have st := Nat.mul_le_mul_right i.val (show stride≤5000 by decide)
  obtain ⟨_,_,_,_,_,_,_⟩ := sp
  unfold record
  omega

end XYSort.RAM.Bins
end

-- Solutions.BinList
section
namespace XYSort.RAM.Bins
open MS Finset
variable {M n m k : ℕ} {P : Program} {s z : Data} {A G J : Finset (Fin M)}
def rank (A : Finset (Fin M)) (k : ℕ) := (A.filter fun t => t.val<k).card

theorem rank_step (A : Finset (Fin M)) (t : Fin M) :
    rank A (t.val+1) = if t∈A then rank A t.val+1 else rank A t.val := by
  unfold rank
  split
  next ht =>
    have eq : A.filter (fun i => i.val<t.val+1) = insert t (A.filter fun i => i.val<t.val) := by
      ext i
      simp only [mem_filter,mem_insert]
      by_cases h : i=t
      · subst i; simp [ht]
      · simp only [h,false_or];constructor <;> rintro ⟨a,b⟩ <;> exact ⟨a,by omega⟩
    rw [eq,card_insert_of_notMem (by simp)]
  next ht =>
    congr 1
    ext i
    simp only [mem_filter]
    by_cases h : i=t
    · subst i;simp [ht]
    · constructor <;> rintro ⟨a,b⟩ <;> exact ⟨a,by omega⟩

theorem rank_strict {i j : Fin M} (hi : i∈A) (lt : i<j) : rank A i.val<rank A j.val := by
  have le : rank A (i.val+1)≤rank A j.val :=
    card_le_card (fun u hu => mem_filter.mpr
      ⟨(mem_filter.mp hu).1,lt_of_lt_of_le (mem_filter.mp hu).2 lt⟩)
  rw [rank_step,if_pos hi] at le
  exact le

theorem rank_index (A : Finset (Fin M)) (i : Fin A.card) :
    rank A (A.orderEmbOfFin rfl i).val = i.val := by
  let e := A.orderEmbOfFin rfl
  have eq : A.filter (fun j => j.val<(e i).val) = (Iio i).image e := by
    ext j
    rw [mem_filter,mem_image]
    constructor
    · rintro ⟨hj,lt⟩
      have h : j ∈ Set.range e := by unfold e; rwa [range_orderEmbOfFin]
      obtain ⟨k,rfl⟩ := h
      exact ⟨k,mem_Iio.mpr (e.lt_iff_lt.mp lt),rfl⟩
    · rintro ⟨k,hk,rfl⟩
      exact ⟨A.orderEmbOfFin_mem rfl k,e.lt_iff_lt.mpr (mem_Iio.mp hk)⟩
  unfold rank
  rw [eq,card_image_of_injective _ e.injective,Fin.card_Iio]

end XYSort.RAM.Bins
end

-- Solutions.CutTally
section
namespace XYSort.RAM.Cut
open MS Finset
variable {n M N R : ℕ} {s a : Data} {W : ℕ → ℕ} {good : Finset (Fin M)} {bin : Fin M → ℕ}
structure RowInput (n N R : ℕ) (good : Finset (Fin M)) (bin : Fin M → ℕ) (s : Data) : Prop where
  status : ∀ i : Fin M, s.mem (12*n^5+i.val)=0 ↔ i∈good
  fits : ∀ i : Fin M, s.mem (12*n^5+i.val)<R
  bound : ∀ i ∈ good, bin i<N
  bins : ∀ i ∈ good, s.mem (223*n^5+i.val)=bin i

theorem RowInput.move {z : Data} (h : RowInput n N R good bin s)
    (sp : Size n M N R) (eq : ∀ k<230*n^5, z.mem k=s.mem k) : RowInput n N R good bin z := by
  have := sp.mid;have := sp.hm
  refine ⟨fun i => ?_,fun i => ?_,h.bound,fun i hi => ?_⟩
  · rw [eq _ (by omega),h.status]
  · rw [eq _ (by omega)];exact h.fits _
  · rw [eq _ (by omega),h.bins _ hi]

end XYSort.RAM.Cut
end

-- Solutions.CutMachine
section
namespace XYSort.RAM.Cut
open MS Finset Blocks
variable {n M N : ℕ} {s : Data} {P good : Finset (Fin M)} {w : P → ℕ}
  {bin : Fin M → ℕ} {V : ℕ → ℕ}
theorem Result.flags (h : Result s n N V good bin) (i : Fin M) :
    s.mem (235*n^5+(s.reg 39*n^2+i.val))=if i∈loss n N V good bin (s.reg 39) then 1 else 0 :=
  (h.data _ h.min.1).2 i

end XYSort.RAM.Cut
end

-- Solutions.CutBounds
section
namespace XYSort.RAM.Cut
open MS Finset Blocks
variable {n M N i j q : ℕ} {s : Data} {V : ℕ → ℕ}
def cuts (n N : ℕ) (V : ℕ → ℕ) (q : ℕ) :=
  cutResidue (allowedCuts N V) (Hpar n) q

def stopAt (N : ℕ) (C : Finset ℕ) (j : ℕ) := j+1=N ∨ j∈C

theorem stop_eq {C : Finset ℕ} (hj : j<N) (h : stopAt N C j) : blockOf N C j=j+1 := by
  have mem : j+1 ∈ blockEnds N C := mem_blockEnds.mpr ⟨hj,Nat.succ_pos _,by simpa [stopAt] using h⟩
  exact blockOf_eq mem (mem_Ico.mpr ⟨Nat.le_of_lt_succ (block_membership mem).2.1,by omega⟩)

theorem continue_eq {C : Finset ℕ} (hj : j<N) (h : ¬ stopAt N C j) :
    j+1<N ∧ blockOf N C j=blockOf N C (j+1) := by
  unfold stopAt at h
  have lt : j+1<N := by omega
  refine ⟨lt,(same_block_iff (by omega) lt).mpr ?_⟩
  rintro ⟨c,hc,lo,hi⟩
  exact h (Or.inr ((show c=j by omega) ▸ hc))

theorem mod_rotate {j q H : ℕ} (hq : q<H) :
    (H-q+j%H)%H=0 ↔ j%H=q := by
  have same : H-q+j%H=H+(j%H)-q := by omega
  have hj := Nat.mod_lt j (by omega : 0<H)
  constructor
  · intro h
    have eq : (H-q+j%H+q)%H=j%H := by
      rw [show H-q+j%H+q=H+j%H by omega,Nat.add_mod_left,Nat.mod_mod]
    rw [Nat.add_mod,h,zero_add,Nat.mod_mod,Nat.mod_eq_of_lt hq] at eq
    exact eq.symm
  · intro e;rw [e,show H-q+q=H by omega,Nat.mod_self]

variable (A : Program) (X Y : Fin n → ℝ) (tape : ℕ → Fin (radix A n))
set_option maxHeartbeats 1100000 in
theorem bound_head (sp : Size n M N (radix A n)) (lim : 10*n^60<radix A n)
    (r : Regs n M N s) (tab : Tables s n N V) (period : s.reg 39=q) (hq : q<Hpar n)
    (hi : i<N) (idx : s.reg 2=1+i) :
    let b := N-(1+i)
    ∃ z, Exec A X Y tape (straight boundHead) s 17 z ∧ Stable s z 21 ∧ z.mem=s.mem ∧
      z.reg 2=1+i ∧ z.reg 4=b+1 ∧ z.reg 8=localEnd n b ∧
      (z.reg 6=0 ↔ binScan V (b+1)=0 ∧ binReverse N V (b+1)=0 ∧ b%Hpar n=q) := by
  intro b
  have hb : b+1≤N := by unfold b;omega
  obtain ⟨x,y⟩ := tab.fits _ hb
  have t := Nat.mod_lt b sp.pos
  have t' := Nat.mod_lt (Hpar n-q+b%Hpar n) sp.pos
  obtain ⟨_,_,_,_,_,_,_,_,_,_,_⟩ := sp
  have h1 : N<radix A n := by omega
  have h2 : b+1<radix A n := by omega
  have h3 : b%Hpar n<radix A n := by omega
  have h4 : Hpar n<radix A n := by omega
  have h5 : Hpar n-q+b%Hpar n<radix A n := by omega
  have h6 : (Hpar n-q+b%Hpar n)%Hpar n<radix A n := by omega
  have h7 : 231*n^5+(b+1)<radix A n := by omega
  have h8 : 232*n^5+(b+1)<radix A n := by omega
  have h9 : binScan V (b+1)<radix A n := by omega
  have h10 : binReverse N V (b+1)<radix A n := by omega
  have h11 : binScan V (b+1)+binReverse N V (b+1)<radix A n := by omega
  have h12 : binScan V (b+1)+binReverse N V (b+1)+(Hpar n-q+b%Hpar n)%Hpar n<radix A n := by omega
  have h13 : n^4<radix A n := (Nat.pow_le_pow_right (by omega : 0<n) (show 4≤5 by decide)).trans_lt (by omega)
  have h14 : n^5<radix A n := by omega
  have h15 : 236<radix A n := by omega
  have h16 : 236*n^5<radix A n := by omega
  have h17 : 236*n^5+b<radix A n := by omega
  have sub : (N+radix A n-(1+i))%radix A n=b := minus (by omega) h1
  refine ⟨_,straight_exec A X Y boundHead tape s,?_,rfl,idx,?_⟩
  · intro j hj
    simp only [boundHead,calculate,Prim.eval,Data.write,show j≠3 by omega,show j≠4 by omega,
      show j≠5 by omega,show j≠6 by omega,show j≠7 by omega,show j≠8 by omega,show j≠10 by omega,if_false]
  simp (config:={decide:=true}) only [boundHead,calculate,Prim.eval,Data.write,Op.eval,if_true,if_false,
    idx,r.base.1,r.base.2.1,r.count,r.period,r.sq,r.forward,r.backward,period,localEnd,sub,
    show n^2*n^2=n^4 by ring,show n^4*n=n^5 by ring,minus hq.le h4,
    Nat.mod_eq_of_lt h2,Nat.mod_eq_of_lt h3,Nat.mod_eq_of_lt h5,Nat.mod_eq_of_lt h6,
    Nat.mod_eq_of_lt h7,Nat.mod_eq_of_lt h8,tab.forward _ hb,tab.backward _ hb,
    Nat.mod_eq_of_lt h9,Nat.mod_eq_of_lt h10,Nat.mod_eq_of_lt h11,Nat.mod_eq_of_lt h12,
    Nat.mod_eq_of_lt h13,Nat.mod_eq_of_lt h14,Nat.mod_eq_of_lt h15,Nat.mod_eq_of_lt h16,
    Nat.mod_eq_of_lt h17,true_and]
  rw [← mod_rotate (j:=b) hq]
  omega

end XYSort.RAM.Cut
end

-- Solutions.CutLocate
section
namespace XYSort.RAM.Cut
open MS Finset Blocks
variable {n M N i j q : ℕ} {s a : Data} {V : ℕ → ℕ}
def Located (s : Data) (n N : ℕ) (C : Finset ℕ) (i : ℕ) (mem : ℕ → ℕ) :=
  (∀ k, k<236*n^5 ∨ 236*n^5+N≤k → mem k=s.mem k) ∧
  ∀ j, N-i ≤ j → j<N → mem (localEnd n j)=blockOf N C j

theorem Located.store {C : Finset ℕ} {z : Data} (old : Located s n N C i a.mem) (hi : i<N)
    (wr : ∀ k, z.mem k=if k=localEnd n (N-(1+i)) then blockOf N C (N-(1+i)) else a.mem k) :
    Located s n N C (i+1) z.mem := by
  refine ⟨fun k hk => ?_,fun j lo lt => ?_⟩
  · rw [wr,if_neg (by unfold localEnd;omega),old.1 _ hk]
  · rw [wr]
    split
    next h => rw [show j=N-(1+i) by unfold localEnd at h;omega]
    next h => exact old.2 _ (by unfold localEnd at h;omega) lt

variable (A : Program) (X Y : Fin n → ℝ) (tape : ℕ → Fin (radix A n))
set_option maxHeartbeats 1050000 in
theorem bound_run (sp : Size n M N (radix A n)) (lim : 10*n^60<radix A n)
    (r : Regs n M N a) (tab : Tables s n N V) (period : a.reg 39=q) (hq : q<Hpar n)
    (hi : i<N) (idx : a.reg 2=1+i)
    (old : Located s n N (cuts n N V q) i a.mem) :
    ∃ t ≤ 24, ∃ z, Exec A X Y tape boundOp a t z ∧ Stable a z 21 ∧ z.reg 2=1+i ∧
      Located s n N (cuts n N V q) (i+1) z.mem := by
  have big := sp.mid
  have ub := sp.hb
  have ta : Tables a n N V := ⟨fun j hj => (old.1 _ (Or.inl (by omega))).trans (tab.forward j hj),
    fun j hj => (old.1 _ (Or.inl (by omega))).trans (tab.backward j hj),tab.fits⟩
  obtain ⟨v,ev,sv,mv,vi,v4,v8,hv⟩ := bound_head A X Y tape sp lim r ta period hq hi idx
  let b := N-(1+i)
  have hb : b<N := by unfold b;omega
  have v36 := (sv 36 (by decide)).trans r.count
  have v9 := (sv 9 (by decide)).trans r.base.2.2
  have keep (h : stopAt N (cuts n N V q) b) :
      Located s n N (cuts n N V q) (i+1) (v.store 8 4).mem := by
    refine old.store (z:=v.store 8 4) hi (fun j => ?_)
    change (if j=v.reg 8 then v.reg 4 else v.mem j) =
      (if j=localEnd n b then blockOf N (cuts n N V q) b else a.mem j)
    rw [v8,v4,mv,stop_eq hb h]
  by_cases stop : v.reg 36 ≤ v.reg 4
  · exact ⟨19,by decide,v.store 8 4,.seq ev (.ifTrue stop (.prim _)),sv,vi,keep (Or.inl (by unfold b;omega))⟩
  by_cases zero : v.reg 6 ≤ v.reg 9
  · have ⟨f,g,e⟩ := hv.mp (by omega)
    have hit : b∈cuts n N V q := mem_filter.mpr ⟨mem_allowedCuts.mpr ⟨by unfold b;omega,f,g⟩,e⟩
    exact ⟨21,by decide,v.store 8 4,.seq ev (.ifFalse stop (.ifTrue zero (.prim _))),sv,vi,keep (Or.inr hit)⟩
  have off : ¬stopAt N (cuts n N V q) b := by
    rintro (h|h)
    · unfold b at h;omega
    · obtain ⟨c,e⟩ := mem_filter.mp h
      have ⟨_,f,g⟩ := mem_allowedCuts.mp c
      have := hv.mpr ⟨f,g,e⟩;omega
  obtain ⟨lt,next⟩ := continue_eq hb off
  have val : v.mem (localEnd n b+1)=blockOf N (cuts n N V q) b := by
    rw [mv,next]
    exact old.2 _ (by unfold b;omega) lt
  have endBound := (mem_blockEnds.mp (blockOf_mem (cuts n N V q) hb).1).1
  have fit : blockOf N (cuts n N V q) b<radix A n := endBound.trans_lt (by have := sp.high;omega)
  have addr : localEnd n b+1<radix A n := by unfold localEnd;have := sp.high;omega
  let z := calculate A X Y (dropTape (dropTape (dropTape tape 17) 1) 1) v copyEnd
  refine ⟨24,by decide,z,.seq ev (.ifFalse stop (.ifFalse zero (straight_exec A X Y copyEnd _ v))),
    ?_,vi,old.store (z:=z) hi ?_⟩
  · intro j hj
    simp only [z,copyEnd,calculate,Prim.eval,Data.write,Data.store,show j≠3 by omega,if_false]
    exact sv _ hj
  intro j
  have h8 : v.reg 8=localEnd n b := v8
  have one := (sv 1 (by decide)).trans r.base.2.1
  simp (config:={decide:=true}) only [z,copyEnd,calculate,Prim.eval,Data.write,Data.store,Op.eval,
    if_true,if_false,h8,one,Nat.mod_eq_of_lt addr,val,Nat.mod_eq_of_lt fit]
  rw [mv]

theorem boundaries_run (sp : Size n M N (radix A n)) (lim : 10*n^60<radix A n)
    (r : Regs n M N s) (tab : Tables s n N V) (period : s.reg 39=q) (hq : q<Hpar n) :
    ∃ t ≤ 27*N+3, ∃ z, Exec A X Y tape boundaries s t z ∧ Stable s z 21 ∧
      Frame s z (236*n^5) N ∧ ∀ j<N, z.mem (localEnd n j)=blockOf N (cuts n N V q) j := by
  have space : 1+N<radix A n := by obtain ⟨_,_,_,_,_,_,_,_,_,_,_⟩ := sp;omega
  let I (i : ℕ) (a : Data) := Stable s a 21 ∧ Located s n N (cuts n N V q) i a.mem
  let v := s.write (radix A n) 2 1
  have init : I 0 v := ⟨fun _ _ => if_neg (by omega),fun _ _ => rfl,fun _ _ _ => False.elim (by omega)⟩
  have body (i) (hi : i<N) (a : Data) (w : ℕ → Fin (radix A n)) (idx : a.reg 2=1+i)
      (last : a.reg 36=1+N-1) (unit : a.reg 1=1) (inv : I i a) :
      ∃ k z, Exec A X Y w boundOp a k z ∧ 0≤k ∧ k≤24 ∧ z.reg 2=1+i ∧ z.reg 36=1+N-1 ∧
        z.reg 1=1 ∧ I (i+1) (z.write (radix A n) 2 (1+i+1)) := by
    obtain ⟨k,hk,z,ez,sz,zi,next⟩ := bound_run A X Y w sp lim (r.move inv.1) tab
      ((inv.1 39 (by decide)).trans period) hq hi idx inv.2
    refine ⟨k,z,ez,Nat.zero_le _,hk,zi,(sz 36 (by decide)).trans last,
      (sz _ (by decide)).trans unit,?_,next⟩
    intro j hj
    simp only [Data.write,if_neg (show j≠2 by omega)]
    exact (sz _ hj).trans (inv.1 _ hj)
  obtain ⟨k,z,ez,_,hk,_,_,_,sz,fz,arr⟩ :=
    exec_range_bounds (cur:=2) (last:=36) (one:=1) (base:=1) (m:=N)
      A X Y (dropTape tape 1) v boundOp I (fun _ => 0) (fun _ => 24) (by decide) (by decide)
      (by omega) space (Nat.mod_eq_of_lt (by omega)) (by rw [init.1 _ (by decide),r.count];omega)
      r.base.2.1 init body
  rw [rangeCost_const] at hk
  exact ⟨1+k,by omega,z,.seq (.prim (.const 2 1)) ez,sz,fz,fun j hj => arr j (by omega) hj⟩

end XYSort.RAM.Cut
end

-- Solutions.CutPack
section
namespace XYSort.RAM.Cut
open MS Finset Blocks
variable {n M N i j q R : ℕ} {s z : Data} {S : Finset (Fin M)} {b : Fin M → ℕ}
def cnt (n x : ℕ) := 239*n^5+x

structure Packed (s : Data) (n N : ℕ) (S : Finset (Fin M)) (b : Fin M → ℕ)
    (j : ℕ) (mem : ℕ → ℕ) : Prop where
  frame : ∀ x, x<237*n^5 ∨ 243*n^5≤x → mem x=s.mem x
  ords : ∀ i : Fin M, mem (ord n i.val)=
    if i.val<j ∧ i∈S then before (group S b (b i)) i.val+1 else 0
  ids : ∀ i : Fin M, mem (blk n i.val)=if i.val<j ∧ i∈S then b i else 0
  card : ∀ x≤N, mem (cnt n x)=before (group S b x) j
  rows : ∀ i∈S, i.val<j → mem (elt n (b i) (before (group S b (b i)) i.val))=i.val

theorem Packed.initial (sp : Size n M N R)
    (fresh : ∀ x, 237*n^5 ≤ x → x<240*n^5 → s.mem x=0) :
    Packed s n N S b 0 s.mem := by
  obtain ⟨_,_,_,_,_,_,_,_,_,_,_⟩ := sp
  refine ⟨fun _ _ => rfl,fun i => ?_,fun i => ?_,fun x hx => ?_,fun _ _ h => False.elim (by omega)⟩
  · unfold ord;rw [if_neg (by omega),fresh _ (by omega) (by omega)]
  · unfold blk;rw [if_neg (by omega),fresh _ (by omega) (by omega)]
  · unfold cnt;rw [before_zero,fresh _ (by omega) (by omega)]

theorem Packed.skip {t : Fin M} (h : Packed s n N S b t.val z.mem) (bad : t∉S) :
    Packed s n N S b (t.val+1) z.mem := by
  refine ⟨h.frame,fun i => ?_,fun i => ?_,fun x hx => ?_,fun i hi lt => ?_⟩
  · rw [h.ords];by_cases e : i=t
    · subst i;simp [bad]
    · have := mt Fin.ext e;simp only [show i.val<t.val+1 ↔ i.val<t.val by omega]
  · rw [h.ids];by_cases e : i=t
    · subst i;simp [bad]
    · have := mt Fin.ext e;simp only [show i.val<t.val+1 ↔ i.val<t.val by omega]
  · rw [h.card _ hx,before_succ,if_neg (show t∉group S b x from fun ht => bad (mem_filter.mp ht).1),add_zero]
  · have ne : i.val≠t.val := fun e => bad (Fin.ext e ▸ hi)
    exact h.rows i hi (by omega)

def appended (m : ℕ → ℕ) (n t x j : ℕ) (a : ℕ) :=
  if a=ord n t then j+1 else if a=blk n t then x else if a=cnt n x then j+1
  else if a=elt n x j then t else m a

theorem before_strict {t : Fin M} (h : t∈S) : before S t.val<M := by
  have a := before_le S (t.val+1)
  rw [before_succ,if_pos h] at a
  exact a

theorem elt_space (sp : Size n M N R) {x j : ℕ} (hx : x≤N) (hj : j<M) :
    242*n^5≤elt n x j ∧ elt n x j<243*n^5 := by
  have mul := Nat.mul_le_mul_right (n^2) (hx.trans sp.hb)
  rw [show n^2*n^2=n^4 by ring] at mul
  have grow : 300*n^4≤n^5 := by rw [pow_succ' n 4];exact Nat.mul_le_mul_right _ sp.hn
  have lt : n^2≤n^4 := Nat.pow_le_pow_right (by have := sp.hn;omega) (by decide)
  unfold elt;have := sp.hm;omega

set_option maxHeartbeats 1150000 in
theorem Packed.add {t : Fin M} (sp : Size n M N R) (h : Packed s n N S b t.val z.mem)
    (ok : t∈S) (bound : ∀ i∈S, b i≤N) :
    Packed s n N S b (t.val+1) (appended z.mem n t.val (b t) (before (group S b (b t)) t.val)) := by
  have lt := before_strict (S:=group S b (b t)) (mem_filter.mpr ⟨ok,rfl⟩)
  have addr := elt_space sp (bound _ ok) lt
  have ht := t.isLt
  have mid := sp.mid;have hm := sp.hm;have hn := sp.hb
  have big : 1≤n^5 := Nat.one_le_pow _ _ (by have := sp.hn;omega)
  have bt := bound _ ok
  refine ⟨?_,?_,?_,?_,?_⟩
  · intro x hx
    unfold appended ord blk cnt
    rw [if_neg (by omega),if_neg (by omega),if_neg (by omega),if_neg (by omega),h.frame _ hx]
  · intro i
    unfold appended
    by_cases eq : i=t
    · subst i;simp [ok]
    · have ne : i.val≠t.val := mt Fin.ext eq
      rw [if_neg (by unfold ord;omega),if_neg (by unfold ord blk;omega),
        if_neg (by unfold ord cnt;omega),if_neg (by unfold ord;omega),h.ords]
      simp only [show i.val<t.val+1 ↔ i.val<t.val by omega]
  · intro i
    unfold appended
    rw [if_neg (by unfold ord blk;omega)]
    by_cases eq : i=t
    · subst i;simp [ok]
    · have ne : i.val≠t.val := mt Fin.ext eq
      rw [if_neg (by unfold blk;omega),if_neg (by unfold blk cnt;omega),if_neg (by unfold blk;omega),h.ids]
      simp only [show i.val<t.val+1 ↔ i.val<t.val by omega]
  · intro x hx
    unfold appended
    rw [if_neg (by unfold ord cnt;omega),if_neg (by unfold blk cnt;omega),before_succ]
    by_cases eq : x=b t
    · subst x;rw [if_pos rfl,if_pos (show t∈group S b (b t) from mem_filter.mpr ⟨ok,rfl⟩)]
    · rw [if_neg (by unfold cnt;omega),if_neg (by unfold cnt;omega),h.card _ hx,
        if_neg (show t∉group S b x from fun e => eq (mem_filter.mp e).2.symm),add_zero]
  · intro i hi hi'
    have lr := before_strict (S:=group S b (b i)) (mem_filter.mpr ⟨hi,rfl⟩)
    have ai := elt_space sp (bound _ hi) lr
    unfold appended
    rw [if_neg (by unfold ord;omega),if_neg (by unfold blk;omega),if_neg (by unfold cnt;omega)]
    by_cases eq : i=t
    · subst i;rw [if_pos rfl]
    · have ne : i.val≠t.val := mt Fin.ext eq
      have lt' : i<t := Fin.lt_def.mpr (by omega)
      rw [if_neg _,h.rows _ hi (by omega)]
      intro he
      obtain ⟨same,rank⟩ := flag_eq (n:=n) (i:=before (group S b (b i)) i.val)
        (j:=before (group S b (b t)) t.val) (r:=b i) (q:=b t)
        (lr.trans_le hm) (lt.trans_le hm) (congrArg (fun x => 235*n^5+x) (Nat.add_left_cancel he))
      rw [same] at rank
      exact (Bins.rank_strict (A:=group S b (b t)) (mem_filter.mpr ⟨hi,same⟩) lt').ne rank

end XYSort.RAM.Cut
end

-- Solutions.CutNumber
section
namespace XYSort.RAM.Cut
open MS Finset Blocks
variable {n M N i : ℕ} {s a : Data} {C : Finset ℕ}
theorem number_next (C : Finset ℕ) (hi : i+1<N) :
    blockNo C (i+1)=blockNo C i+1/(blockOf N C i-i) := by
  by_cases h : i∈C
  · have eq : C.filter (· < i+1) = insert i (C.filter (· < i)) := by
      ext j
      simp only [mem_filter,mem_insert]
      by_cases hj : j=i
      · subst j;simp [h]
      · simp [hj,show j < i+1 ↔ j < i by omega]
    rw [stop_eq (by omega) (Or.inr h),blockNo,eq,card_insert_of_notMem (by simp)]
    simp [blockNo]
  · have p := continue_eq (N:=N) (C:=C) (j:=i) (by omega) (fun e => h (e.resolve_left hi.ne))
    have e := (blockNo_iff_blockOf (C:=C) (Nat.le_succ i) hi).mpr p.2
    have a := (mem_Ico.mp (blockOf_mem C hi).2).2
    rw [p.2,Nat.div_eq_of_lt (by omega),add_zero,e]

def NInv (s : Data) (n N : ℕ) (C : Finset ℕ) (k : ℕ) (mem : ℕ → ℕ) :=
  (∀ j, j<243*n^5 ∨ 243*n^5+(N+1)≤j → mem j=s.mem j) ∧
  ∀ i<N, i≤k → mem (numberAddr n i)=blockNo C i

variable (A : Program) (X Y : Fin n → ℝ) (tape : ℕ → Fin (radix A n))
set_option maxHeartbeats 1000000 in
theorem number_step (sp : Size n M N (radix A n)) (r : Regs n M N a)
    (ends : ∀ j<N, s.mem (localEnd n j)=blockOf N C j) (hi : i<N)
    (idx : a.reg 2=1+i) (old : NInv s n N C i a.mem) :
    ∃ z, Exec A X Y tape (straight numberOps) a 16 z ∧ Stable a z 21 ∧ z.reg 2=1+i ∧
      NInv s n N C (i+1) z.mem := by
  obtain ⟨_,_,_,_,_,_,_,_,_,_,_⟩ := sp
  obtain ⟨hend,hmem⟩ := blockOf_mem C hi
  have lo := (mem_Ico.mp hmem).2
  have up := (mem_blockEnds.mp hend).1
  have read : a.mem (236*n^5+i)=blockOf N C i := (old.1 _ (Or.inl (by omega))).trans (ends i hi)
  have prior : a.mem (243*n^5+i)=blockNo C i := old.2 i hi le_rfl
  have f1 : i<radix A n := by omega
  have f2 : n^4<radix A n := (Nat.pow_le_pow_right (by omega : 0<n) (show 4≤5 by decide)).trans_lt (by omega)
  have f3 : n^5<radix A n := by omega
  have f4 : 236<radix A n := by omega
  have f5 : 236*n^5<radix A n := by omega
  have f6 : 236*n^5+i<radix A n := by omega
  have f7 : blockOf N C i<radix A n := by omega
  have q := Nat.div_le_self 1 (blockOf N C i-i)
  have f8 := q.trans_lt (by omega : 1<radix A n)
  have f9 : 243<radix A n := by omega
  have f10 : 243*n^5<radix A n := by omega
  have f11 : 243*n^5+i<radix A n := by omega
  have f12 : 243*n^5+i+1<radix A n := by omega
  have f13 := (number_bound C i).trans_lt f1
  have f14 : blockNo C i+1/(blockOf N C i-i)<radix A n := by have := number_bound C i;omega
  let z := calculate A X Y tape a numberOps
  have wr (j) : z.mem j=if j=243*n^5+i+1 then blockNo C i+1/(blockOf N C i-i) else a.mem j := by
    simp (config:={decide:=true}) only [z,numberOps,calculate,Prim.eval,Data.write,Data.store,Op.eval,
      if_true,if_false,r.sq,r.base.1,r.base.2.1,idx,dec f1,show n^2*n^2=n^4 by ring,show n^4*n=n^5 by ring,
      Nat.mod_eq_of_lt f2,Nat.mod_eq_of_lt f3,Nat.mod_eq_of_lt f4,Nat.mod_eq_of_lt f5,
      Nat.mod_eq_of_lt f6,read,Nat.mod_eq_of_lt f7,minus lo.le f7,Nat.mod_eq_of_lt f8,
      Nat.mod_eq_of_lt f9,Nat.mod_eq_of_lt f10,Nat.mod_eq_of_lt f11,Nat.mod_eq_of_lt f12,
      prior,Nat.mod_eq_of_lt f13,Nat.mod_eq_of_lt f14]
  refine ⟨z,straight_exec A X Y numberOps tape a,?_,idx,?_,?_⟩
  · intro j hj
    simp only [z,numberOps,calculate,Prim.eval,Data.write,Data.store,show j≠3 by omega,
      show j≠4 by omega,show j≠5 by omega,show j≠6 by omega,show j≠7 by omega,if_false]
  · intro j hj;rw [wr,if_neg (by omega),old.1 _ hj]
  · intro j hj le
    by_cases eq : j=i+1
    · subst j;rw [wr,if_pos (by unfold numberAddr;omega),number_next C hj]
    · rw [wr,if_neg (by unfold numberAddr;omega),old.2 _ hj (by omega)]

theorem numbers_run (sp : Size n M N (radix A n)) (r : Regs n M N s)
    (ends : ∀ j<N, s.mem (localEnd n j)=blockOf N C j) (fresh : s.mem (243*n^5)=0) :
    ∃ k ≤ 19*N+3, ∃ z, Exec A X Y tape numbers s k z ∧ Stable s z 21 ∧
      Frame s z (243*n^5) (N+1) ∧ ∀ j<N, z.mem (numberAddr n j)=blockNo C j := by
  have space : 1+N<radix A n := by obtain ⟨_,_,_,_,_,_,_,_,_,_,_⟩ := sp;omega
  obtain ⟨k,hk,z,ez,sz,fz,out⟩ := each_run A X Y tape (straight numberOps) 16 r r.count
    (by decide) space (NInv s n N C) ⟨fun _ _ => rfl,fun i _ h => by
      have := number_bound C 0
      rw [show i=0 by omega,numberAddr,add_zero,fresh];omega⟩
    (fun _ hi a w ra idx old => ⟨16,le_rfl,number_step A X Y w sp ra ends hi idx old⟩)
  exact ⟨k,hk,z,ez,sz,fz,fun j hj => out _ hj hj.le⟩

end XYSort.RAM.Cut
end

-- Solutions.CutPut
section
namespace XYSort.RAM.Cut
open MS Finset Blocks
variable {n M N q : ℕ} {s z : Data} {S : Finset (Fin M)} {b : Fin M → ℕ}
structure Ptr (n q : ℕ) (s : Data) : Prop where
  base : Base n s
  ord : s.reg 22=237*n^5
  blk : s.reg 23=238*n^5
  cnt : s.reg 24=239*n^5
  elt : s.reg 25=242*n^5
  lost : s.reg 26=235*n^5+q*n^2
  good : s.reg 27=12*n^5
  bins : s.reg 28=223*n^5
  block : s.reg 29=243*n^5
  sq : s.reg 30=n^2

theorem Ptr.move (r : Ptr n q s) (h : Stable s z 21) : Ptr n q z :=
  ⟨⟨(h _ (by decide)).trans r.base.1,(h _ (by decide)).trans r.base.2.1,
    (h _ (by decide)).trans r.base.2.2⟩,(h _ (by decide)).trans r.ord,
    (h _ (by decide)).trans r.blk,(h _ (by decide)).trans r.cnt,(h _ (by decide)).trans r.elt,
    (h _ (by decide)).trans r.lost,(h _ (by decide)).trans r.good,(h _ (by decide)).trans r.bins,
    (h _ (by decide)).trans r.block,(h _ (by decide)).trans r.sq⟩

variable (A : Program) (X Y : Fin n → ℝ) (tape : ℕ → Fin (radix A n))
set_option maxHeartbeats 950000 in
theorem pointers_run (sp : Size n M N (radix A n)) (r : Regs n M N s)
    (period : s.reg 39=q) (hq : q<Hpar n) :
    ∃ z, Exec A X Y tape (straight pointers) s 14 z ∧ Stable s z 31 ∧ z.mem=s.mem ∧ Ptr n q z := by
  have qle := (Nat.mul_le_mul_right (n^2) (hq.trans_le sp.small).le).trans sp.cube
  obtain ⟨_,_,_,_,_,_,_,_,_,_,_⟩ := sp
  have f (x : ℕ) (h : x<300) : x<radix A n := by omega
  have g (x : ℕ) (h : x<300) : x*n^5<radix A n :=
    (Nat.mul_le_mul_right (n^5) h.le).trans_lt (by omega)
  have f2 : n^4<radix A n := (Nat.pow_le_pow_right (by omega : 0<n) (show 4≤5 by decide)).trans_lt (by omega)
  have f3 : n^5<radix A n := by omega
  have f4 : q*n^2<radix A n := by omega
  have f5 : 235*n^5+q*n^2<radix A n := by omega
  refine ⟨_,straight_exec A X Y pointers tape s,?_,rfl,r.base,?_,?_,?_,?_,?_,r.good,r.bins,?_,r.sq⟩
  · intro j hj
    simp only [pointers,calculate,Prim.eval,Data.write,show j≠3 by omega,show j≠4 by omega,
      show j≠22 by omega,show j≠23 by omega,show j≠24 by omega,show j≠25 by omega,
      show j≠26 by omega,show j≠29 by omega,if_false]
  all_goals
    simp (config:={decide:=true}) only [pointers,calculate,Prim.eval,Data.write,Op.eval,if_true,if_false,
      r.base.1,r.sq,r.lost,period,show n^2*n^2=n^4 by ring,show n^4*n=n^5 by ring,
      Nat.mod_eq_of_lt f2,Nat.mod_eq_of_lt f3,Nat.mod_eq_of_lt f4,Nat.mod_eq_of_lt f5,
      Nat.mod_eq_of_lt (f 237 (by decide)),Nat.mod_eq_of_lt (g 237 (by decide)),
      Nat.mod_eq_of_lt (f 238 (by decide)),Nat.mod_eq_of_lt (g 238 (by decide)),
      Nat.mod_eq_of_lt (f 239 (by decide)),Nat.mod_eq_of_lt (g 239 (by decide)),
      Nat.mod_eq_of_lt (f 242 (by decide)),Nat.mod_eq_of_lt (g 242 (by decide)),
      Nat.mod_eq_of_lt (f 243 (by decide)),Nat.mod_eq_of_lt (g 243 (by decide))]

theorem select_run (sp : Size n M N (radix A n)) (p : Ptr n q s)
    (hq : q<Hpar n) (i : Fin M) (idx : s.reg 2=1+i.val)
    (fit : s.mem (12*n^5+i.val)<radix A n) (loss : s.mem (flag n q i.val)≤1) :
    ∃ z, Exec A X Y tape (straight selectOps) s 7 z ∧ Stable s z 21 ∧ z.mem=s.mem ∧
      z.reg 2=1+i.val ∧ z.reg 3=i.val ∧
      (z.reg 4=0 ↔ s.mem (12*n^5+i.val)=0 ∧ s.mem (flag n q i.val)=0) := by
  have bd := flag_lt sp hq i.isLt
  have fi := i.isLt
  obtain ⟨_,_,_,_,_,_,_,_,_,_,_⟩ := sp
  let x := s.mem (12*n^5+i.val)
  have f0 : i.val<radix A n := by omega
  have f1 : 12*n^5+i.val<radix A n := by omega
  have f2 : flag n q i.val<radix A n := by omega
  have f3 : s.mem (flag n q i.val)<radix A n := by omega
  have le : x/x≤1 := by
    by_cases h : x=0
    · simp [h]
    · rw [Nat.div_self (by omega)]
  have f4 : x/x<radix A n := by omega
  have f5 : x/x+s.mem (flag n q i.val)<radix A n := by omega
  have eq : 235*n^5+q*n^2+i.val=flag n q i.val := Nat.add_assoc _ _ _
  refine ⟨_,straight_exec A X Y selectOps tape s,?_,rfl,idx,?_,?_⟩
  · intro j hj
    simp only [selectOps,calculate,Prim.eval,Data.write,show j≠3 by omega,show j≠4 by omega,
      show j≠5 by omega,if_false]
  · simp (config:={decide:=true}) only [selectOps,calculate,Prim.eval,Data.write,Op.eval,if_true,if_false,
      p.base.2.1,idx,dec f0]
  unfold x at f4 f5
  simp (config:={decide:=true}) only [selectOps,calculate,Prim.eval,Data.write,Op.eval,if_true,
    if_false,p.base.2.1,idx,p.good,p.lost,eq,dec f0,Nat.mod_eq_of_lt f1,Nat.mod_eq_of_lt fit,
    Nat.mod_eq_of_lt f2,Nat.mod_eq_of_lt f3,Nat.mod_eq_of_lt f4,Nat.mod_eq_of_lt f5]
  change x/x+_=0 ↔ x=0 ∧ _
  by_cases h : x=0
  · simp [h]
  · rw [Nat.div_self (by omega)];omega

set_option maxHeartbeats 950000 in
theorem add_run (sp : Size n M N (radix A n)) (p : Ptr n q s)
    (i : Fin M) (idx : s.reg 2=1+i.val) (r3 : s.reg 3=i.val)
    {x j t : ℕ} (ht : t<N) (hx : x≤N) (hj : j<M)
    (read : s.mem (223*n^5+i.val)=t) (label : s.mem (numberAddr n t)=x) (count : s.mem (cnt n x)=j) :
    ∃ z, Exec A X Y tape (straight addOps) s 16 z ∧ Stable s z 21 ∧ z.reg 2=1+i.val ∧
      z.mem=appended s.mem n i.val x j := by
  have hi := i.isLt
  have h := elt_space sp hx hj
  unfold elt at h
  unfold numberAddr at label
  unfold cnt at count
  obtain ⟨_,_,_,_,_,_,_,_,_,_,_⟩ := sp
  have f1 : 223*n^5+i.val<radix A n := by omega
  have f2 : t<radix A n := by omega
  have f3 : 243*n^5+t<radix A n := by omega
  have f4 : x<radix A n := by omega
  have f5 : 239*n^5+x<radix A n := by omega
  have f6 : j<radix A n := by omega
  have f7 : x*n^2<radix A n := by omega
  have f8 : x*n^2+j<radix A n := by omega
  have f9 : 242*n^5+(x*n^2+j)<radix A n := by omega
  have f10 : 238*n^5+i.val<radix A n := by omega
  have f11 : 237*n^5+i.val<radix A n := by omega
  have f12 : j+1<radix A n := by omega
  refine ⟨_,straight_exec A X Y addOps tape s,?_,idx,?_⟩
  · intro k hk
    simp only [addOps,calculate,Prim.eval,Data.write,Data.store,show k≠4 by omega,show k≠5 by omega,
      show k≠6 by omega,show k≠7 by omega,show k≠8 by omega,show k≠10 by omega,show k≠11 by omega,
      show k≠12 by omega,if_false]
  funext k
  simp (config:={decide:=true}) only [addOps,calculate,Prim.eval,Data.write,Data.store,Op.eval,
    if_true,if_false,p.base.2.1,r3,p.bins,p.block,p.ord,p.blk,p.cnt,p.elt,p.sq,
    read,label,count,Nat.mod_eq_of_lt f1,Nat.mod_eq_of_lt f2,Nat.mod_eq_of_lt f3,Nat.mod_eq_of_lt f4,
    Nat.mod_eq_of_lt f5,Nat.mod_eq_of_lt f6,Nat.mod_eq_of_lt f7,Nat.mod_eq_of_lt f8,
    Nat.mod_eq_of_lt f9,Nat.mod_eq_of_lt f10,Nat.mod_eq_of_lt f11,Nat.mod_eq_of_lt f12,
    appended,ord,blk,cnt,elt]
  rfl

end XYSort.RAM.Cut
end

-- Solutions.CutScatter
section
namespace XYSort.RAM.Cut
open MS Finset Blocks
variable {n M N q : ℕ} {s a : Data} {good lost : Finset (Fin M)} {bin : Fin M → ℕ}
  {C : Finset ℕ}
structure PackInput (s : Data) (n N R q : ℕ) (good lost : Finset (Fin M)) (bin : Fin M → ℕ)
    (C : Finset ℕ) : Prop where
  rows : RowInput n N R good bin s
  marks : ∀ i : Fin M, s.mem (flag n q i.val)=if i∈lost then 1 else 0
  ids : ∀ j<N, s.mem (numberAddr n j)=blockNo C j

theorem PackInput.bound {R : ℕ} (h : PackInput s n N R q good lost bin C) :
    ∀ i∈good \ lost, (blockNo C ∘ bin) i < N :=
  fun i hi => (number_bound C _).trans_lt (h.rows.bound i (mem_sdiff.mp hi).1)

variable (A : Program) (X Y : Fin n → ℝ) (tape : ℕ → Fin (radix A n))
set_option maxHeartbeats 1000000 in
theorem push_run (sp : Size n M N (radix A n)) (p : Ptr n q a) (hq : q<Hpar n)
    (input : PackInput s n N (radix A n) q good lost bin C)
    (i : Fin M) (idx : a.reg 2=1+i.val)
    (old : Packed s n N (good \ lost) (blockNo C ∘ bin) i.val a.mem) :
    ∃ t ≤ 24, ∃ z, Exec A X Y tape push a t z ∧ Stable a z 21 ∧ z.reg 2=1+i.val ∧
      Packed s n N (good \ lost) (blockNo C ∘ bin) (i.val+1) z.mem := by
  have hi := i.isLt.trans_le sp.hm
  have mid := sp.mid
  have st : a.mem (12*n^5+i.val)=s.mem (12*n^5+i.val) := old.frame _ (by omega)
  have fl := (old.frame (flag n q i.val) (Or.inl (by have := flag_lt sp hq i.isLt;omega))).trans (input.marks i)
  have hf : a.mem (flag n q i.val)≤1 := by rw [fl];split <;> omega
  obtain ⟨v,ev,sv,mv,vi,v3,test⟩ := select_run A X Y tape sp p hq i idx (st.trans_lt (input.rows.fits _)) hf
  have hit : v.reg 4=0 ↔ i∈good \ lost := by
    rw [test,st,input.rows.status,fl,mem_sdiff]
    by_cases d : i∈lost <;> simp [d]
  have vz := (sv 9 (by decide)).trans p.base.2.2
  by_cases h : i∈good \ lost
  · have zero := hit.mpr h
    have ok := (mem_sdiff.mp h).1
    have lt := input.rows.bound i ok
    have label := (input.bound i h).le
    let b := blockNo C ∘ bin
    have hv : Packed s n N (good \ lost) b i.val v.mem := by rw [mv];exact old
    have read := (hv.frame (223*n^5+i.val) (Or.inl (by omega))).trans (input.rows.bins i ok)
    have num : v.mem (numberAddr n (bin i))=b i :=
      (hv.frame _ (Or.inr (by unfold numberAddr;omega))).trans (input.ids _ lt)
    have jlt := before_strict (S:=group (good \ lost) b (b i)) (mem_filter.mpr ⟨h,rfl⟩)
    obtain ⟨z,ez,sz,zi,mz⟩ := add_run A X Y (dropTape (dropTape tape 7) 1) sp (p.move sv)
      i vi v3 lt label jlt read num (hv.card _ label)
    refine ⟨24,by decide,z,.seq ev (.ifTrue (by omega) ez),fun j hj =>
      (sz _ hj).trans (sv _ hj),zi,?_⟩
    rw [mz]
    exact hv.add sp h (fun j hj => (input.bound j hj).le)
  · have ne := mt hit.mp h
    exact ⟨9,by decide,v,.seq ev (.ifFalse (by omega) .skip),sv,vi,by rw [mv];exact old.skip h⟩

theorem pack_run (sp : Size n M N (radix A n)) (r : Regs n M N s)
    (period : s.reg 39=q) (hq : q<Hpar n)
    (input : PackInput s n N (radix A n) q good lost bin C)
    (fresh : ∀ x, 237*n^5 ≤ x → x<240*n^5 → s.mem x=0) :
    ∃ t ≤ 27*M+17, ∃ z, Exec A X Y tape pack s t z ∧ Stable s z 31 ∧
      Packed s n N (good \ lost) (blockNo C ∘ bin) M z.mem := by
  obtain ⟨v,ev,sv,mv,p⟩ := pointers_run A X Y tape sp r period hq
  have space : 1+M<radix A n := by obtain ⟨_,_,_,_,_,_,_,_,_,_,_⟩ := sp;omega
  obtain ⟨t,ht,z,ez,sz,post⟩ := each_stable A X Y (dropTape tape 14) push 24 p.base
    ((sv 34 (by decide)).trans r.rows) (by decide) space
    (Packed s n N (good \ lost) (blockNo C ∘ bin)) (by rw [mv];exact Packed.initial sp fresh)
    (fun i hi a w ha idx => push_run A X Y w sp (p.move ha) hq input ⟨i,hi⟩ idx)
  exact ⟨14+t,by omega,z,.seq ev ez,fun j hj => (sz _ (by omega)).trans (sv _ hj),post⟩

end XYSort.RAM.Cut
end

-- Solutions.CutPart
section
namespace XYSort.RAM.Cut
open MS Finset Blocks
variable {n M N : ℕ} {s z : Data} {S : Finset (Fin M)} {b : Fin M → ℕ}
def activeID (N : ℕ) (S : Finset (Fin M)) (b : Fin M → ℕ)
    (i : Fin (active N S b).card) := (active N S b).orderEmbOfFin rfl i

theorem partition_at (h : ∀ i∈S, b i<N)
    (length : z.reg 38=(active N S b).card)
    (id : ∀ x∈active N S b, z.mem (aid n (before (active N S b) x.val))=x.val)
    (inverse : ∀ x∈active N S b, z.mem (invID n x.val)=before (active N S b) x.val+1)
    (rows : ∀ x∈active N S b, z.mem (rowsAt n (before (active N S b) x.val))=(group S b x.val).card)
    (pack : Packed s n N S b M z.mem) :
    PartitionAt z n (partition h) := by
  let A := active N S b
  have hm (i) := A.orderEmbOfFin_mem rfl i
  have hi (i) : before A (A.orderEmbOfFin rfl i).val=i.val := Bins.rank_index A i
  have step (i) (j : Fin ((partition h).m i)) :
      before (group S b ((partition h).id i)) ((partition h).row i j).val = j.val :=
    Bins.rank_index (group S b ((partition h).id i)) j
  refine ⟨length,?_,?_,?_,?_,?_,?_,?_⟩
  · intro i; have e := id _ (hm i);rw [hi] at e;exact e
  · intro i; have e := inverse _ (hm i);rw [hi] at e;exact e
  · intro i; have e := rows _ (hm i);rw [hi] at e;exact e
  · intro i j
    have e := pack.rows _ ((partition h).mem i j) ((partition h).row i j).isLt
    rw [(partition h).label,step] at e;exact e
  · intro i j
    rw [pack.ids,if_pos ⟨((partition h).row i j).isLt,(partition h).mem i j⟩,(partition h).label]
  · intro i j
    rw [pack.ords,if_pos ⟨((partition h).row i j).isLt,(partition h).mem i j⟩,(partition h).label,step]
  · intro t ht;rw [pack.ords,if_neg (fun e => ht e.2)]

end XYSort.RAM.Cut
end

-- Solutions.ColPermute
section
namespace XYSort.Family
open Finset
variable {M n : ℕ} {P Q : Fin M → IndexPair n}
def unshuffle (D : Family M) (e : D.Order) (x : (D.shuffle e).Assignment) : D.Assignment :=
  fun i j => x i ((e i).symm j)

theorem errors_shuffle (D : Family M) (e : D.Order) (x : (D.shuffle e).Assignment) (i : Fin D.ℓ) :
    (D.shuffle e).errors x i=D.errors (D.unshuffle e x) i := by
  unfold errors violations
  apply filter_congr
  intro j hj
  change (∑ k, D.mat i j (e i k)*(x i k:ℝ)) < (1:ℝ) ↔
    (∑ k, D.mat i j k*(x i ((e i).symm k):ℝ)) < 1
  rw [← Equiv.sum_comp (e i) (fun k => D.mat i j k*(x i ((e i).symm k):ℝ))]
  simp only [Equiv.symm_apply_apply]

theorem meets_shuffle (D : Family M) (e : D.Order) (x : (D.shuffle e).Assignment) (y : D.Tape n) :
    (D.shuffle e).meets n x y ↔ D.meets n (D.unshuffle e x) y := by
  constructor <;> intro h i <;> have g := h i
  · rw [D.errors_shuffle] at g;exact g
  · rw [D.errors_shuffle];exact g

theorem Reduces.shuffle {D : Family M} (red : D.Reduces P Q) (e : D.Order) :
    (D.shuffle e).Reduces P Q := by
  refine ⟨red.number,red.size,red.positive,red.colpos,?_,?_⟩
  · intro i
    obtain ⟨x,hx⟩ := red.feasible i
    exact ⟨fun j => x (e i j),fun j => (hx j).trans_eq
      (Equiv.sum_comp (e i) (fun k => D.mat i j k*x k)).symm⟩
  · intro x
    obtain ⟨A,B,nonneg,inj,h,loss⟩ := red.reconstruct (D.unshuffle e x)
    refine ⟨A,B,nonneg,inj,fun i j hj => h i j (by rw [D.errors_shuffle] at hj;exact hj),?_⟩
    simpa only [D.errors_shuffle] using loss

end XYSort.Family
end

-- Solutions.CutActive
section
namespace XYSort.RAM.Cut
open MS Finset Blocks
variable {n M N j : ℕ} {s a z : Data} {S : Finset (Fin M)} {b : Fin M → ℕ}
def ActKeep (s z : Data) (m : ℕ) := ∀ j, (j<2 ∨ j=9 ∨ m<j) → j≠38 → z.reg j=s.reg j

def ActFrame (n : ℕ) (s z : Data) :=
  ∀ j, (j<200*n^5 ∨ 200*n^5+n^2≤j) → (j<240*n^5 ∨ 242*n^5≤j) → z.mem j=s.mem j

structure Recording (s : Data) (n N : ℕ) (S : Finset (Fin M)) (b : Fin M → ℕ)
    (k : ℕ) (z : Data) : Prop where
  keep : ActKeep s z 25
  frame : ActFrame n s z
  cnt : z.reg 22=239*n^5
  aid : z.reg 23=240*n^5
  inv : z.reg 24=241*n^5
  rows : z.reg 25=200*n^5
  card : z.reg 38=before (active N S b) k
  words : ∀ i∈active N S b, i.val<k →
    let j := before (active N S b) i.val
    z.mem (Cut.aid n j)=i.val ∧ z.mem (invID n i.val)=j+1 ∧ z.mem (rowsAt n j)=(group S b i.val).card

theorem Recording.move (h : Recording s n N S b j a) (same : a.mem=z.mem)
    (keep : Stable a z 21) : Recording s n N S b j z :=
  ⟨fun i hi ne => (keep _ (by omega)).trans (h.keep _ hi ne),
    fun i hi lt => (congrFun same.symm _).trans (h.frame _ hi lt),
    (keep _ (by decide)).trans h.cnt,(keep _ (by decide)).trans h.aid,
    (keep _ (by decide)).trans h.inv,(keep _ (by decide)).trans h.rows,(keep _ (by decide)).trans h.card,
    fun i hi lt => by rw [←same]; exact h.words i hi lt⟩

theorem Recording.skip {i : Fin N} (h : Recording s n N S b i.val a) (bad : i∉active N S b) :
    Recording s n N S b (i.val+1) a := by
  refine ⟨h.keep,h.frame,h.cnt,h.aid,h.inv,h.rows,?_,fun x hx lt => h.words _ hx ?_⟩
  · rw [before_succ,if_neg bad,add_zero,h.card]
  · have ne : x.val≠i.val := fun e => bad (Fin.ext e ▸ hx)
    omega

variable (A : Program) (X Y : Fin n → ℝ) (tape : ℕ → Fin (radix A n))
set_option maxHeartbeats 950000 in
theorem act_init (sp : Size n M N (radix A n)) (base : Base n s) (b : Fin M → ℕ)
    (S : Finset (Fin M)) :
    ∃ z, Exec A X Y tape (straight actInit) s 13 z ∧ z.reg 2=1 ∧ Recording s n N S b 0 z := by
  obtain ⟨_,_,_,_,_,_,_,_,_,_,_⟩ := sp
  have f (x : ℕ) (h : x<300) : x<radix A n := by omega
  have g (x : ℕ) (h : x<300) : x*n^5<radix A n :=
    (Nat.mul_le_mul_right (n^5) h.le).trans_lt (by omega)
  have f1 : n^2<radix A n := by omega
  have f2 : n^4<radix A n := (Nat.pow_le_pow_right (by omega : 0<n) (show 4≤5 by decide)).trans_lt (by omega)
  have f3 : n^5<radix A n := by omega
  refine ⟨_,straight_exec A X Y actInit tape s,Nat.mod_eq_of_lt (by omega),?_,fun _ _ _ => rfl,
    ?_,?_,?_,?_,(Nat.zero_mod _).trans (before_zero _).symm,fun _ _ h => False.elim (by omega)⟩
  · intro i hi ne
    simp only [actInit,calculate,Prim.eval,Data.write,ne,show i≠2 by omega,show i≠3 by omega,
      show i≠22 by omega,show i≠23 by omega,show i≠24 by omega,show i≠25 by omega,if_false]
  all_goals
    simp (config:={decide:=true}) only [actInit,calculate,Prim.eval,Data.write,Op.eval,if_true,if_false,
      base.1,←sq,show (n^2)^2=n^4 by ring,show n^4*n=n^5 by ring,Nat.mod_eq_of_lt f1,
      Nat.mod_eq_of_lt f2,Nat.mod_eq_of_lt f3,Nat.mod_eq_of_lt (f 239 (by decide)),
      Nat.mod_eq_of_lt (g 239 (by decide)),Nat.mod_eq_of_lt (f 240 (by decide)),
      Nat.mod_eq_of_lt (g 240 (by decide)),Nat.mod_eq_of_lt (f 241 (by decide)),
      Nat.mod_eq_of_lt (g 241 (by decide)),Nat.mod_eq_of_lt (f 200 (by decide)),
      Nat.mod_eq_of_lt (g 200 (by decide))]

set_option maxHeartbeats 1300000 in
theorem act_write (sp : Size n M N (radix A n)) (base : Base n s)
    (i : Fin N) (good : i∈active N S b) (old : Recording s n N S b i.val a)
    (idx : a.reg 2=1+i.val) (r3 : a.reg 3=i.val) (r4 : a.reg 4=(group S b i.val).card) :
    ∃ z, Exec A X Y tape (straight actWrite) a 7 z ∧ z.reg 2=1+i.val ∧ Recording s n N S b (i.val+1) z := by
  let j := before (active N S b) i.val
  have bound : j<N := before_strict good
  have hi := i.isLt
  obtain ⟨_,_,_,_,_,_,_,_,_,_,_⟩ := sp
  have f1 : 240*n^5+j<radix A n := by omega
  have f2 : 241*n^5+i.val<radix A n := by omega
  have f3 : 200*n^5+j<radix A n := by omega
  have f4 : j+1<radix A n := by omega
  have one := (old.keep 1 (by decide) (by decide)).trans base.2.1
  have card : a.reg 38=j := old.card
  let z := calculate A X Y tape a actWrite
  have wr (x) : z.mem x =
      if x=200*n^5+j then (group S b i.val).card else
      if x=241*n^5+i.val then j+1 else if x=240*n^5+j then i.val else a.mem x := by
    simp (config:={decide:=true}) only [z,actWrite,calculate,Prim.eval,Data.write,Data.store,Op.eval,
      if_true,if_false,old.aid,old.inv,old.rows,card,r3,r4,one,Nat.mod_eq_of_lt f1,
      Nat.mod_eq_of_lt f2,Nat.mod_eq_of_lt f3,Nat.mod_eq_of_lt f4]
  refine ⟨z,straight_exec A X Y actWrite tape a,idx,?_,?_,old.cnt,old.aid,old.inv,old.rows,?_,?_⟩
  · intro k hk ne
    simp only [z,actWrite,calculate,Prim.eval,Data.write,Data.store,ne,show k≠5 by omega,
      show k≠6 by omega,show k≠7 by omega,if_false]
    exact old.keep k hk ne
  · intro x h1 h2
    rw [wr,if_neg (by omega),if_neg (by omega),if_neg (by omega),old.frame _ h1 h2]
  · change (a.reg 38+a.reg 1)%radix A n=_
    rw [one,card,Nat.mod_eq_of_lt f4,before_succ,if_pos good]
  · intro x hx lt
    dsimp only [aid,invID,rowsAt]
    by_cases eq : x=i
    · subst x
      change z.mem (240*n^5+j)=_ ∧ z.mem (241*n^5+i.val)=j+1 ∧ z.mem (200*n^5+j)=_
      rw [wr,if_neg (by omega),if_neg (by omega),if_pos rfl,
        wr,if_neg (by omega),if_pos rfl,wr,if_pos rfl]
      exact ⟨rfl,rfl,rfl⟩
    · have ne : x.val≠i.val := mt Fin.ext eq
      have small : x.val < i.val := by omega
      have less : before (active N S b) x.val<j := Bins.rank_strict hx (Fin.lt_def.mpr small)
      rw [wr,if_neg (by omega),if_neg (by omega),if_neg (by omega),
        wr,if_neg (by omega),if_neg (by omega),if_neg (by omega),
        wr,if_neg (by omega),if_neg (by omega),if_neg (by omega)]
      exact old.words _ hx small

end XYSort.RAM.Cut
end

-- Solutions.CutRecord
section
namespace XYSort.RAM.Cut
open MS Finset Blocks
variable {n M N : ℕ} {s a z y : Data} {S : Finset (Fin M)} {b : Fin M → ℕ}
theorem Packed.move {R : ℕ} (sp : Size n M N R)
    (p : Packed y n N S b M s.mem) (frame : ActFrame n s z) :
    Packed z n N S b M z.mem := by
  obtain ⟨_,_,_,_,_,_,_,_,_,_,_⟩ := sp
  refine ⟨fun _ _ => rfl,fun i => (frame _ (by unfold ord;omega) (by unfold ord;omega)).trans (p.ords i),
    fun i => (frame _ (by unfold blk;omega) (by unfold blk;omega)).trans (p.ids i),
    fun j hj => (frame _ (by unfold cnt;omega) (by unfold cnt;omega)).trans (p.card _ hj),?_⟩
  intro i hi lt
  unfold elt
  rw [frame _ (by omega) (by omega)]
  exact p.rows _ hi lt

variable (A : Program) (X Y : Fin n → ℝ) (tape : ℕ → Fin (radix A n))
set_option maxHeartbeats 800000 in
theorem act_step (sp : Size n M N (radix A n)) (base : Base n s)
    (p : Packed y n N S b M s.mem) (i : Fin N) (idx : a.reg 2=1+i.val)
    (old : Recording s n N S b i.val a) :
    ∃ t ≤ 12, ∃ z, Exec A X Y tape actOp a t z ∧ z.reg 2=1+i.val ∧ Recording s n N S b (i.val+1) z := by
  have hi := i.isLt
  have keep := sp
  obtain ⟨_,_,_,_,_,_,_,_,_,_,_⟩ := sp
  have f1 : i.val<radix A n := by omega
  have f2 : 239*n^5+i.val<radix A n := by omega
  have f3 : (group S b i.val).card<radix A n :=
    ((card_le_univ _).trans_eq (Fintype.card_fin _)).trans_lt (by omega)
  have cnt' : a.mem (239*n^5+i.val)=(group S b i.val).card :=
    (old.frame _ (by omega) (by omega)).trans ((p.card _ hi.le).trans (before_full _))
  let v := calculate A X Y tape a actRead
  have ev : Exec A X Y tape (straight actRead) a 3 v := straight_exec A X Y _ tape _
  have sv : Stable a v 21 := by
    intro j hj
    simp only [v,actRead,calculate,Prim.eval,Data.write,show j≠3 by omega,show j≠4 by omega,if_false]
  have one := (old.keep 1 (by decide) (by decide)).trans base.2.1
  have reg : v.reg 3=i.val ∧ v.reg 4=(group S b i.val).card := by
    simp (config:={decide:=true}) only [v,actRead,calculate,Prim.eval,Data.write,Op.eval,if_true,
      if_false,one,old.cnt,idx,dec f1,Nat.mod_eq_of_lt f2,cnt',Nat.mod_eq_of_lt f3,and_self]
  have vz : v.reg 9=0 := (old.keep 9 (by decide) (by decide)).trans base.2.2
  have hv : Recording s n N S b i.val v := old.move rfl sv
  by_cases act : i∈active N S b
  · have pos := (mem_filter.mp act).2
    obtain ⟨z,ez,zi,hz⟩ := act_write A X Y (dropTape (dropTape tape 3) 1)
      keep base i act hv idx reg.1 reg.2
    exact ⟨12,by decide,z,.seq ev (.ifFalse (by omega) ez),zi,hz⟩
  · have off : ¬ 0<(group S b i.val).card := fun h => act (mem_filter.mpr ⟨mem_univ _,h⟩)
    exact ⟨4,by decide,v,.seq ev (.ifTrue (by omega) .skip),idx,hv.skip act⟩

set_option maxHeartbeats 1100000 in
theorem act_run (sp : Size n M N (radix A n)) (base : Base n s)
    (count : s.reg 36=N) (p : Packed y n N S b M s.mem) (bounds : ∀ i∈S, b i<N) :
    ∃ t ≤ 15*N+15, ∃ z, Exec A X Y tape act s t z ∧ ActKeep s z 25 ∧ ActFrame n s z ∧
      PartitionAt z n (partition bounds) := by
  have space : 1+N<radix A n := by obtain ⟨_,_,_,_,_,_,_,_,_,_,_⟩ := sp;omega
  obtain ⟨v,ev,vi,hv⟩ := act_init A X Y tape sp base b S
  let I := Recording s n N S b
  have body (i : ℕ) (hi : i<N) (a : Data) (w : ℕ → Fin (radix A n)) (idx : a.reg 2=1+i)
      (_ : a.reg 36=1+N-1) (_ : a.reg 1=1) (old : I i a) :
      ∃ k z, Exec A X Y w actOp a k z ∧ 0≤k ∧ k≤12 ∧ z.reg 2=1+i ∧ z.reg 36=1+N-1 ∧
        z.reg 1=1 ∧ I (i+1) (z.write (radix A n) 2 (1+i+1)) := by
    obtain ⟨k,hk,z,ez,zi,hz⟩ := act_step A X Y w sp base p ⟨i,hi⟩ idx old
    exact ⟨k,z,ez,Nat.zero_le _,hk,zi,by rw [hz.keep _ (by decide) (by decide),count];omega,
      (hz.keep _ (by decide) (by decide)).trans base.2.1,hz.move rfl (fun _ _ => if_neg (by omega))⟩
  obtain ⟨k,z,ez,_,hk,_,_,_,done⟩ :=
    exec_range_bounds (cur:=2) (last:=36) (one:=1) (base:=1) (m:=N)
      A X Y (dropTape tape 13) v actOp I (fun _ => 0) (fun _ => 12) (by decide) (by decide)
      (by omega) space vi (by rw [hv.keep _ (by decide) (by decide),count];omega)
      ((hv.keep _ (by decide) (by decide)).trans base.2.1) hv body
  rw [rangeCost_const] at hk
  exact ⟨13+k,by omega,z,.seq ev ez,done.keep,done.frame,partition_at bounds
    (done.card.trans (before_full _)) (fun x hx => (done.words x hx x.isLt).1)
    (fun x hx => (done.words x hx x.isLt).2.1) (fun x hx => (done.words x hx x.isLt).2.2)
    (Packed.move sp p done.frame)⟩

end XYSort.RAM.Cut
end

-- Solutions.CutArrange
section
namespace XYSort.RAM.Cut
open MS Finset Blocks
variable {n M : ℕ} {s : Data} {good : Finset (Fin M)} {G : Type} {B : Plan M G}
def RowFrame (n : ℕ) (s z : Data) :=
  ∀ j, (j<200*n^5 ∨ 200*n^5+n^2≤j) → (j<236*n^5 ∨ 244*n^5≤j) → z.mem j=s.mem j

structure Arranged (n : ℕ) (s : Data) (B : Plan M G) (good : Finset (Fin M)) : Prop where
  ends : ∀ i<B.N, s.mem (localEnd n i)=blockOf B.N (B.cuts (Hpar n)) i
  ids : ∀ i<B.N, s.mem (numberAddr n i)=blockNo (B.cuts (Hpar n)) i
  parts : ∃ k, ∃ D : RowPartition (B.kept n (Hpar n) good) (B.block (Hpar n)) k,
    PartitionAt s n D ∧ ∀ i, D.id i<B.N

end XYSort.RAM.Cut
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

-- Solutions.ColKeys
section
namespace XYSort.RAM.Cut
open MS Finset Blocks
open scoped Classical
namespace Events
variable {M m N n R : ℕ}
abbrev Id (m : ℕ) := Fin (m*2501)

def flat (x : Key m) : Id m := ⟨x.1.val*2501+x.2.val, by omega⟩

def split (i : Id m) : Key m :=
  (⟨i.val/2501, (Nat.div_lt_iff_lt_mul (by decide)).mpr i.isLt⟩,
   ⟨i.val%2501,Nat.mod_lt _ (by decide)⟩)

theorem split_flat (x : Key m) : split (flat x)=x := by
  ext <;> simp only [split,flat] <;> omega

def localCount (n i : ℕ) := 245*n^5+i

theorem seen_inj (n : ℕ) : Function.Injective (seen (m:=m) n) := by
  intro x y eq
  unfold seen Bins.record Bins.stride digitRounds at eq
  ext <;> omega

theorem range (sp : Size n M N R) (hn : 2502≤n) (hm : m≤n^2) (x : Key m) :
    214*n^5 ≤ Bins.record n x.1.val ∧ Bins.record n x.1.val+(x.2.val+1)<215*n^5 := by
  have b := (Nat.mul_le_mul hn hm).trans sp.cube
  unfold Bins.record Bins.stride digitRounds
  constructor <;> omega

theorem seen_range (sp : Size n M N R) (hn : 2502≤n) (hm : m≤n^2) (x : Key m) :
    244*n^5 ≤ seen n x ∧ seen n x < 245*n^5 := by
  have := range sp hn hm x
  unfold seen
  omega

variable (E : Events M m N)
def target (x : Key m) := if x.2.val=0 then x.1 else E.cell x.1 (x.2.val-1)

def key (i : Id m) : Key m := (E.target (split i),(split i).2)

def fire (i : Id m) : Prop := (split i).2.val≠0 ∨ E.time (split i).1 ∈ E.pivot

def loc (x : Key m) := E.bin x.1

def group (x : Key m) := E.block (E.loc x)

noncomputable def stage (k : ℕ) : Finset (Key m) :=
  (univ.filter fun i : Id m => i.val < k ∧ E.fire i).image E.key

theorem at_bin (i : Id m) : E.loc (E.key i)=E.bin (split i).1 := by
  simp only [key,loc,target]
  split
  · rfl
  · apply E.same;unfold digitRounds;omega

theorem stage_mem (k : ℕ) (x : Key m) :
    x∈E.stage k ↔ ∃ i : Id m, i.val<k ∧ E.fire i ∧ E.key i=x := by
  simp [stage,and_assoc]

theorem complete (x : Key m) :
    x∈E.stage (m*2501) ↔ ∃ i : Key m, (i.2.val≠0 ∨ E.time i.1∈E.pivot) ∧
      (E.target i,i.2)=x := by
  rw [E.stage_mem]
  constructor
  · rintro ⟨i,-,p,q⟩
    exact ⟨split i,p,q⟩
  · rintro ⟨i,p,q⟩
    refine ⟨flat i,(flat i).isLt,?_,?_⟩
    · simpa only [fire,split_flat] using p
    · simpa only [key,split_flat] using q

theorem step (i : Id m) :
    E.stage (i.val+1) = if E.fire i then insert (E.key i) (E.stage i.val) else E.stage i.val := by
  ext x
  rw [E.stage_mem]
  by_cases h : E.fire i
  · rw [if_pos h,mem_insert,E.stage_mem]
    constructor
    · rintro ⟨j,hj,f,e⟩
      by_cases g : j=i
      · subst j;exact .inl e.symm
      · exact .inr ⟨j,by have := mt Fin.ext g;omega,f,e⟩
    · rintro (rfl|⟨j,hj,f,e⟩)
      · exact ⟨i,by omega,h,rfl⟩
      · exact ⟨j,by omega,f,e⟩
  · rw [if_neg h,E.stage_mem]
    constructor
    · rintro ⟨j,hj,f,e⟩
      have g : j.val≠i.val := fun eq => h (Fin.ext eq ▸ f)
      exact ⟨j,by omega,f,e⟩
    · rintro ⟨j,hj,f,e⟩;exact ⟨j,by omega,f,e⟩

theorem bound (S : Finset (Key m)) : S.card ≤ m*2501 := by
  simpa [Key] using card_le_univ S

theorem zero : E.stage 0=∅ := by simp [stage]

end Events
end XYSort.RAM.Cut
end

-- Solutions.ColState
section
namespace XYSort.RAM.Cut.Events
open MS Finset Blocks
open scoped Classical
variable {M m N n R : ℕ} {s : Data} {a : ℕ → ℕ} {E : Events M m N}
  {S : Finset (Key m)}
def count (S : Finset (Key m)) (f : Key m → ℕ) (b : ℕ) := (S.filter fun x => f x=b).card

structure Stored (s : Data) (n : ℕ) (E : Events M m N) (S : Finset (Key m))
    (a : ℕ → ℕ) : Prop where
  frame : ∀ j, j<244*n^5 ∨ 247*n^5≤j → a j=s.mem j
  localSize : ∀ b<N, a (localCount n b)=count S E.loc b
  size : ∀ b<N, a (blockCount n b)=count S E.group b
  absent : ∀ x∉S, a (seen n x)=0
  rank : ∀ x∈S, 0<a (seen n x) ∧ a (seen n x)≤count S E.group (E.group x)
  inj : ∀ x∈S, ∀ y∈S, E.group x=E.group y → a (seen n x)=a (seen n y) → x=y

def update (a : ℕ → ℕ) (n : ℕ) (x : Key m) (b g u v : ℕ) (j : ℕ) :=
  if j=seen n x then v+1 else if j=blockCount n g then v+1 else
    if j=localCount n b then u+1 else a j

theorem Stored.initial (sp : Size n M N R) (hn : 2502≤n) (hm : m≤n^2)
    (fresh : ∀ j, 244*n^5≤j → j<247*n^5 → s.mem j=0) :
    Stored s n E (E.stage 0) s.mem := by
  have := sp.hb
  have : 2*n^2≤n^5 := sp.mid
  rw [E.zero]
  refine ⟨fun _ _ => rfl,fun b hb => ?_,fun b hb => ?_,fun x hx => ?_,by simp,by simp⟩
  · rw [fresh _ (by unfold localCount;omega) (by unfold localCount;omega)]
    simp [count]
  · rw [fresh _ (by unfold blockCount;omega) (by unfold blockCount;omega)]
    simp [count]
  · have := seen_range sp hn hm x
    rw [fresh _ (by omega) (by omega)]

theorem count_insert {x : Key m} (h : x∉S) (f : Key m → ℕ) (i : ℕ) :
    count (insert x S) f i = if i=f x then count S f i+1 else count S f i := by
  unfold count
  rw [filter_insert]
  by_cases he : i=f x
  · rw [if_pos he,if_pos he.symm,card_insert_of_notMem (fun e => h (mem_filter.mp e).1)]
  · rw [if_neg he,if_neg (Ne.symm he)]

set_option maxHeartbeats 1000000 in
theorem Stored.extend (sp : Size n M N R) (hn : 2502≤n) (hm : m≤n^2)
    (old : Stored s n E S a) {x : Key m} (h : x∉S) :
    Stored s n E (insert x S)
      (update a n x (E.loc x) (E.group x) (count S E.loc (E.loc x)) (count S E.group (E.group x))) := by
  have bn : E.loc x<N := E.valid x.1
  have gn : E.group x<N := (E.low _).trans_lt bn
  have := sp.hb
  have mid := sp.mid
  have xr := seen_range sp hn hm x
  let m' := update a n x (E.loc x) (E.group x) (count S E.loc (E.loc x)) (count S E.group (E.group x))
  have prev (y : Key m) (hy : y≠x) : m' (seen n y)=a (seen n y) := by
    have yr := seen_range sp hn hm y
    have ne : seen n y ≠ seen n x := fun e => hy (seen_inj n e)
    unfold m' update localCount blockCount
    rw [if_neg ne,if_neg (by omega),if_neg (by omega)]
  have cur : m' (seen n x)=count S E.group (E.group x)+1 := by simp [m',update]
  have gt (y : Key m) (hy : y∈S) (eq : E.group y=E.group x) : m' (seen n y)<m' (seen n x) := by
    rw [cur,prev _ (fun e => h (e ▸ hy)),←eq]
    exact Nat.lt_succ_of_le (old.rank _ hy).2
  change Stored s n E (insert x S) m'
  refine ⟨?_,?_,?_,?_,?_,?_⟩
  · intro j hj;unfold m' update localCount blockCount
    rw [if_neg (by omega),if_neg (by omega),if_neg (by omega),old.frame _ hj]
  · intro i hi
    rw [count_insert h]
    unfold m' update
    rw [if_neg (by unfold localCount;omega),if_neg (by unfold localCount blockCount;omega),
      old.localSize _ hi]
    by_cases eq : i=E.loc x
    · subst i;simp
    · rw [if_neg eq,if_neg (by unfold localCount;omega)]
  · intro i hi
    rw [count_insert h]
    unfold m' update
    rw [if_neg (by unfold blockCount;omega),if_neg (show blockCount n i≠localCount n (E.loc x) by unfold blockCount localCount;omega),
      old.size _ hi]
    by_cases eq : i=E.group x
    · subst i;simp
    · rw [if_neg eq,if_neg (by unfold blockCount;omega)]
  · intro y hy
    have e := not_or.mp (mt mem_insert.mpr hy)
    exact (prev y e.1).trans (old.absent y e.2)
  · intro y hy
    rw [count_insert h]
    rcases mem_insert.mp hy with rfl|hp
    · rw [cur,if_pos rfl];omega
    · rw [prev _ (fun e => h (e ▸ hp))]
      have := old.rank _ hp
      split <;> omega
  · intro y hy z hz eq same
    rcases mem_insert.mp hy with rfl|hp <;> rcases mem_insert.mp hz with rfl|hq
    · rfl
    · exact False.elim ((gt _ hq eq.symm).ne same.symm)
    · exact False.elim ((gt _ hp eq).ne same)
    · rw [prev _ (fun e => h (e ▸ hp)),prev _ (fun e => h (e ▸ hq))] at same
      exact old.inj _ hp _ hq eq same

end XYSort.RAM.Cut.Events
end

-- Solutions.ColSetup
section
namespace XYSort.RAM.Cut.Events
open MS Finset Blocks
variable {n M m N : ℕ} {s z : Data} {E : Events M m N}
structure Input (s : Data) (n R : ℕ) (E : Events M m N) : Prop where
  time : ∀ i, s.mem (218*n^5+i.val)=(E.time i).val
  pivot : ∀ i, s.mem (28*n^5+(E.time i).val)<R ∧
    (s.mem (28*n^5+(E.time i).val)≠0 ↔ E.time i∈E.pivot)
  record : ∀ i : Fin m, s.mem (219*n^5+i.val)=Bins.record n i.val
  ptr : ∀ i t, t<digitRounds →
    s.mem (Bins.record n i.val+(2+t))=Bins.record n (E.cell i t).val
  bin : ∀ i, s.mem (220*n^5+i.val)=E.bin i
  block : ∀ b<N, s.mem (243*n^5+b)=E.block b

theorem Input.move {R : ℕ} (h : Input s n R E) (sp : Size n M N R) (hn : 2502≤n)
    (hm : m≤n^2) (fr : ∀ j, j<244*n^5 → z.mem j=s.mem j) : Input z n R E := by
  have := sp.hm
  have := sp.hb
  have := sp.mid
  refine ⟨fun i => (fr _ (by omega)).trans (h.time i),
    fun i => by rw [fr _ (by omega)];exact h.pivot i,
    fun i => (fr _ (by omega)).trans (h.record i),?_,
    fun i => (fr _ (by omega)).trans (h.bin i),fun b hb => (fr _ (by omega)).trans (h.block _ hb)⟩
  intro i t ht
  have bd := range sp hn hm (i,⟨t+1,by unfold digitRounds at ht;omega⟩)
  simp only at bd
  exact (fr _ (by omega)).trans (h.ptr _ _ ht)

structure Config (s : Data) (n m : ℕ) : Prop where
  base : Base n s
  records : s.reg 22=219*n^5
  times : s.reg 23=218*n^5
  bins : s.reg 24=220*n^5
  pivots : s.reg 25=28*n^5
  blocks : s.reg 26=243*n^5
  shift : s.reg 27=30*n^5
  localSize : s.reg 28=245*n^5
  size : s.reg 29=246*n^5
  width : s.reg 30=2501
  stop : s.reg 31=m*2501

theorem Config.move (r : Config s n m) (h : Stable s z 21) : Config z n m :=
  ⟨⟨(h _ (by decide)).trans r.base.1,(h _ (by decide)).trans r.base.2.1,
    (h _ (by decide)).trans r.base.2.2⟩,(h _ (by decide)).trans r.records,
    (h _ (by decide)).trans r.times,(h _ (by decide)).trans r.bins,
    (h _ (by decide)).trans r.pivots,(h _ (by decide)).trans r.blocks,
    (h _ (by decide)).trans r.shift,(h _ (by decide)).trans r.localSize,
    (h _ (by decide)).trans r.size,(h _ (by decide)).trans r.width,(h _ (by decide)).trans r.stop⟩

variable (A : Program) (X Y : Fin n → ℝ) (tape : ℕ → Fin (radix A n))
set_option maxHeartbeats 1400000 in
theorem prepare_run (sp : Size n M N (radix A n)) (hn : 2502≤n) (hm : m≤n^2)
    (base : Base n s) (len : s.reg 35=m) :
    ∃ z, Exec A X Y tape (straight prepare) s 21 z ∧ Stable s z 31 ∧
      z.mem=s.mem ∧ Config z n m := by
  have bd := (Nat.mul_le_mul hn hm).trans sp.cube
  obtain ⟨_,_,_,_,_,_,_,_,_,_,_⟩ := sp
  have f (x : ℕ) (h : x≤2501) : x<radix A n := by omega
  have g (x : ℕ) (h : x<300) : x*n^5<radix A n :=
    (Nat.mul_le_mul_right (n^5) h.le).trans_lt (by omega)
  have f1 : n^2<radix A n := by omega
  have f2 : n^4<radix A n := (Nat.pow_le_pow_right (by omega : 0<n) (show 4≤5 by decide)).trans_lt (by omega)
  have f3 : n^5<radix A n := by omega
  have f4 : m*2501<radix A n := by omega
  refine ⟨_,straight_exec A X Y prepare tape s,?_,rfl,base,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩
  · intro j hj
    simp only [prepare,calculate,Prim.eval,Data.write,show j≠3 by omega,
      show j≠22 by omega,show j≠23 by omega,show j≠24 by omega,show j≠25 by omega,show j≠26 by omega,show j≠27 by omega,show j≠28 by omega,show j≠29 by omega,show j≠30 by omega,show j≠31 by omega,if_false]
  all_goals
    simp (config:={decide:=true}) only [prepare,calculate,Prim.eval,Data.write,Op.eval,if_true,if_false,
      base.1,len,show n*n=n^2 by ring,show n^2*n^2=n^4 by ring,show n^4*n=n^5 by ring,
      Nat.mod_eq_of_lt f1,Nat.mod_eq_of_lt f2,Nat.mod_eq_of_lt f3,Nat.mod_eq_of_lt f4,
      Nat.mod_eq_of_lt (f 219 (by decide)),Nat.mod_eq_of_lt (g 219 (by decide)),
      Nat.mod_eq_of_lt (f 218 (by decide)),Nat.mod_eq_of_lt (g 218 (by decide)),
      Nat.mod_eq_of_lt (f 220 (by decide)),Nat.mod_eq_of_lt (g 220 (by decide)),
      Nat.mod_eq_of_lt (f 28 (by decide)),Nat.mod_eq_of_lt (g 28 (by decide)),
      Nat.mod_eq_of_lt (f 243 (by decide)),Nat.mod_eq_of_lt (g 243 (by decide)),
      Nat.mod_eq_of_lt (f 30 (by decide)),Nat.mod_eq_of_lt (g 30 (by decide)),
      Nat.mod_eq_of_lt (f 245 (by decide)),Nat.mod_eq_of_lt (g 245 (by decide)),
      Nat.mod_eq_of_lt (f 246 (by decide)),Nat.mod_eq_of_lt (g 246 (by decide)),
      Nat.mod_eq_of_lt (f 2501 (by decide))]

end XYSort.RAM.Cut.Events
end

-- Solutions.ColFetch
section
namespace XYSort.RAM.Cut.Events
open MS Finset Blocks
variable {n M m N : ℕ} {s z : Data} {E : Events M m N}
variable (A : Program) (X Y : Fin n → ℝ) (tape : ℕ → Fin (radix A n))
set_option maxHeartbeats 1200000 in
theorem fetch_run (sp : Size n M N (radix A n)) (hn : 2502≤n) (hm : m≤n^2)
    (r : Config s n m) (inp : Input s n (radix A n) E) (i : Id m) (idx : s.reg 2=1+i.val) :
    ∃ k≤15, ∃ z, Exec A X Y tape fetch s k z ∧ Stable s z 21 ∧ z.mem=s.mem ∧ z.reg 2=1+i.val ∧
      z.reg 4=(split i).1.val ∧ z.reg 6=(split i).2.val+1 ∧
      z.reg 7=Bins.record n (E.key i).1.val ∧ (z.reg 8≠0 ↔ E.fire i) := by
  let x := (split i).1
  let d := (split i).2.val
  have rg : 214*n^5≤Bins.record n x.val ∧ Bins.record n x.val+(d+1)<215*n^5 := range sp hn hm (split i)
  have rr : 214*n^5≤Bins.record n (E.key i).1.val ∧ Bins.record n (E.key i).1.val+(d+1)<215*n^5 :=
    range sp hn hm (E.key i)
  have bd := (Nat.mul_le_mul hn hm).trans sp.cube
  have p := inp.pivot x
  have di : d<2501 := (split i).2.isLt
  obtain ⟨_,_,_,_,_,_,_,_,_,_,_⟩ := sp
  have f1 : i.val<radix A n := by omega
  have f2 : x.val<radix A n := by omega
  have f3 : d<radix A n := by omega
  have f4 : d+1<radix A n := by omega
  have f5 : 219*n^5+x.val<radix A n := by omega
  have f6 : Bins.record n x.val<radix A n := by omega
  have f7 : 218*n^5+x.val<radix A n := by omega
  have f8 : (E.time x).val<radix A n := by omega
  have f9 : 28*n^5+(E.time x).val<radix A n := by omega
  let v := calculate A X Y tape s fetchOps
  have ev : Exec A X Y tape (straight fetchOps) s 10 v := straight_exec A X Y _ tape _
  have sv : Stable s v 21 := by
    intro j hj
    simp only [v,fetchOps,calculate,Prim.eval,Data.write,if_false,
      show j≠3 by omega,show j≠4 by omega,show j≠5 by omega,show j≠6 by omega,show j≠7 by omega,show j≠8 by omega]
  have reg : v.reg 4=x.val ∧ v.reg 5=d ∧ v.reg 6=d+1 ∧ v.reg 7=Bins.record n x.val ∧
      v.reg 8=s.mem (28*n^5+(E.time x).val) := by
    simp (config:={decide:=true}) only [v,fetchOps,calculate,Prim.eval,Data.write,Op.eval,if_true,
      if_false,r.width,r.records,r.pivots,r.times,r.base.2.1,idx,dec f1,
      show i.val/2501=x.val from rfl,show i.val%2501=d from rfl,
      Nat.mod_eq_of_lt f2,Nat.mod_eq_of_lt f3,Nat.mod_eq_of_lt f4,Nat.mod_eq_of_lt f5,Nat.mod_eq_of_lt f6,Nat.mod_eq_of_lt f7,Nat.mod_eq_of_lt f8,Nat.mod_eq_of_lt f9,
      inp.record x,inp.time x,Nat.mod_eq_of_lt p.1,and_self]
  obtain ⟨vx,vd,vo,vr,vp⟩ := reg
  have vz : v.reg 9=0 := r.base.2.2
  by_cases dz : d=0
  · have ek : (E.key i).1=x := if_pos dz
    refine ⟨11,by decide,v,.seq ev (.ifTrue (by omega) .skip),sv,rfl,idx,vx,vo,by rw [ek,vr],?_⟩
    rw [vp,p.2]
    change _ ↔ d≠0 ∨ E.time x∈E.pivot
    simp [dz]
  have hd : d-1<digitRounds := by unfold digitRounds;omega
  have ek : (E.key i).1=E.cell x (d-1) := if_neg dz
  have rep : s.mem (Bins.record n x.val+(d+1))=Bins.record n (E.key i).1.val := by
    rw [ek,show d+1=2+(d-1) by omega,inp.ptr _ _ hd]
  have fa : Bins.record n x.val+(d+1)<radix A n := by omega
  have fb : Bins.record n (E.key i).1.val<radix A n := by omega
  have fc : 1<radix A n := by omega
  let z := calculate A X Y (dropTape (dropTape tape 10) 1) v chaseOps
  refine ⟨15,by decide,z,.seq ev (.ifFalse (by omega) (straight_exec A X Y chaseOps _ v)),
    ?_,rfl,idx,vx,vo,?_,?_⟩
  · intro j hj
    simp only [z,chaseOps,calculate,Prim.eval,Data.write,if_false,show j≠7 by omega,show j≠8 by omega]
    exact sv j hj
  · have vm : v.mem=s.mem := rfl
    simp (config:={decide:=true}) only [z,chaseOps,calculate,Prim.eval,Data.write,Op.eval,if_true,
      if_false,vr,vo,vm,rep,Nat.mod_eq_of_lt fa,Nat.mod_eq_of_lt fb]
  · have one : z.reg 8=1 := Nat.mod_eq_of_lt fc
    exact ⟨fun _ => .inl dz,fun _ => by omega⟩

end XYSort.RAM.Cut.Events
end

-- Solutions.ColBump
section
namespace XYSort.RAM.Cut.Events
open MS Finset Blocks
variable {n M m N : ℕ} {s a z : Data} {E : Events M m N}
  {S : Finset (Key m)}
variable (A : Program) (X Y : Fin n → ℝ) (tape : ℕ → Fin (radix A n))
set_option maxHeartbeats 1100000 in
theorem lookup_run (sp : Size n M N (radix A n)) (hn : 2502≤n) (hm : m≤n^2)
    (r : Config a n m) (inp : Input a n (radix A n) E) (i : Id m)
    (r4 : a.reg 4=(split i).1.val) (r6 : a.reg 6=(split i).2.val+1)
    (r7 : a.reg 7=Bins.record n (E.key i).1.val) (old : Stored s n E S a.mem) :
    ∃ z, Exec A X Y tape (straight lookup) a 9 z ∧ Stable a z 21 ∧ z.mem=a.mem ∧
      z.reg 2=a.reg 2 ∧ z.reg 10=seen n (E.key i) ∧ (z.reg 11=0 ↔ E.key i∉S) ∧
      z.reg 12=localCount n (E.loc (E.key i)) ∧ z.reg 13=blockCount n (E.group (E.key i)) := by
  let x := E.key i
  let j := (split i).1
  have eq : E.bin j=E.loc x := (E.at_bin _).symm
  have bd := (Nat.mul_le_mul hn hm).trans sp.cube
  have rg := range sp hn hm x
  have sr := seen_range sp hn hm x
  have bn : E.loc x<N := E.valid x.1
  have gn : E.group x<N := (E.low _).trans_lt bn
  obtain ⟨_,_,_,_,_,_,_,_,_,_,_⟩ := sp
  have f1 : Bins.record n x.1.val+(x.2.val+1)<radix A n := by omega
  have f2 : seen n x<radix A n := by omega
  have f3 : a.mem (seen n x)<radix A n ∧ (a.mem (seen n x)=0 ↔ x∉S) := by
    by_cases h : x∈S
    · have hr := old.rank x h
      have hc : count S E.group (E.group x)≤m*2501 := bound _
      exact ⟨by omega,by simp [h,hr.1.ne']⟩
    · rw [old.absent _ h]
      exact ⟨by omega,by simp [h]⟩
  have f4 : 220*n^5+j.val<radix A n := by omega
  have f5 : E.loc x<radix A n := by omega
  have f6 : 243*n^5+E.loc x<radix A n := by omega
  have f7 : E.group x<radix A n := by omega
  have f8 : 245*n^5+E.loc x<radix A n := by omega
  have f9 : 246*n^5+E.group x<radix A n := by omega
  have r6' : a.reg 6=x.2.val+1 := r6
  have r7' : a.reg 7=Bins.record n x.1.val := r7
  have r4' : a.reg 4=j.val := r4
  have g := inp.block _ bn
  change a.mem _=E.group x at g
  have keyEq : 30*n^5+(Bins.record n x.1.val+(x.2.val+1))=seen n x := rfl
  refine ⟨_,straight_exec A X Y lookup tape a,?_,rfl,rfl,?_,?_,?_,?_⟩
  · intro t ht
    simp only [lookup,calculate,Prim.eval,Data.write,if_false,show t≠10 by omega,show t≠11 by omega,
      show t≠12 by omega,show t≠13 by omega]
  all_goals
    simp (config:={decide:=true}) only [lookup,calculate,Prim.eval,Data.write,Op.eval,if_true,
      if_false,r4',r6',r7',r.shift,r.bins,r.blocks,r.localSize,r.size,inp.bin j,eq,g,keyEq,
      Nat.mod_eq_of_lt f1,Nat.mod_eq_of_lt f2,Nat.mod_eq_of_lt f3.1,f3.2,Nat.mod_eq_of_lt f4,
      Nat.mod_eq_of_lt f5,Nat.mod_eq_of_lt f6,Nat.mod_eq_of_lt f7,Nat.mod_eq_of_lt f8,
      Nat.mod_eq_of_lt f9] <;> rfl

set_option maxHeartbeats 1100000 in
theorem bump_run (sp : Size n M N (radix A n)) (hn : 2502≤n) (hm : m≤n^2)
    (one : a.reg 1=1) (x : Key m) (r10 : a.reg 10=seen n x)
    (r12 : a.reg 12=localCount n (E.loc x)) (r13 : a.reg 13=blockCount n (E.group x))
    (old : Stored s n E S a.mem) (hx : x∉S) :
    ∃ z, Exec A X Y tape (straight bump) a 7 z ∧ Stable a z 21 ∧
      z.reg 2=a.reg 2 ∧ Stored s n E (insert x S) z.mem := by
  have ex := old.extend sp hn hm hx
  have bd := (Nat.mul_le_mul hn hm).trans sp.cube
  have bn : E.loc x<N := E.valid x.1
  have gn : E.group x<N := (E.low _).trans_lt bn
  have bc : count S E.loc (E.loc x)≤m*2501 := bound _
  have gc : count S E.group (E.group x)≤m*2501 := bound _
  obtain ⟨_,_,_,_,_,_,_,_,_,_,_⟩ := sp
  have f1 : count S E.loc (E.loc x)<radix A n := by omega
  have f2 : count S E.group (E.group x)<radix A n := by omega
  have f3 : count S E.loc (E.loc x)+1<radix A n := by omega
  have f4 : count S E.group (E.group x)+1<radix A n := by omega
  let z := calculate A X Y tape a bump
  have wr : z.mem=update a.mem n x (E.loc x) (E.group x) (count S E.loc (E.loc x))
      (count S E.group (E.group x)) := by
    funext t
    simp (config:={decide:=true}) only [z,bump,calculate,Prim.eval,Data.write,Data.store,Op.eval,if_true,
      if_false,r10,r12,r13,old.localSize _ bn,old.size _ gn,one,update,
      Nat.mod_eq_of_lt f1,Nat.mod_eq_of_lt f2,Nat.mod_eq_of_lt f3,Nat.mod_eq_of_lt f4]
  refine ⟨z,straight_exec A X Y bump tape a,?_,rfl,by rw [wr];exact ex⟩
  intro t ht
  simp only [z,bump,calculate,Prim.eval,Data.write,Data.store,if_false,show t≠14 by omega,show t≠15 by omega]

end XYSort.RAM.Cut.Events
end

-- Solutions.ColScan
section
namespace XYSort.RAM.Cut.Events
open MS Finset Blocks
open scoped Classical
variable {n M m N : ℕ} {s a z : Data} {E : Events M m N}
variable (A : Program) (X Y : Fin n → ℝ) (tape : ℕ → Fin (radix A n))
set_option maxHeartbeats 900000 in
theorem process_run (sp : Size n M N (radix A n)) (hn : 2502≤n) (hm : m≤n^2)
    (r : Config a n m) (inp : Input s n (radix A n) E) (i : Id m)
    (idx : a.reg 2=1+i.val) (old : Stored s n E (E.stage i.val) a.mem) :
    ∃ k≤34, ∃ z, Exec A X Y tape process a k z ∧ Stable a z 21 ∧
      z.reg 2=1+i.val ∧ Stored s n E (E.stage (i.val+1)) z.mem := by
  obtain ⟨t,ht,v,ev,sv,mv,iv,r4,r6,r7,f⟩ := fetch_run A X Y tape sp hn hm r
    (inp.move sp hn hm (fun j hj => old.frame j (.inl hj))) i idx
  have rv := r.move sv
  have vz := rv.base.2.2
  have pv : Stored s n E (E.stage i.val) v.mem := by rw [mv];exact old
  rw [E.step]
  by_cases fire : E.fire i
  · rw [if_pos fire]
    have active : ¬v.reg 8≤v.reg 9 := by have := f.mpr fire;omega
    let τ := dropTape (dropTape tape t) 1
    obtain ⟨b,eb,sb,mb,ib,r10,test,r12,r13⟩ := lookup_run A X Y τ sp hn hm rv
      (inp.move sp hn hm (fun j hj => pv.frame j (.inl hj))) i r4 r6 r7 pv
    have pb : Stored s n E (E.stage i.val) b.mem := by rw [mb];exact pv
    have rb := rv.move sb
    have bz := rb.base.2.2
    by_cases h : E.key i∈E.stage i.val
    · have pos : ¬b.reg 11≤b.reg 9 := by have := mt test.mp (not_not.mpr h);omega
      rw [insert_eq_of_mem h]
      exact ⟨t+(1+(9+(1+0+1))+1),by omega,b,.seq ev (.ifFalse active (.seq eb (.ifFalse pos .skip))),
        fun j hj => (sb _ hj).trans (sv _ hj),ib.trans iv,pb⟩
    have zero := test.mpr h
    obtain ⟨z,ez,sz,iz,extend⟩ := bump_run A X Y (dropTape (dropTape τ 9) 1) sp hn hm
      rb.base.2.1 _ r10 r12 r13 pb h
    exact ⟨t+(1+(9+(1+7))+1),by omega,z,.seq ev (.ifFalse active (.seq eb (.ifTrue (by omega) ez))),
      fun j hj => (sz _ hj).trans ((sb _ hj).trans (sv _ hj)),iz.trans (ib.trans iv),extend⟩
  · rw [if_neg fire]
    have off : v.reg 8≤v.reg 9 := by have := mt f.mp fire;omega
    exact ⟨t+1,by omega,v,.seq ev (.ifTrue off .skip),sv,iv,pv⟩

set_option maxHeartbeats 900000 in
theorem scan_run (sp : Size n M N (radix A n)) (hn : 2502≤n) (hm : m≤n^2)
    (base : Base n s) (len : s.reg 35=m) (inp : Input s n (radix A n) E)
    (fresh : ∀ j, 244*n^5≤j → j<247*n^5 → s.mem j=0) :
    ∃ k≤93000*n^2, ∃ z, Exec A X Y tape scan s k z ∧ Stable s z 31 ∧
      Stored s n E (E.stage (m*2501)) z.mem := by
  obtain ⟨v,ev,sv,mv,rv⟩ := prepare_run A X Y tape sp hn hm base len
  have space : 1+m*2501<radix A n := by
    have bd := (Nat.mul_le_mul hn hm).trans sp.cube
    have := sp.high
    have := sp.space
    have := sp.mid
    have := sp.sq
    omega
  have init : Stored s n E (E.stage 0) v.mem := by rw [mv]; exact Stored.initial sp hn hm fresh
  obtain ⟨k,hk,z,ez,sz,final⟩ := each_stable A X Y (dropTape tape 21) process 34 rv.base rv.stop
    (by decide) space (fun i => Stored s n E (E.stage i)) init
    (fun i hi a w h => process_run A X Y w sp hn hm (rv.move h) inp ⟨i,hi⟩)
  exact ⟨21+k,by have := sp.sq;omega,z,.seq ev ez,fun j hj => (sz _ (by omega)).trans (sv _ hj),final⟩

end XYSort.RAM.Cut.Events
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

theorem pidx_rank (i : Fin F.card) (hi : Bins.enumTimes F i ∈ J) :
    pidx sub ⟨_,hi⟩=i := (F.orderEmbOfFin rfl).injective (pidx_time sub _)

theorem slot_val {r : ℕ} (h : r<digitRounds) : (slot r).val=r+1 :=
  Nat.mod_eq_of_lt (by unfold digitRounds at h;omega)

def legal : Col L J → Prop
  | .inl _ => True
  | .inr x => x.2.1<digitRounds

set_option maxHeartbeats 800000 in
theorem name_inj (x y : Col L J) (hx : legal L x) (hy : legal L y)
    (h : name L sub x=name L sub y) : x=y := by
  have eq := congrArg (fun x => x.2.val) h
  have e := congrArg Prod.fst h
  rcases x with j|⟨b,t,i⟩ <;> rcases y with k|⟨d,u,r⟩
  · exact congrArg Sum.inl (Subtype.ext ((pidx_time sub j).symm.trans
      ((congrArg (Bins.enumTimes F) e).trans (pidx_time sub k))))
  · change 0=(slot u).val at eq
    rw [slot_val hy] at eq;omega
  · change (slot t).val=0 at eq
    rw [slot_val hx] at eq;omega
  · change (slot t).val=(slot u).val at eq
    rw [slot_val hx,slot_val hy] at eq
    have f := rank_inj L ⟨b,i⟩ ⟨d,r⟩ e
    have tu : t=u := Nat.succ.inj eq
    subst u
    exact congrArg (fun v : Listed L.sizes => Sum.inr ⟨v.1,t,v.2⟩ : Listed L.sizes → Col L J) f

end XYSort.RAM.Cut.Columns
end

-- Solutions.ColCount
section
namespace XYSort.RAM.Cut.Columns
open MS Finset Blocks Events
open scoped Classical
variable {M n R b : ℕ} {F J : Finset (Fin M)} {δ : Fin M → ℝ} {s : Data}
    {L : Bins.Layout (Bins.enumTimes F) δ}
    {rep : ∀ b, ℕ → Fin (L.sizes b) → Fin (L.sizes b)}
    {α : Fin M → Fin M → ℚ} {w : J → ℕ} {r : ℕ}
    (sub : J⊆F)
set_option maxRecDepth 5000
set_option linter.constructorNameAsVariable false
variable {C : Finset ℕ}
local notation "B" => (Bins.plan L α w rep r)
local notation "E" => (event L rep J C)
set_option maxHeartbeats 900000 in
theorem present {x : Col L J} (h : x∈allCols L rep J C b) :
    legal L x ∧ name L sub x∈(E).stage (F.card*2501) ∧ (E).group (name L sub x)=b := by
  unfold allCols at h
  rcases mem_union.mp h with hv|hv
  · obtain ⟨j,hj,rfl⟩ := mem_image.mp hv
    refine ⟨trivial,((E).complete _).mpr ⟨(pidx sub j,0),.inr ?_,?_⟩,?_⟩
    · change Bins.enumTimes F (pidx sub j)∈J
      rw [pidx_time];exact j.property
    · apply Prod.ext _ rfl; simp [Events.target]
    · change blockNo C (L.bin (Bins.enumTimes F (pidx sub j)))=b
      rw [pidx_time];exact (mem_filter.mp hj).2
  obtain ⟨i,hi,hv⟩ := mem_biUnion.mp hv
  generalize hu : digitRounds=u at hv
  obtain ⟨t,ht,hv⟩ := mem_biUnion.mp hv
  obtain ⟨j,hj,rfl⟩ := mem_image.mp hv
  obtain ⟨k,-,rfl⟩ := mem_image.mp hj
  rw [←hu] at ht
  have eq := slot_val (mem_range.mp ht)
  have nz : (slot t).val≠0 := by omega
  refine ⟨mem_range.mp ht,((E).complete _).mpr ⟨(L.rank i k,slot t),.inl nz,?_⟩,?_⟩
  · refine Prod.ext ?_ rfl
    change (E).target (L.rank i k,slot t)=L.rank i (rep i t k)
    unfold Events.target
    rw [if_neg nz]
    change cell L rep (L.rank i k) ((slot t).val-1)=_
    rw [eq,Nat.add_sub_cancel,cell_rank]
  · change blockNo C (L.bin (L.atTime i (rep i t k)))=b
    rw [L.at_bin]
    exact (mem_filter.mp hi).2

set_option maxHeartbeats 1200000 in
theorem all_keys (y : Key F.card) (h : y∈(E).stage (F.card*2501)) :
    ∃ x∈allCols L rep J C ((E).group y), name L sub x=y := by
  unfold allCols
  obtain ⟨⟨i,d⟩,fire,rfl⟩ := ((E).complete y).mp h
  by_cases dz : d.val=0
  · have hJ : Bins.enumTimes F i∈J := fire.resolve_left (not_not.mpr dz)
    let j : J := ⟨_,hJ⟩
    have hx : (E).target (i,d)=i := if_pos dz
    rw [hx]
    refine ⟨Sum.inl j,mem_union.mpr (.inl (mem_image.mpr ⟨j,mem_filter.mpr ⟨mem_univ _,rfl⟩,rfl⟩)),?_⟩
    exact Prod.ext (pidx_rank sub i hJ) (Fin.ext dz.symm)
  let t := d.val-1
  have ht : t<digitRounds := by unfold t digitRounds;omega
  have sd : slot t=d := Fin.ext ((slot_val ht).trans (by unfold t;omega))
  have hx : (E).target (i,d)=cell L rep i t := if_neg dz
  rw [hx]
  obtain ⟨⟨a,k⟩,e⟩ := L.at_rank i
  rw [←e,cell_rank]
  generalize hu : digitRounds=u at ht ⊢
  refine ⟨Sum.inr ⟨a,t,rep a t k⟩,mem_union.mpr (.inr (mem_biUnion.mpr ⟨a,
    mem_filter.mpr ⟨mem_univ _,?_⟩,mem_biUnion.mpr ⟨t,mem_range.mpr ht,
    mem_image.mpr ⟨_,mem_image.mpr ⟨k,mem_univ _,rfl⟩,rfl⟩⟩⟩)),Prod.ext rfl sd⟩
  change blockNo C a.val=blockNo C (L.bin (L.atTime a (rep a t k)))
  rw [L.at_bin]

set_option maxHeartbeats 900000 in
theorem keys (b : ℕ) : ((E).stage (F.card*2501)).filter (fun x => (E).group x=b)=
    (allCols L rep J C b).image (name L sub) := by
  ext y
  rw [mem_filter,mem_image]
  constructor
  · rintro ⟨hy,rfl⟩
    exact all_keys sub y hy
  · rintro ⟨x,hx,rfl⟩
    exact (present sub hx).2

include sub in
theorem group_count (b : ℕ) : count ((E).stage (F.card*2501)) (E).group b=
    (allCols L rep J C b).card := by
  unfold count
  rw [keys sub]
  apply card_image_of_injOn
  exact fun x hx y hy => name_inj L sub x y (present sub hx).1 (present sub hy).1

include sub in
theorem column_count (b : ℕ) : count
    ((event L rep J ((B).cuts (Hpar n))).stage (F.card*2501))
    (event L rep J ((B).cuts (Hpar n))).group b = ((B).cols (Hpar n) digitRounds b).card :=
  group_count sub b

end XYSort.RAM.Cut.Columns
end

-- Solutions.ColCopy
section
namespace XYSort.RAM.Cut.Columns
open MS Finset Blocks Events
variable {n M m N k : ℕ} {s a z : Data} {id : Fin k → ℕ} {f : ℕ → ℕ}
def Copied (s : Data) (n : ℕ) (id : Fin k → ℕ) (f : ℕ → ℕ) (j : ℕ) (a : ℕ → ℕ) :=
  (∀ t, t<200*n^5+n^2 ∨ 200*n^5+n^2+n^2≤t → a t=s.mem t) ∧
    ∀ i : Fin k, i.val<j → a (destination n i.val)=f (id i)

variable (A : Program) (X Y : Fin n → ℝ) (tape : ℕ → Fin (radix A n))
set_option maxHeartbeats 850000 in
theorem prepare_run (sp : Size n M N (radix A n)) (base : Base n s) :
    ∃ z, Exec A X Y tape (straight prepare) s 10 z ∧ Stable s z 31 ∧ z.mem=s.mem ∧
      z.reg 22=240*n^5 ∧ z.reg 23=246*n^5 ∧ z.reg 24=200*n^5+n^2 := by
  obtain ⟨_,_,_,_,_,_,_,_,_,_,_⟩ := sp
  have f (x : ℕ) (h : x<300) : x<radix A n := by omega
  have g (x : ℕ) (h : x<300) : x*n^5<radix A n :=
    (Nat.mul_le_mul_right (n^5) h.le).trans_lt (by omega)
  have f1 : n^2<radix A n := by omega
  have f2 : n^4<radix A n := (Nat.pow_le_pow_right (by omega : 0<n) (show 4≤5 by decide)).trans_lt (by omega)
  have f3 : n^5<radix A n := by omega
  have f4 : 200*n^5+n^2<radix A n := by omega
  refine ⟨_,straight_exec A X Y prepare tape s,?_,rfl,?_,?_,?_⟩
  · intro j hj
    simp only [prepare,calculate,Prim.eval,Data.write,show j≠3 by omega,show j≠4 by omega,
      show j≠22 by omega,show j≠23 by omega,show j≠24 by omega,if_false]
  all_goals
    simp (config:={decide:=true}) only [prepare,calculate,Prim.eval,Data.write,Op.eval,if_true,if_false,
      base.1,show n*n=n^2 by ring,show n^2*n^2=n^4 by ring,show n^4*n=n^5 by ring,
      Nat.mod_eq_of_lt f1,Nat.mod_eq_of_lt f2,Nat.mod_eq_of_lt f3,Nat.mod_eq_of_lt f4,
      Nat.mod_eq_of_lt (f 240 (by decide)),Nat.mod_eq_of_lt (g 240 (by decide)),
      Nat.mod_eq_of_lt (f 246 (by decide)),Nat.mod_eq_of_lt (g 246 (by decide)),
      Nat.mod_eq_of_lt (f 200 (by decide)),Nat.mod_eq_of_lt (g 200 (by decide))]

set_option maxHeartbeats 1100000 in
theorem copy_step (sp : Size n M N (radix A n)) (hk : k≤N) (one : a.reg 1=1)
    (r22 : a.reg 22=240*n^5) (r23 : a.reg 23=246*n^5) (r24 : a.reg 24=200*n^5+n^2)
    (i : Fin k) (idx : a.reg 2=1+i.val)
    (hid : id i<N) (get : s.mem (aid n i.val)=id i) (val : s.mem (blockCount n (id i))=f (id i))
    (fit : f (id i)<radix A n) (old : Copied s n id f i.val a.mem) :
    ∃ z, Exec A X Y tape (straight copyOp) a 7 z ∧ Stable a z 21 ∧ z.reg 2=1+i.val ∧
      Copied s n id f (i.val+1) z.mem := by
  obtain ⟨_,_,_,_,_,_,_,_,_,_,_⟩ := sp
  have get' : a.mem (240*n^5+i.val)=id i := (old.1 _ (by omega)).trans get
  have val' : a.mem (246*n^5+id i)=f (id i) := (old.1 _ (by omega)).trans val
  have f1 : i.val<radix A n := by omega
  have f2 : 240*n^5+i.val<radix A n := by omega
  have f3 : id i<radix A n := by omega
  have f4 : 246*n^5+id i<radix A n := by omega
  have f5 : 200*n^5+n^2+i.val<radix A n := by omega
  let z := calculate A X Y tape a copyOp
  have wr (j : ℕ) : z.mem j=if j=destination n i.val then f (id i) else a.mem j := by
    simp (config:={decide:=true}) only [z,copyOp,calculate,Prim.eval,Data.write,Data.store,Op.eval,if_true,
      if_false,one,idx,r22,r23,r24,get',val',dec f1,destination,Nat.mod_eq_of_lt fit,
      Nat.mod_eq_of_lt f2,Nat.mod_eq_of_lt f3,Nat.mod_eq_of_lt f4,Nat.mod_eq_of_lt f5]
    rfl
  refine ⟨z,straight_exec A X Y copyOp tape a,?_,idx,?_,?_⟩
  · intro j hj
    simp only [z,copyOp,calculate,Prim.eval,Data.write,Data.store,if_false,show j≠3 by omega,show j≠4 by omega]
  · intro j hj
    rw [wr,if_neg (by unfold destination;omega),old.1 _ hj]
  · intro j hj
    by_cases e : j=i
    · subst j;rw [wr,if_pos rfl]
    have ne := mt Fin.ext e
    rw [wr,if_neg (by unfold destination;omega),old.2 _ (by omega)]

set_option maxHeartbeats 750000 in
theorem copy_run (sp : Size n M N (radix A n)) (hk : k≤N) (base : Base n s)
    (len : s.reg 38=k) (ids : ∀ i, id i<N) (get : ∀ i, s.mem (aid n i.val)=id i)
    (val : ∀ b<N, s.mem (blockCount n b)=f b)
    (fit : ∀ b<N, f b<radix A n) :
    ∃ t≤30*n^2, ∃ z, Exec A X Y tape copy s t z ∧ Stable s z 31 ∧ Copied s n id f k z.mem := by
  obtain ⟨v,ev,sv,mv,r22,r23,r24⟩ := prepare_run A X Y tape sp base
  have bv : Base n v := ⟨(sv _ (by decide)).trans base.1,(sv _ (by decide)).trans base.2.1,
    (sv _ (by decide)).trans base.2.2⟩
  have top : 1+k<radix A n := by obtain ⟨_,_,_,_,_,_,_,_,_,_,_⟩ := sp;omega
  have init : Copied s n id f 0 v.mem := ⟨fun _ _ => by rw [mv],by intros;omega⟩
  obtain ⟨t,ht,z,ez,sz,out⟩ := each_stable A X Y (dropTape tape 10) (straight copyOp) 7 bv
    ((sv _ (by decide)).trans len) (by decide) top (Copied s n id f) init (by
      intro i hi a w h cur old
      exact ⟨7,le_rfl,copy_step A X Y w sp hk ((h _ (by decide)).trans bv.2.1)
        ((h _ (by decide)).trans r22) ((h _ (by decide)).trans r23) ((h _ (by decide)).trans r24)
        ⟨i,hi⟩ cur (ids _) (get _) (val _ (ids _)) (fit _ (ids _)) old⟩)
  exact ⟨10+t,by have := sp.hb;have := sp.hn;have := sp.sq;omega,z,.seq ev ez,
    fun j hj => (sz _ (by omega)).trans (sv _ hj),out⟩

end XYSort.RAM.Cut.Columns
end

-- Solutions.ColActive
section
namespace XYSort.RAM.Cut.Columns
open MS Finset Blocks Events
open scoped Classical
variable {n M m N k R : ℕ} {s a z : Data} {E : Events M m N}
    {S : Finset (Fin M)} {b : Fin M → ℕ} {D : RowPartition S b k}
def Frame (n : ℕ) (s z : Data) := ∀ j, (j<200*n^5+n^2 ∨ 200*n^5+n^2+n^2≤j) →
  (j<244*n^5 ∨ 247*n^5≤j) → z.mem j=s.mem j

theorem active_limit (D : RowPartition S b k) (ids : ∀ i, D.id i<N) : k≤N := by
  let f := fun i => (⟨D.id i,ids i⟩ : Fin N)
  have inj : Function.Injective f := fun _ _ h => D.inj (congrArg Fin.val h)
  simpa using Fintype.card_le_of_injective f inj

theorem part_move (sp : Size n M N R) (part : PartitionAt s n D) (ids : ∀ i, D.id i<N)
    (frame : Frame n s z) (st : Stable s z 31) : PartitionAt z n D := by
  have hk := active_limit D ids
  have hn : n^2*n^2≤n^5 := by
    rw [←pow_add]
    exact Nat.pow_le_pow_right (by have := sp.hn;omega) (by decide)
  have max (x i : ℕ) (hx : x<N) (hi : i<M) : x*n^2+i<n^5 := by
    have h := (Nat.mul_le_mul_right (n^2) (show x+1≤n^2 from hx.trans_le sp.hb)).trans hn
    rw [Nat.add_mul,one_mul] at h
    have := sp.hm;omega
  obtain ⟨_,_,_,_,_,_,_,_,_,_,_⟩ := sp
  refine ⟨(st _ (by decide)).trans part.length,?_,?_,?_,?_,?_,?_,?_⟩
  · intro i;exact (frame _ (by unfold aid;omega) (by unfold aid;omega)).trans (part.ids i)
  · intro i;have := ids i
    exact (frame _ (by unfold invID;omega) (by unfold invID;omega)).trans (part.inverse i)
  · intro i;exact (frame _ (by unfold rowsAt;omega) (by unfold rowsAt;omega)).trans (part.rows i)
  · intro i j
    have p := D.pos
    have hi : D.m i ≤ M := by
      have sum := single_le_sum (f:=D.m) (fun _ _ => Nat.zero_le _) (mem_univ i)
      rw [D.size] at sum
      exact sum.trans ((card_le_univ _).trans_eq (Fintype.card_fin _))
    have := max _ _ (ids i) (j.isLt.trans_le hi)
    exact (frame _ (by unfold elt;omega) (by unfold elt;omega)).trans (part.atRow i j)
  · intro i j;exact (frame _ (by unfold blk;omega) (by unfold blk;omega)).trans (part.block i j)
  · intro i j;exact (frame _ (by unfold ord;omega) (by unfold ord;omega)).trans (part.rank i j)
  · intro t ht;exact (frame _ (by unfold ord;omega) (by unfold ord;omega)).trans (part.absent _ ht)

variable (A : Program) (X Y : Fin n → ℝ) (tape : ℕ → Fin (radix A n))
set_option maxHeartbeats 1300000 in
theorem active_run (sp : Size n M N (radix A n)) (hn : 2502≤n) (hm : m≤n^2)
    (base : Base n s) (len : s.reg 35=m) (inp : Input s n (radix A n) E)
    (part : PartitionAt s n D) (ids : ∀ i, D.id i<N)
    (fresh : ∀ j, 244*n^5≤j → j<247*n^5 → s.mem j=0) :
    ∃ t≤93030*n^2, ∃ z, Exec A X Y tape scanActive s t z ∧ Stable s z 31 ∧
      Frame n s z ∧ PartitionAt z n D ∧ Stored z n E (E.stage (m*2501)) z.mem ∧
      ∀ i, z.mem (destination n i.val)=count (E.stage (m*2501)) E.group (D.id i) := by
  obtain ⟨t,ht,v,ev,sv,old⟩ := Events.scan_run A X Y tape sp hn hm base len inp fresh
  have bv : Base n v := ⟨(sv _ (by decide)).trans base.1,(sv _ (by decide)).trans base.2.1,
    (sv _ (by decide)).trans base.2.2⟩
  have hk := active_limit D ids
  have bd := (Nat.mul_le_mul hn hm).trans sp.cube
  have top : m*2501<radix A n := by have := sp.high;have := sp.space;omega
  have mid := sp.mid
  have lim := sp.hb
  obtain ⟨u,hu,z,ez,sz,fin⟩ := copy_run A X Y (dropTape tape t) sp hk bv
    ((sv _ (by decide)).trans part.length) ids
    (fun i => (old.frame _ (by unfold aid;omega)).trans (part.ids i))
    old.size (fun _ _ => (Events.bound _).trans_lt top)
  have fr : Frame n s z := fun j lo hi => (fin.1 _ lo).trans (old.frame _ hi)
  have st : Stable s z 31 := fun j hj => (sz _ hj).trans (sv _ hj)
  have same (x : Key m) : z.mem (seen n x)=v.mem (seen n x) :=
    fin.1 _ (by have := seen_range sp hn hm x;omega)
  refine ⟨t+u,by omega,z,.seq ev ez,st,fr,part_move sp part ids fr st,?_,fun i => fin.2 _ i.isLt⟩
  refine ⟨fun _ _ => rfl,fun i hi => (fin.1 _ (by unfold localCount;omega)).trans (old.localSize i hi),
    fun i hi => (fin.1 _ (by unfold blockCount;omega)).trans (old.size i hi),
    fun x hx => (same x).trans (old.absent x hx),?_,?_⟩
  · intro x hx;rw [same];exact old.rank x hx
  · intro x hx y hy eq;rw [same,same];exact old.inj _ hx _ hy eq

end XYSort.RAM.Cut.Columns
end

-- Solutions.ColMachine
section
namespace XYSort.RAM.Cut.Columns
open MS Finset Blocks Events
open scoped Classical
variable {M n R : ℕ} {F J good : Finset (Fin M)} {δ : Fin M → ℝ} {s z : Data}
    {L : Bins.Layout (Bins.enumTimes F) δ}
    {rep : ∀ b, ℕ → Fin (L.sizes b) → Fin (L.sizes b)}
    {α : Fin M → Fin M → ℚ} {w : J → ℕ} {r : ℕ}
local notation "B" => (Bins.plan L α w rep r)
local notation "E" => (event L rep J (Plan.cuts B (Hpar n)))
def Outside (n : ℕ) (s z : Data) :=
  ∀ j, (j<200*n^5 ∨ 200*n^5+2*n^2≤j) → (j<236*n^5 ∨ 247*n^5≤j) → z.mem j=s.mem j

set_option maxHeartbeats 1000000 in
theorem after_arrange (sp : Size n M L.N R) (hn : 2502≤n)
    (built : Bins.Built n s L) (reps : Bins.Reps n s L rep)
    (pivot : ∀ t : Fin M, s.mem (28*n^5+t.val)<R ∧ (s.mem (28*n^5+t.val)≠0 ↔ t∈J))
    (frame : RowFrame n s z) (arr : Arranged n z B good) :
    Events.Input z n R E := by
  have hm : F.card≤n^2 := (card_le_univ _).trans ((Fintype.card_fin _).le.trans sp.hm)
  have := sp.hm
  have := sp.mid
  have := sp.sq
  have := sp.hn
  have mem (j) (lo : 214*n^5≤j) (hi : j<222*n^5) := frame j (by omega) (by omega)
  refine ⟨fun i => (mem _ (by omega) (by omega)).trans (built.list.times i),?_,
    fun i => (mem _ (by omega) (by omega)).trans (built.boundary.2.2 i),?_,
    fun i => (mem _ (by omega) (by omega)).trans (built.boundary.1.bins i),arr.ids⟩
  · intro i
    rw [frame _ (by omega) (by omega)]
    exact pivot _
  · intro i t ht
    have bd := Events.range sp hn hm (i,⟨t+1,by unfold digitRounds at ht;omega⟩)
    simp only at bd
    rw [mem _ (by omega) (by omega)]
    obtain ⟨⟨b,j⟩,rfl⟩ := L.at_rank i
    change _=Bins.record n (cell L rep (L.rank b j) t).val
    rw [cell_rank]
    exact reps.pointer _ _ ht _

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
set_option maxHeartbeats 900000 in
theorem numbering (sub : J⊆F) (store : Stored s n E ((E).stage (F.card*2501)) s.mem) :
    ∃ e : Order B n, Numbered n s L sub e := by
  let S := (E).stage (F.card*2501)
  let a (x : Col L J) := s.mem (seen n (name L sub x))
  have rank (b) (x : Cols b) : 0<a x.val ∧ a x.val ≤ (Cols b).card := by
    have hx := present sub x.property
    have z := store.rank _ hx.2.1
    rw [hx.2.2,group_count sub] at z
    exact z
  let f (b) := fun x : Cols b => (⟨a x.val-1,by have := rank b x;omega⟩ : Fin (Cols b).card)
  have inj (b) : Function.Injective (f b) := by
    intro x y eq
    have hx := present sub x.property
    have hy := present sub y.property
    refine Subtype.ext (name_inj L sub _ _ hx.1 hy.1
      (store.inj _ hx.2.1 _ hy.2.1 (hx.2.2.trans hy.2.2.symm) ?_))
    have z : a x.val-1=a y.val-1 := congrArg Fin.val eq
    change a x.val=a y.val
    have := rank b x;have := rank b y;omega
  let e := fun b => Equiv.ofBijective (f b) ((Fintype.bijective_iff_injective_and_card _).mpr
    ⟨inj b,by simp⟩)
  refine ⟨e,?_⟩
  intro b x
  change a x.val=a x.val-1+1
  exact (Nat.sub_add_cancel (rank b x).1).symm

end XYSort.RAM.Cut.Columns
end

-- Solutions.BlockDrawSetup
section
namespace XYSort.RAM.BlockDraw
open MS
variable {n : ℕ} {s : Data}
def initTime (n : ℕ) := Request.rootTime n + (1+(Request.denTime n+(Request.logTime n+18)))

theorem init_bound (hn : 32 ≤ n) : initTime n ≤ 4200*n := by
  have h1 := Request.hpar_le hn
  have h2 := Request.level_le n
  have h3 := (Request.ell_space hn).2
  unfold initTime Request.rootTime Request.denTime Request.logTime
  omega

variable (U : Program) (X Y : Fin n → ℝ) (tape : ℕ → Fin (radix U n)) (sp : Space U n)
include sp
set_option maxHeartbeats 1300000 in
theorem setup_correct (base : Base n s) (log : s.reg 5=ell n) (root : s.reg 25=Hpar n) :
    ∃ z, Exec U X Y tape (straight setupOps) s 18 z ∧ Stable s z 25 ∧ z.mem=s.mem ∧
      z.reg 16=0 ∧ z.reg 17=1 ∧ Regs n z := by
  have large := sp.large
  have small := sp.req.small
  have sd := sp.seed
  have le := sp.left
  have ri := sp.right
  have rad := sp.rad
  have budget := sp.log
  have h2 := sp.req.mid
  have h3 := sp.req.big
  have h4 := cap_bound n
  unfold coins at sd
  unfold sizes out at le
  unfold sizes at sd
  unfold out at ri
  have h5 : n^5 ≤ 200*n^5 := by omega
  unfold cut at h4 sd
  have w0 : 1 < radix U n := by omega
  have w1 : 3 < radix U n := by omega
  have w2 : 4 < radix U n := by omega
  have w3 : 200 < radix U n := by omega
  have w4 : 201 < radix U n := by omega
  have w5 : ell n^2 < radix U n := by omega
  have w6 : n^2 < radix U n := by omega
  have w7 : n^4 < radix U n := by omega
  have w8 : n^5 < radix U n := by omega
  have w9 : 200*n^5 < radix U n := by omega
  have w10 : 200*n^5+n^2 < radix U n := by omega
  have w11 : 201*n^5 < radix U n := by omega
  have w12 : 201*n^5+n^2 < radix U n := by omega
  have w13 : 201*n^5+n^2+n^2 < radix U n := by omega
  have w14 : 3*n^2 < radix U n := by omega
  have w15 : 3*n^2/4 < radix U n := by omega
  have w16 : n^4+3*n^2/4 < radix U n := by omega
  have result : ∃ z, Exec U X Y tape (straight setupOps) s 18 z ∧ Stable s z 25 ∧
      z.mem=s.mem ∧ z.reg 16=0 ∧ z.reg 17=1 ∧ z.reg 18=pool n ∧ z.reg 19=coins n ∧
      z.reg 20=lens n ∧ z.reg 21=out n ∧ z.reg 22=sizes n+n^2 ∧ z.reg 23=sizes n ∧
      z.reg 24=ell n^2 ∧ z.reg 25=Hpar n := by
    refine ⟨_,straight_exec U X Y setupOps tape s,?_,rfl,?_⟩
    · intro j h
      simp only [setupOps,calculate,Prim.eval,Data.write,if_false,
        show j≠2 by omega,show j≠3 by omega,show j≠4 by omega,show j≠5 by omega,
        show j≠6 by omega,show j≠16 by omega,show j≠17 by omega,show j≠18 by omega,
        show j≠19 by omega,show j≠20 by omega,show j≠21 by omega,show j≠22 by omega,
        show j≠23 by omega,show j≠24 by omega]
    simp (config:={decide:=true}) only [setupOps,calculate,Prim.eval,Data.write,Op.eval,
      if_true,if_false,base.1,root,log,Nat.zero_mod,pool,coins,lens,out,sizes,cut,
      show n*n=n^2 by ring,show n^2*n^2=n^4 by ring,show n^4*n=n^5 by ring,
      show ell n*ell n=ell n^2 by ring,show 201*n^5+2*n^2=201*n^5+n^2+n^2 by omega,
      Nat.mod_eq_of_lt w0,Nat.mod_eq_of_lt w1,Nat.mod_eq_of_lt w2,Nat.mod_eq_of_lt w3,
      Nat.mod_eq_of_lt w4,Nat.mod_eq_of_lt w5,Nat.mod_eq_of_lt w6,Nat.mod_eq_of_lt w7,
      Nat.mod_eq_of_lt w8,Nat.mod_eq_of_lt w9,Nat.mod_eq_of_lt w10,Nat.mod_eq_of_lt w11,
      Nat.mod_eq_of_lt w12,Nat.mod_eq_of_lt w13,Nat.mod_eq_of_lt w14,Nat.mod_eq_of_lt w15,
      Nat.mod_eq_of_lt w16,
      and_self]
  obtain ⟨z,ez,k,m,r16,r17,d,a,l,p,c,v,e,g⟩ := result
  exact ⟨z,ez,k,m,r16,r17,d,a,l,p,c,v,e,g⟩

set_option exponentiation.threshold 1100 in
theorem init_correct (hn : 2^1000≤n) (base : Base n s) :
    ∃ z, Exec U X Y tape init s (initTime n) z ∧ Stable s z 25 ∧ z.mem=s.mem ∧
      z.reg 16=0 ∧ z.reg 17=1 ∧ Regs n z := by
  obtain ⟨a,ea,ka,ma,ha⟩ := Request.root_run U X Y tape s sp.req hn base
  let b := a.write (radix U n) 25 (a.reg 6+a.reg 9)
  have kb : Stable a b 25 := by
    intro j h;simp only [b,Data.write,show j≠25 by omega,if_false]
  have ba := ka.base base
  have bb := stable_base ba kb
  have hb : b.reg 25=Hpar n := by
    change (a.reg 6+a.reg 9)%radix U n=_
    have small := sp.req.small
    have fit := sp.top
    have h := Request.hpar_le sp.req.hn
    rw [ha,ba.2.2,add_zero,Nat.mod_eq_of_lt (by omega)]
  let τ := dropTape (dropTape tape (Request.rootTime n)) 1
  obtain ⟨c,ec,kc,mc,hc⟩ := Request.den_run U X Y τ b sp.req bb ha
  obtain ⟨d,ed,kd,md,_,_,hd⟩ := Request.log_run U X Y (dropTape τ (Request.denTime n)) c
    sp.req (kc.base bb) hc
  let σ := dropTape (dropTape τ (Request.denTime n)) (Request.logTime n)
  have k := kc.trans kd
  obtain ⟨z,ez,kz,mz,r16,r17,regs⟩ := setup_correct U X Y σ sp (k.base bb) hd
    ((k _ (by decide)).trans hb)
  refine ⟨z,.seq ea (.seq (.prim (.bin 25 .add 6 9)) (.seq ec (.seq ed ez))),?_,?_,r16,r17,regs⟩
  · intro j h;rw [kz _ h,k _ (by omega),kb _ h,ka _ (by omega)]
  rw [mz,md,mc];exact ma

end XYSort.RAM.BlockDraw
end

-- Solutions.BlockDrawLoop
section
namespace XYSort.RAM.BlockDraw
open Finset MS
variable {n M : ℕ} {F : Family M} {s z : Data}
variable (U : Program) (X Y : Fin n → ℝ) (tape : ℕ → Fin (radix U n))
  (w : Coins U n) (sp : Space U n) (b : Bounds n F) (i : Fin F.ℓ)
include sp in
theorem draw_step (j : Fin (count n F i)) (base : Base n s) (r : Regs n s)
    (seed : Seed w s) (idx : s.reg 13=1+j.val) (rows : s.reg 15=F.m i)
    (offset : s.reg 16=off n F i.val) :
    ∃ z, Exec U X Y tape (straight drawOps) s 7 z ∧ Stable s z 3 ∧
      ∀ a, z.mem a=if a=pool n+(off n F i.val+j.val) then (draw U b w i j).val else s.mem a := by
  have cap := cap_bound n
  have endp := b.endpos i
  have top := sp.top
  have sd := sp.seed
  have le := sp.left
  have ri := sp.right
  have rad := sp.rad
  let k : Fin (capacity n) := slot b ⟨i,j⟩
  have read : s.mem (coins n+(off n F i.val+j.val))=(w k).val := seed k
  have h0 : (1+j.val+radix U n-1)%radix U n=j.val := by
    rw [show 1+j.val+radix U n-1=j.val+radix U n by omega,Nat.add_mod_right,Nat.mod_eq_of_lt (by omega)]
  have h1 : off n F i.val+j.val < radix U n := by omega
  have h2 : coins n+(off n F i.val+j.val) < radix U n := by omega
  have h3 : pool n+(off n F i.val+j.val) < radix U n := by unfold pool; omega
  have h4 := (Nat.mod_lt (w k).val (b.pos i)).trans_le ((b.rows i).trans (by omega : n^2 ≤ radix U n))
  refine ⟨_,straight_exec U X Y drawOps tape s,?_,?_⟩
  · intro l hl; simp only [drawOps,calculate,Prim.eval,Data.write,Data.store,
      show l≠2 by omega,show l≠3 by omega,if_false]
  intro l
  simp (config:={decide:=true}) only [drawOps,calculate,Prim.eval,Data.write,Data.store,Op.eval,
    if_true,if_false,idx,base.2.1,offset,r.src,r.dst,rows,h0,read,Nat.mod_eq_of_lt h1,
    Nat.mod_eq_of_lt h2,Nat.mod_eq_of_lt h3,Nat.mod_eq_of_lt (w k).isLt,Nat.mod_eq_of_lt h4]
  rfl

include sp in
theorem draws_correct (base : Base n s) (r : Regs n s) (seed : Seed w s)
    (start : s.reg 13=1) (stop : s.reg 14=count n F i)
    (rows : s.reg 15=F.m i) (offset : s.reg 16=off n F i.val) :
    ∃ z, Exec U X Y tape draws s (10*count n F i+2) z ∧ Stable s z 13 ∧
      Frame s z (pool n+off n F i.val) (count n F i) ∧
      ∀ j, z.mem (pool n+(off n F i.val+j.val))=(draw U b w i j).val := by
  let I (t : ℕ) (a : Data) := Stable s a 13 ∧ Frame s a (pool n+off n F i.val) (count n F i) ∧
    ∀ j : Fin (count n F i), j.val<t → a.mem (pool n+(off n F i.val+j.val))=(draw U b w i j).val
  have init : I 0 s := ⟨fun _ _ => rfl,fun _ _ => rfl,fun _ h => (Nat.not_lt_zero _ h).elim⟩
  have top := sp.top
  have countle := (bounds_q sp.req.hn b i).2.2
  have step (j : ℕ) (hj : j<count n F i) (a : Data) (τ : ℕ → Fin (radix U n))
      (idx : a.reg 13=1+j) (last : a.reg 14=1+count n F i-1) (unit : a.reg 1=1) (iv : I j a) :
      ∃ v, Exec U X Y τ (straight drawOps) a 7 v ∧ v.reg 13=1+j ∧
        v.reg 14=1+count n F i-1 ∧ v.reg 1=1 ∧ I (j+1) (v.write (radix U n) 13 (1+j+1)) := by
    obtain ⟨keep,fr,done⟩ := iv
    have sa : Seed w a := seed.move sp fun _ h => fr _ (Or.inl (by unfold pool;omega))
    have ra : Regs n a := r.stays (fun j h => keep j (by omega))
    obtain ⟨v,ev,kv,mv⟩ := draw_step U X Y τ w sp b i ⟨j,hj⟩ (stable_base base keep) ra sa idx
      ((keep _ (by decide)).trans rows) ((keep _ (by decide)).trans offset)
    dsimp only at mv
    refine ⟨v,ev,(kv _ (by decide)).trans idx,(kv _ (by decide)).trans last,
      (kv _ (by decide)).trans unit,?_,?_,?_⟩
    · intro l hl
      simp only [Data.write,if_neg (show l≠13 by omega)]
      exact (kv _ (by omega)).trans (keep _ hl)
    · intro l hl
      change v.mem l=_
      rw [mv,if_neg (by omega),fr _ hl]
    · intro l hl
      change v.mem _=_
      rw [mv]
      by_cases d : l.val=j
      · obtain rfl : l=⟨j,hj⟩ := Fin.ext d
        rw [if_pos rfl]
      rw [if_neg (by omega),done l (by omega)]
  obtain ⟨z,ez,_,_,_,keep,fr,done⟩ :=
    exec_range (cur:=13) (last:=14) (one:=1) (base:=1) (m:=count n F i) U X Y tape s
      (straight drawOps) I 7 (by decide) (by decide) (by omega) (by omega)
      start (by omega) base.2.1 init step
  exact ⟨z,ez,keep,fr,fun j => done j j.isLt⟩

end XYSort.RAM.BlockDraw
end

-- Solutions.BlockDrawRow
section
namespace XYSort.RAM.BlockDraw
open Finset MS
variable {n M : ℕ} {F : Family M} {s z : Data}
def rowTime (m : ℕ) := 13+((10*m+2)+1)

variable (U : Program) (X Y : Fin n → ℝ) (tape : ℕ → Fin (radix U n))
  (w : Coins U n) (sp : Space U n) (b : Bounds n F) (i : Fin F.ℓ)
include sp b in
theorem prepare_correct (base : Base n s) (r : Regs n s) (src : Input n F s)
    (idx : s.reg 17=1+i.val) (offset : s.reg 16=off n F i.val) :
    ∃ z, Exec U X Y tape (straight prepare) s 13 z ∧ Stable s z 15 ∧
      z.reg 13=1 ∧ z.reg 14=count n F i ∧ z.reg 15=F.m i ∧
      ∀ a, z.mem a=if a=lens n+i.val then count n F i else
        if a=out n+i.val then pool n+off n F i.val else s.mem a := by
  have cap := cap_bound n
  have endp := b.endpos i
  have top := sp.top
  have le := sp.left
  have ri := sp.right
  have rad := sp.rad
  have num := b.num
  obtain ⟨q1,q2,q3⟩ := bounds_q sp.req.hn b i
  have h0 : (1+i.val+radix U n-1)%radix U n=i.val := by
    rw [show 1+i.val+radix U n-1=i.val+radix U n by omega,Nat.add_mod_right,Nat.mod_eq_of_lt (by omega)]
  have h1 : sizes n+i.val < radix U n := by omega
  have h2 : sizes n+n^2+i.val < radix U n := by omega
  have h3 : pool n+off n F i.val < radix U n := by unfold pool; omega
  have h4 : out n+i.val < radix U n := by omega
  have h5 : lens n+i.val < radix U n := by unfold lens; omega
  have h6 : F.m i < radix U n := by have := b.rows i; omega
  have h7 : F.q i < radix U n := by omega
  have h8 : F.q i * Hpar n < radix U n := by omega
  have h9 : F.q i * Hpar n * ell n^2 < radix U n := q3.trans_lt (by omega)
  have h10 : 1 < radix U n := by omega
  refine ⟨_,straight_exec U X Y prepare tape s,?_,?_⟩
  · intro l hl; simp only [prepare,calculate,Prim.eval,Data.write,Data.store,
      show l≠2 by omega,show l≠3 by omega,show l≠4 by omega,
      show l≠13 by omega,show l≠14 by omega,show l≠15 by omega,if_false]
  simp (config:={decide:=true}) only [prepare,calculate,Prim.eval,Data.write,Data.store,Op.eval,
    if_true,if_false,idx,base.2.1,offset,r.dst,r.ptr,r.lens,r.rows,r.cols,r.log,r.root,
    src.rows i,src.cols i,h0,Nat.mod_eq_of_lt h1,Nat.mod_eq_of_lt h2,Nat.mod_eq_of_lt h3,
    Nat.mod_eq_of_lt h4,Nat.mod_eq_of_lt h5,Nat.mod_eq_of_lt h6,Nat.mod_eq_of_lt h7,
    Nat.mod_eq_of_lt h8,Nat.mod_eq_of_lt h9,Nat.mod_eq_of_lt h10,count,blockSampleCount,
    true_and,implies_true]

include sp in
set_option maxHeartbeats 680000 in
theorem row_correct (base : Base n s) (r : Regs n s) (seed : Seed w s) (src : Input n F s)
    (idx : s.reg 17=1+i.val) (offset : s.reg 16=off n F i.val) :
    ∃ z, Exec U X Y tape row s (rowTime (count n F i)) z ∧ Stable s z 16 ∧
      z.reg 16=off n F (i.val+1) ∧ Frame s z (out n) (3*n^2) ∧
      Produced (draw U b w) z i ∧
      ∀ j, j < i → Produced (draw U b w) s j → Produced (draw U b w) z j := by
  have cap := cap_bound n
  have endp := b.endpos i
  have top := sp.top
  have num := b.num
  obtain ⟨a,ea,ka,start,stop,rows,ma⟩ :=
    prepare_correct U X Y tape sp b i base r src idx offset
  have sa : Seed w a := seed.move sp (fun l h => by
    rw [ma,if_neg (by unfold lens;omega),if_neg (by omega)])
  have offa := (ka _ (by decide)).trans offset
  obtain ⟨v,ev,kv,fr,written⟩ :=
    draws_correct U X Y (dropTape tape 13) w sp b i (stable_base base ka)
      (r.stays (fun j h => ka _ (by omega))) sa start stop rows offa
  let z := v.write (radix U n) 16 (v.reg 16+v.reg 14)
  have offsetZ : z.reg 16=off n F (i.val+1) := by
    change (v.reg 16+v.reg 14)%radix U n=_
    rw [kv _ (by decide),kv _ (by decide),offa,stop,off_next,Nat.mod_eq_of_lt (by omega)]
  refine ⟨z,.seq ea (.seq ev (.prim (.bin 16 .add 16 14))),?_,offsetZ,?_,?_,?_⟩
  · intro j h
    simp only [z,Data.write,show j≠16 by omega,if_false]
    exact (kv j (by omega)).trans (ka j (by omega))
  · intro j hj
    change v.mem j=_
    rw [fr j (by unfold pool;omega),ma,if_neg (by unfold lens;omega),if_neg (by omega)]
  · refine ⟨?_,?_,written⟩
    · change v.mem _=_
      rw [fr _ (Or.inl (by unfold pool;omega)),ma,if_neg (by unfold lens;omega),if_pos rfl]
    · change v.mem _=_
      rw [fr _ (Or.inl (by unfold pool lens;omega)),ma,if_pos rfl]
  · intro j hj old
    have lt := Fin.lt_def.mp hj
    have le := off_mono n F (show j.val+1 ≤ i.val from hj)
    rw [off_next] at le
    obtain ⟨ptr,len,inside⟩ := old
    refine ⟨?_,?_,?_⟩
    · change v.mem _=_
      rw [fr _ (Or.inl (by unfold pool;omega)),ma,if_neg (by unfold lens;omega),if_neg (by omega),ptr]
    · change v.mem _=_
      rw [fr _ (Or.inl (by unfold pool lens;omega)),ma,if_neg (by omega),
        if_neg (by unfold lens;omega),len]
    · intro l
      have hl : l.val < count n F j := l.isLt
      change v.mem _=_
      rw [fr _ (Or.inl (by omega)),ma,if_neg (by unfold pool lens;omega),
        if_neg (by unfold pool;omega),inside]

end XYSort.RAM.BlockDraw
end

-- Solutions.BlockDraw
section
namespace XYSort.RAM.BlockDraw
open MS Finset
set_option exponentiation.threshold 1100
variable {n M : ℕ} {F : Family M} {s z : Data}
def cost (n : ℕ) (F : Family M) (i : ℕ) :=
  if h : i<F.ℓ then rowTime (count n F ⟨i,h⟩) else 0

theorem scan_time (k : ℕ) (hk : k ≤ F.ℓ) :
    rangeCost (cost n F) k = 19*k+10*off n F k := by
  induction k with
  | zero => simp [rangeCost,off_zero]
  | succ k ih =>
    have h : k<F.ℓ := hk
    rw [rangeCost_succ,ih (by omega),cost,dif_pos h]
    have eq := off_next n F ⟨k,h⟩
    dsimp only at eq
    rw [eq];unfold rowTime;omega

theorem sample_correct (U : Program) (X Y : Fin n → ℝ) (tape : ℕ → Fin (radix U n))
    (w : Coins U n) (sp : Space U n) (b : Bounds n F) (hn : 2^1000≤n)
    (base : Base n s) (src : Input n F s) (seed : Seed w s) :
    ∃ u ≤ 5000*n^2, ∃ z, Exec U X Y tape sample s u z ∧ Stable s z 25 ∧
      Frame s z (out n) (3*n^2) ∧ ∀ i, Produced (draw U b w) z i := by
  obtain ⟨a,ea,ka,ma,start,r17,regs⟩ := init_correct U X Y tape sp hn base
  have top := sp.top
  have num := b.num
  let I (k : ℕ) (y : Data) :=
    Stable a y 17 ∧ Frame s y (out n) (3*n^2) ∧ y.reg 16=off n F k ∧
    ∀ i : Fin F.ℓ, i.val<k → Produced (draw U b w) y i
  have init0 : I 0 a := ⟨fun _ _ => rfl,fun _ _ => congrFun ma _,start.trans (off_zero _ _).symm,
    fun _ h => (Nat.not_lt_zero _ h).elim⟩
  have step (j : ℕ) (hj : j<F.ℓ) (y : Data) (τ : ℕ → Fin (radix U n))
      (idx : y.reg 17=1+j) (last : y.reg 38=1+F.ℓ-1) (unit : y.reg 1=1) (iv : I j y) :
      ∃ t v, Exec U X Y τ row y t v ∧ 0≤t ∧ t≤cost n F j ∧
        v.reg 17=1+j ∧ v.reg 38=1+F.ℓ-1 ∧ v.reg 1=1 ∧
        I (j+1) (v.write (radix U n) 17 (1+j+1)) := by
    obtain ⟨ky,fr,offy,done⟩ := iv
    have sy := seed.move (z:=y) sp (fun _ h => fr _ (.inl h))
    have srcy := src.move (z:=y) sp b ((ky _ (by decide)).trans (ka _ (by decide)))
      (fun _ h => fr _ (.inl h))
    have by' := stable_base (stable_base base ka) ky
    obtain ⟨v,ev,kv,offv,fv,ok,old⟩ :=
      row_correct U X Y τ w sp b ⟨j,hj⟩ by' (regs.stays ky) sy srcy idx offy
    refine ⟨_,v,ev,Nat.zero_le _,by rw [cost,dif_pos hj],(kv _ (by decide)).trans idx,
      (kv _ (by decide)).trans last,(kv _ (by decide)).trans unit,?_,
      fun l h => (fv _ h).trans (fr _ h),offv,?_⟩
    · intro l hl
      simp only [Data.write,show l≠17 by omega,if_false]
      exact (kv l (by omega)).trans (ky _ hl)
    · intro i hi
      change Produced _ v _
      rcases lt_or_eq_of_le (Nat.le_of_lt_succ hi) with h|h
      · exact old i h (done i h)
      · rw [show i=⟨j,hj⟩ from Fin.ext h];exact ok
  have stop := (ka 38 (by decide)).trans src.length
  obtain ⟨t,z,ez,_,bound,_,_,_,kz,fz,_,done⟩ :=
    exec_range_bounds (cur:=17) (last:=38) (one:=1) (base:=1) (m:=F.ℓ) U X Y
      (dropTape tape (initTime n)) a row I (fun _ => 0) (cost n F)
      (by decide) (by decide) (by omega) (by omega) r17 (by omega)
      (stable_base base ka).2.1 init0 step
  rw [scan_time _ le_rfl,off_end] at bound
  have budget := b.fits
  have cap := cap_bound n
  have ct := init_bound sp.req.hn
  have small := sp.req.small
  have large := sp.large
  refine ⟨initTime n+t,by omega,z,.seq ea ez,?_,fz,fun i => done i i.isLt⟩
  exact fun j h => (kz _ (by omega)).trans (ka _ h)

theorem reliable (U : Program) (sp : Space U n) (b : Bounds n F) (hn : 2^1000≤n)
    (hf : 70 ≤ U.factor) (B : Finset (F.Tape n))
    (bound : (B.card:ℝ)/Fintype.card (F.Tape n) ≤ 1/(n:ℝ)^8) :
    ∃ bad : Finset (Coins U n), (bad.card:ℝ)/Fintype.card (Coins U n) ≤ 2/(n:ℝ)^8 ∧
      ∀ w ∉ bad, ∀ (X Y : Fin n → ℝ) (tape : ℕ → Fin (radix U n)) (s : Data),
      Base n s → Input n F s → Seed w s →
      ∃ u ≤ 5000*n^2, ∃ z, Exec U X Y tape sample s u z ∧ Stable s z 25 ∧
        Frame s z (out n) (3*n^2) ∧ ∃ y ∉ B, ∀ i, Produced y z i := by
  obtain ⟨bad,hb,ok⟩ := probability U b hf (by have := sp.large; omega) B
  refine ⟨bad,hb.trans ((add_le_add_left bound _).trans_eq (by ring)),?_⟩
  intro w hw X Y tape s base src seed
  obtain ⟨t,ht,z,ez,kz,fz,all⟩ := sample_correct U X Y tape w sp b hn base src seed
  exact ⟨t,ht,z,ez,kz,fz,_,ok w hw,all⟩

end XYSort.RAM.BlockDraw
end

-- Solutions.ColFamily
section
namespace XYSort.RAM.Cut.Columns
open Finset Blocks Signed Filter
variable {n M k : ℕ} {P Q : Fin M → IndexPair n} {good : Finset (Fin M)} {G : Finset (Fin M)}
theorem ofPlan {I : Type} (n : ℕ) (A : Plan M I) (c : Fin M → I → ℤ)
    (R : RowPartition (A.kept n (Hpar n) good) (A.block (Hpar n)) k) :
    (family n A c R).OfPlan A n (Hpar n) digitRounds good c := ⟨_,R,rfl⟩

theorem reduced {q : ℕ} {g : Fin M → Fin q → ℤ} {c : Fin M → G → ℤ}
    (hn : 0 < n) (hl : M - good.card ≤ 2 * groupLoss n (matchingCount n))
    {A : Plan M G} (h : Valid A n (Hpar n) (digitDepth n) digitRounds good Subtype.val g c)
    (size : q + Fintype.card G < n^50)
    (mass : ∀ t ∈ good, Forest.mass (c t) ≤ n^4)
    (causal : ∀ t ∈ good, ∀ i : G, c t i ≠ 0 → i.val ≤ t)
    (lists : ∀ (u : Fin q → ℤ) (d : G → ℤ),
      ∃ A B : Fin n → ℤ, (∀ j, 0 ≤ A j ∧ 0 ≤ B j) ∧ Function.Injective (val A B) ∧
      ∀ i, 0 < Forest.eval (fun j => (u j:ℝ)) (g i) +
        Forest.eval (fun j => (d j:ℝ)) (c i) → sumRank A B (Q i) < sumRank A B (P i))
    {l : ℕ} (R : RowPartition (A.kept n (Hpar n) good) (A.block (Hpar n)) l) :
    (family n A c R).Reduces P Q := by
  let S := A.kept n (Hpar n) good
  have hl' : l≤S.card := by
    rw [←R.size]
    simpa using (sum_le_sum (s:=univ) (f:=fun _ => (1:ℕ)) (g:=R.m) (fun i _ => R.pos i))
  let D : Family M := ⟨l,R.m,fun i => (A.cols (Hpar n) digitRounds (R.id i)).card,
    R.row,fun i j => A.matrix (Hpar n) digitRounds (R.id i) c (R.row i j)⟩
  have hM : S.card ≤ M := by simpa using card_le_univ S
  have hg : good.card ≤ M := by simpa using card_le_univ good
  have mem (i j) := mem_sdiff.mp (R.mem i j)
  change D.Reduces P Q
  refine ⟨hl'.trans hM,R.size.le.trans hM,R.pos,?_,?_,?_⟩
  · intro i
    let j : Fin (R.m i) := ⟨0,R.pos i⟩
    exact h.cols_pos (mem i j).1 (mem i j).2 (R.label i j)
  · intro i
    obtain ⟨x,hx⟩ := h.unit_margin (R.id i)
    exact ⟨x,fun j => hx _ (mem i j).1 (mem i j).2 (R.label i j)⟩
  · intro x
    obtain ⟨u,d,lift⟩ := h.restore_matrix hn size mass causal R x
    obtain ⟨X,Y,nonneg,inj,model⟩ := lists u d
    have ok : ∀ i j, j ∉ D.errors x i → sumRank X Y (Q (R.row i j)) <
        sumRank X Y (P (R.row i j)) := by
      intro i j hj
      apply model
      apply lift i j
      exact le_of_not_gt (fun lt => hj (mem_filter.mpr ⟨mem_univ j,lt⟩))
    refine ⟨X,Y,nonneg,inj,ok,?_⟩
    let wrong := fun t => ¬ sumRank X Y (Q t) < sumRank X Y (P t)
    have cover : univ.filter wrong ⊆ (univ \ good) ∪ A.lost n (Hpar n) good ∪ S.filter wrong := by
      intro t ht
      by_cases f : t ∈ good
      · by_cases cut : t ∈ A.lost n (Hpar n) good
        · exact mem_union_left _ (mem_union_right _ cut)
        · exact mem_union_right _ (mem_filter.mpr ⟨mem_sdiff.mpr ⟨f,cut⟩,(mem_filter.mp ht).2⟩)
      · exact mem_union_left _ (mem_union_left _ (mem_sdiff.mpr ⟨mem_univ _,f⟩))
    apply (cover_loss _ _ _ cover).trans
    refine Nat.add_le_add (Nat.add_le_add hl
      (h.loss.trans (Nat.div_le_div_right (Nat.mul_le_mul_right _ hg)))) ?_
    rw [R.count wrong]
    apply sum_le_sum
    intro i _
    apply card_le_card
    intro j hj
    by_contra e
    exact (mem_filter.mp hj).2 (ok i j e)

end XYSort.RAM.Cut.Columns
end

-- Solutions.PivotGramRaw
section
namespace XYSort.RAM.PJ.GP
open Matrix Finset MS Pivot.Project
variable {n q p a b k N : ℕ} [NeZero p] {s v : Data}
omit [NeZero p] in
theorem span_row (q : ℕ) (i : Fin k) : i.val*q+q≤k*q := by
  rw [← Nat.succ_mul];exact Nat.mul_le_mul_right _ i.isLt

end XYSort.RAM.PJ.GP
end

-- Solutions.PivotGramRAM
section
namespace XYSort.RAM.PJ.GP
open FP MS Matrix Cross Signed Gap.OpMap
variable {n q M k w b a d : ℕ}
theorem cell_end (i : Fin k) (j : Fin q) (a w : ℕ) :
    a+i.val*(q*w)+j.val*w+w≤a+k*q*w := by
  have le : i.val*q+j.val+1≤k*q :=
    (show i.val*q+j.val+1≤ i.val*q+q by omega).trans (span_row q i)
  calc
    _ = a+(i.val*q+j.val+1)*w := by ring
    _ ≤ _ := Nat.add_le_add_left (Nat.mul_le_mul_right _ le) _

end XYSort.RAM.PJ.GP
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

-- Solutions.GramArchive
section
namespace XYSort.RAM.FP.GB
open MS Stack GramBatch Filter
variable {S : Fast.Scheme} {K k n q M : ℕ} {s z : Data} {U : Program}
open Finset Signed Gap.OpMap Matrix WLS Cross GapQueries
variable {tag : Fin M → Fin (matchingCount n)} {P Q : Fin M → IndexPair n}
    {L : Vertex n → Fin q → ℤ} {J : Finset (Fin M)} {W m : ℕ}
noncomputable section
def CoreFrame (n : ℕ) (s z : Data) :=
  ∀ j, j<20*n^5 ∨ 100*n^5≤j ∧ j<102*n^5 ∨
    300*n^5≤j ∧ j<302*n^5 ∨ 312*n^5≤j ∧ j<313*n^5 → z.mem j=s.mem j

theorem Backup.move (b : Backup n W m s tag P Q L J) (hn : 5000≤n) (hm : M≤n^2)
    (f : CoreFrame n s z) : Backup n W m z tag P Q L J := by
  obtain ⟨p1,p2,p3,p4,_⟩ := cap_powers hn
  refine ⟨(f _ (by omega)).trans b.width,(f _ (by omega)).trans b.depth,?_,?_,?_,b.size,b.areas⟩
  · apply b.compiled.copy (by omega) hm
    · intro i hi;exact f _ (by omega)
    · intro i hi bi;unfold sizePtr at bi;exact f _ (by omega)
    · intro i hi bi;unfold sizePtr at bi;exact f _ (by omega)
  · intro i j t ht
    have cell := PJ.GP.cell_end i j (312*n^5) W
    have le := b.areas
    rw [f _ (by omega)]
    exact b.target i j t ht
  · intro i hi t ht
    have le := (Nat.mul_le_mul_right W (Nat.add_le_add_right hi 1)).trans b.size
    rw [add_mul,one_mul] at le
    rw [f _ (by omega)]
    exact b.dets i hi t ht

end
end XYSort.RAM.FP.GB
end

-- Solutions.ColCanonical
section
namespace XYSort.RAM.Cut
open MS Finset Blocks
variable {n M : ℕ} {s : Data} {good : Finset (Fin M)} {G : Type} {B : Plan M G}
def Fixed (n : ℕ) (A : Plan M G) (good : Finset (Fin M)) :=
  ∀ i∈A.kept n (Hpar n) good, A.block (Hpar n) i < A.N

theorem fixed_of_input {R : ℕ} (h : RowInput n B.N R good B.bin s) : Fixed n B good :=
  fun i hi => (number_bound _ _).trans_lt (h.bound i (mem_sdiff.mp hi).1)

variable (A : Program) (X Y : Fin n → ℝ) (tape : ℕ → Fin (radix A n))
set_option maxHeartbeats 1900000 in
theorem arrange_fixed (h : Fixed n B good) (sp : Size n M B.N (radix A n)) (ha : 70≤A.factor) (base : Base n s)
    (rows : s.reg 34=M) (count : s.reg 36=B.N) (per : s.reg 37=Hpar n) (log : s.reg 38=ell n)
    (period : s.reg 39=B.r) (input : RowInput n B.N (radix A n) good B.bin s)
    (result : Result s n B.N B.W good B.bin)
    (fresh : ∀ j, 237*n^5≤j → j<244*n^5 → s.mem j=0) :
    ∃ k ≤ 100*n^2, ∃ z, Exec A X Y tape arrange s k z ∧ ActKeep s z 31 ∧
      RowFrame n s z ∧ Arranged n z B good ∧ PartitionAt z n (partition h) := by
  have mid := sp.mid
  have lim := sp.hb
  have small := sp.hm
  have h₀ := sp.hn
  have h₁ := sp.sq
  have h₂ := sp.small
  have big : 10*n^60<radix A n := by
    have h : 10*n^60≤n^61 := by rw [pow_succ' n 60];exact Nat.mul_le_mul_right _ (by omega)
    exact h.trans_lt (radix_power_lt A n (by omega))
  have hq : B.r<Hpar n := period.symm.trans_lt result.min.1
  obtain ⟨v,ev,sv,mv,rv⟩ := setup_run A X Y tape sp base rows count per log
  have tab : Tables v n B.N B.W :=
    ⟨by rw [mv];exact result.tables.forward,by rw [mv];exact result.tables.backward,result.tables.fits⟩
  let τ := dropTape tape 21
  obtain ⟨t,ht,a,ea,sa,ma,ends⟩ := boundaries_run A X Y τ sp big rv tab
    ((sv 39 (by decide)).trans period) hq
  have ex : ∀ j<B.N, a.mem (localEnd n j)=blockOf B.N (B.cuts (Hpar n)) j := ends
  let σ := dropTape τ t
  obtain ⟨u,hu,d,ed,sd,md,nums⟩ := numbers_run A X Y σ sp (rv.move sa) ex (by
    rw [ma _ (by omega),mv,fresh _ (by omega) (by omega)])
  have df (j) (hj : j<236*n^5 ∨ 237*n^5≤j ∧ j<243*n^5 ∨ 244*n^5≤j) : d.mem j=s.mem j := by
    rw [md _ (by omega),ma _ (by omega),mv]
  have packInput : PackInput d n B.N (radix A n) B.r good (B.lost n (Hpar n) good) B.bin
      (B.cuts (Hpar n)) := by
    refine ⟨input.move sp (fun j hj => df _ (by omega)),?_,nums⟩
    intro i
    rw [df _ (by have := flag_lt sp hq i.isLt;omega)]
    have e := result.flags i
    rw [period] at e
    exact e
  have rd := (rv.move sa).move sd
  obtain ⟨p,hp,c,ec,sc,packed⟩ := pack_run A X Y (dropTape σ u) sp rd
    ((sd 39 (by decide)).trans ((sa 39 (by decide)).trans ((sv _ (by decide)).trans period))) hq
    packInput (fun j lo hi => (df _ (by omega)).trans (fresh _ lo (by omega)))
  have bc : Base n c := ⟨(sc _ (by decide)).trans rd.base.1,(sc _ (by decide)).trans rd.base.2.1,
    (sc _ (by decide)).trans rd.base.2.2⟩
  obtain ⟨k,hk,z,ez,sz,mz,part⟩ := act_run A X Y (dropTape (dropTape σ u) p) sp bc
    ((sc 36 (by decide)).trans rd.count) packed packInput.bound
  refine ⟨21+(t+(u+(p+k))),by omega,z,.seq ev (.seq ea (.seq ed (.seq ec ez))),?_,?_,⟨?_,?_,
    _,partition packInput.bound,part,fun i => (activeID _ _ _ i).isLt⟩,part⟩
  · intro j hj ne
    rw [sz _ (by omega) ne,sc _ hj,sd _ (by omega),sa _ (by omega),sv _ hj]
  · intro j h₁ h₂
    rw [mz _ h₁ (by omega),packed.frame _ (by omega),df _ (by omega)]
  · intro i hi
    have h : 236*n^5≤localEnd n i ∧ localEnd n i<237*n^5 := by unfold localEnd;omega
    rw [mz _ (by omega) (by omega),packed.frame _ (by omega),md _ (by omega),ex _ hi]
  · intro i hi
    have h : 243*n^5≤numberAddr n i := by unfold numberAddr;omega
    rw [mz _ (by omega) (by omega),packed.frame _ (by omega),nums _ hi]

end XYSort.RAM.Cut
namespace XYSort.RAM.Cut.Columns
open MS Finset Blocks Events
open scoped Classical
variable {M n R : ℕ} {F J good : Finset (Fin M)} {δ : Fin M → ℝ} {s z : Data}
    {L : Bins.Layout (Bins.enumTimes F) δ}
    {rep : ∀ b, ℕ → Fin (L.sizes b) → Fin (L.sizes b)}
    {α : Fin M → Fin M → ℚ} {w : J → ℕ} {r : ℕ}
local notation "B" => (Bins.plan L α w rep r)
local notation "E" => (event L rep J (Plan.cuts B (Hpar n)))
variable (A : Program) (X Y : Fin n → ℝ) (tape : ℕ → Fin (radix A n))
set_option maxHeartbeats 1900000 in
theorem canonical_run (sp : Size n M L.N (radix A n)) (hn : 2502≤n) (ha : 70≤A.factor)
    (base : Base n s) (rows : s.reg 34=M) (per : s.reg 37=Hpar n) (log : s.reg 38=ell n)
    (period : s.reg 39=r) (sub : J⊆F)
    (built : Bins.Built n s L) (reps : Bins.Reps n s L rep)
    (pivot : ∀ t : Fin M, s.mem (28*n^5+t.val)<radix A n ∧ (s.mem (28*n^5+t.val)≠0 ↔ t∈J))
    (input : RowInput n L.N (radix A n) good L.bin s)
    (result : Result s n L.N (W L.bin w) good L.bin)
    (fresh : ∀ j, 237*n^5≤j → j<247*n^5 → s.mem j=0) :
    ∃ t ≤ 93200*n^2, ∃ z, Exec A X Y tape command s t z ∧ ActKeep s z 31 ∧
      Outside n s z ∧ Tables n z B good ∧ Canonical n z B good ∧
        Stored z n E ((E).stage (F.card*2501)) z.mem := by
  have h : Fixed n B good := fixed_of_input input
  have hm : F.card≤n^2 := (card_le_univ _).trans ((Fintype.card_fin _).le.trans sp.hm)
  have mid := sp.mid
  have lim := sp.hb
  obtain ⟨t,ht,v,ev,sv,fv,arr,part⟩ := arrange_fixed («B»:=B) A X Y tape h sp ha base rows
    built.boundary.1.count per log period input result (fun j lo hi => fresh j lo (by omega))
  have bv : Base n v := ⟨(sv _ (by decide) (by decide)).trans base.1,
    (sv _ (by decide) (by decide)).trans base.2.1,(sv _ (by decide) (by decide)).trans base.2.2⟩
  have inp := after_arrange sp hn built reps pivot fv arr
  have ids : ∀ i, (partition h).id i<L.N := fun i => (activeID _ _ _ i).isLt
  obtain ⟨u,hu,z,ez,sz,fz,pz,store,counts⟩ := active_run A X Y (dropTape tape t) sp hn hm bv
    ((sv _ (by decide) (by decide)).trans built.count) inp part ids
    (fun j lo hi => (fv j (by omega) (by omega)).trans (fresh _ (by omega) hi))
  have bc := column_count (L:=L) (α:=α) (w:=w) (r:=r) (rep:=rep) (n:=n) sub
  refine ⟨t+u,by omega,z,.seq ev ez,fun j hj ne => (sz _ hj).trans (sv _ hj ne),?_,
    ⟨?_,?_,fun b hb => (store.size _ hb).trans (bc b),
    ⟨_,partition h,pz,ids,fun i => (counts i).trans (bc _)⟩⟩,⟨h,pz,ids,fun i => (counts i).trans (bc _)⟩,store⟩
  · intro j lo hi;exact (fz _ (by omega) (by omega)).trans (fv _ (by omega) (by omega))
  · intro i hi
    change i<L.N at hi
    exact (fz _ (by unfold localEnd;omega) (by unfold localEnd;omega)).trans (arr.ends _ hi)
  · intro i hi
    change i<L.N at hi
    exact (fz _ (by unfold numberAddr;omega) (by unfold numberAddr;omega)).trans (arr.ids _ hi)

end XYSort.RAM.Cut.Columns
namespace XYSort.RAM.Cut.Columns
open MS Finset Blocks
variable {M n : ℕ} {P Q : Fin M → IndexPair n}
set_option exponentiation.threshold 1100
theorem generalizes_shuffle {D : Family M} (e : D.Order) {y : D.Tape n}
    (h : Generalizes D n y) : Generalizes (D.shuffle e) n y := by
  intro x hx
  simpa only [Family.errors_shuffle] using h _ ((D.meets_shuffle e x y).mp hx)

set_option maxHeartbeats 1100000 in
theorem draw_fixed (U : Program) (sp : BlockDraw.Space U n) (draw : DrawOK n)
    (hn : 2^1000≤n) (hf : 70≤U.factor) (hm : M≤n^2)
    {D : Family M} (rd : D.Reduces P Q) (sz : (∑ i, D.q i)≤30002*n) :
    BlockDraw.Bounds n D ∧
    ∃ bad : Finset (BlockDraw.Coins U n),
      (bad.card:ℝ)/Fintype.card (BlockDraw.Coins U n) ≤ 2/(n:ℝ)^8 ∧
      ∀ w ∉ bad, ∀ (e : D.Order) (X Y : Fin n → ℝ) (tape : ℕ → Fin (radix U n)),
      ∀ s, Base n s → BlockDraw.Input n (D.shuffle e) s → BlockDraw.Seed w s →
      ∃ u ≤ 5000*n^2, ∃ z, Exec U X Y tape BlockDraw.sample s u z ∧ Stable s z 25 ∧
        MS.Frame s z (BlockDraw.out n) (3*n^2) ∧
        ∃ y : D.Tape n, Generalizes (D.shuffle e) n y ∧ ∀ i, BlockDraw.Produced y z i := by
  have b := draw.fit hm rd sz
  obtain ⟨B,bound,gen⟩ := draw.gen hm rd
  obtain ⟨bad,hb,run⟩ := BlockDraw.reliable U sp b hn hf B bound
  refine ⟨b,bad,hb,?_⟩
  intro w hw e X Y tape s base src seed
  obtain ⟨u,hu,z,ez,sz,mz,y,hy,out⟩ := run w hw X Y tape s base ⟨src.length,src.rows,src.cols⟩ seed
  exact ⟨u,hu,z,ez,sz,mz,y,generalizes_shuffle e (gen y hy),out⟩

end XYSort.RAM.Cut.Columns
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
theorem SurveyFrame.seed (f : SurveyFrame n s z) (hn : 5000≤n) {v : BlockDraw.Coins U n}
    (seed : BlockDraw.Seed v s) : BlockDraw.Seed v z := by
  obtain ⟨p1,p2,p3,p4,_⟩ := cap_powers hn
  intro i
  have hi := i.isLt
  unfold BlockDraw.capacity BlockDraw.cut at hi
  exact (f _ (by unfold BlockDraw.coins BlockDraw.cut;omega)).trans (seed i)

theorem Planned.input (p : Planned S H s z tag P Q D T hp G J α L)
    (old : Recovered U s B D T hp G J α) (hn : 5000≤n) (hm : M≤n^2) :
    RowInput n L.N (radix U n) (goodRows tag P Q D T hp) L.bin z := by
  obtain ⟨p1,p2,p3,p4,_⟩ := cap_powers hn
  refine ⟨?_,?_,p.valid.rowBin,fun i _ => p.built.boundary.2.1 i⟩
  · intro i;rw [p.frame _ (by omega)];exact old.status i
  · intro i;rw [p.frame _ (by omega)];exact old.fits i

theorem move_layout {F : Finset (Fin M)} {L : Bins.Layout (Bins.enumTimes F) δ}
    {rep : ∀ b, ℕ → Fin (L.sizes b) → Fin (L.sizes b)} (sp : Bins.Space U n M F.card)
    (h : Bins.Built n s L) (d : Bins.Reps n s L rep) (r35 : z.reg 35=s.reg 35)
    (r36 : z.reg 36=s.reg 36) (mem : ∀ j, 214*n^5≤j → j<224*n^5 → z.mem j=s.mem j) :
    Bins.Built n z L ∧ Bins.Reps n z L rep := by
  obtain ⟨index,all,ptr⟩ := h.boundary
  have size := L.size
  have fifth := sp.fifth
  have third := sp.third
  have rows := sp.rows
  have len := sp.len
  have hn := sp.hn
  have sm := sp.small
  have rep' : Bins.Reps n z L rep := by
    refine ⟨?_,d.count,d.error⟩
    intro b t ht i
    obtain ⟨lo,hi⟩ := Bins.record_range sp (L.rank b i)
    rw [mem _ (by omega) (by unfold digitRounds at ht;omega)]
    exact d.pointer _ _ ht i
  refine ⟨⟨r35.trans h.count,⟨h.list.sorted,?_,?_,?_⟩,
    ⟨⟨r36.trans index.count,?_,?_,?_⟩,?_,?_⟩,?_⟩,rep'⟩
  · intro i;exact (mem _ (by omega) (by omega)).trans (h.list.times i)
  · intro i;exact (mem _ (by omega) (by omega)).trans (h.list.inverse i)
  · intro i hi;exact (mem _ (by omega) (by omega)).trans (h.list.absent i hi)
  · intro i;exact (mem _ (by omega) (by omega)).trans (index.bins i)
  · intro b hb;exact (mem _ (by omega) (by omega)).trans (index.start b hb)
  · intro b hb;exact (mem _ (by omega) (by omega)).trans (index.stop b hb)
  · intro t;exact (mem _ (by omega) (by omega)).trans (all t)
  · intro i;exact (mem _ (by omega) (by omega)).trans (ptr i)
  · intro b;exact ⟨rep b,rep'.pointer b,rep'.count b,rep'.error b⟩

theorem survey_frame (hn : 5000≤n) (f : PlanFrame n s v) (g : Cut.Columns.Outside n v z) :
    SurveyFrame n s z ∧ CoreFrame n v z := by
  obtain ⟨p1,p2,p3,p4,_⟩ := cap_powers hn
  refine ⟨?_,fun j h => g j (by omega) (by omega)⟩
  intro j h
  exact (g _ (by omega) (by omega)).trans (f _ (by omega))

set_option maxHeartbeats 1600000 in
theorem Planned.arrange (p : Planned S H s v tag P Q D T hp G J α L)
    (old : Recovered U s B D T hp G J α) (ph : Phase S H n U) (hm : M≤n^2)
    (X Y : Fin n → ℝ) (tape : ℕ → Fin (radix U n)) :
    ∃ t≤93200*n^2, ∃ z, Exec U X Y tape Cut.Columns.command v t z ∧
      ∃ e, Surveyed S H s z tag P Q D T hp G J α L e := by
  have hn := ph.big
  obtain ⟨p1,p2,p3,p4,p5,_⟩ := cap_powers hn
  have count : (G∪J).card≤M := by simpa using card_le_univ (G∪J)
  have room := Cut.size U ph.factor (by omega) hm (L.size.trans (count.trans hm)) ph.win
  have sub : J⊆G∪J := subset_union_right
  have piv (i : Fin M) : v.mem (28*n^5+i.val)<radix U n ∧ (v.mem (28*n^5+i.val)≠0 ↔ i∈J) := by
    rw [p.frame _ (by omega)]
    exact old.marks.pivot i
  obtain ⟨t,ht,z,ez,kz,fz,tables,can,stored⟩ :=
    canonical_run (α:=α) U X Y tape room (by omega) ph.factor p.base p.rows p.per p.log
      p.result.fixed sub p.built p.rep piv (p.input old hn hm) p.result
      (fun j hj lj => (p.frame _ (by omega)).trans
        (old.fresh _ (by omega) (by omega) (by omega) (by omega)))
  obtain ⟨e,ne⟩ := numbering (L:=L) (α:=α) (w:=formWeights tag P Q D T hp J) (r:=chosenPeriod n L
    (formWeights tag P Q D T hp J) (goodRows tag P Q D T hp)) (rep:=reps n L) sub stored
  have frames := survey_frame hn p.frame fz
  have keep := p.keep.move hn hm frames.2
  have base : Base n z := ⟨(kz _ (by decide) (by decide)).trans p.base.1,
    (kz _ (by decide) (by decide)).trans p.base.2.1,(kz _ (by decide) (by decide)).trans p.base.2.2⟩
  have sp := Bins.space_of ph.factor hn hm count
  have st (j) (a : 214*n^5≤j) (b : j<224*n^5) := fz j (by omega) (by omega)
  obtain ⟨build,rep⟩ := move_layout sp p.built p.rep (kz _ (by decide) (by decide))
    (kz _ (by decide) (by decide)) st
  exact ⟨t,ht,z,ez,e,base,(kz _ (by decide) (by decide)).trans p.rows,
    frames.1,keep,build,rep,fun i hi => (fz _ (by omega) (by have := L.size;omega)).trans
      (p.result.weights i hi),tables,ne,can⟩

end
end XYSort.RAM.Request
end

-- Solutions.GramFetch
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
def FetchKeeps (s z : Data) := ∀ j, j<2 ∨ j=9 ∨ (4<j ∧ j≠81 ∧ j≠140 ∧ j≠141 ∧ j≠147 ∧ j≠172) →
    z.reg j=s.reg j

set_option maxHeartbeats 1600000 in
theorem fetchGram_run (U : Program) (X Y : Fin n → ℝ) (tape : ℕ → Fin (radix U n))
    (ph : Phase S H n U) (hm : M≤n^2) (old : Recovered U s B D T hp G J α)
    (mem : SurveyFrame n s v) (saved : SavedGram S H v tag P Q D T hp J)
    (base : Base n v) (rows : v.reg 34=M) (size36 : v.reg 36≤n^2) :
    ∃ z, Exec U X Y tape (straight fetchGram) v 18 z ∧ FetchKeeps v z ∧ z.mem=v.mem ∧
      z.reg 172=v.reg 36 ∧ z.reg 81=(sources D T).card ∧ z.reg 141=J.card ∧
      z.reg 140=fullWidth S H n (sources D T).card J.card ∧
      z.reg 147=fullDepth S H n (sources D T).card J.card := by
  have hn := ph.big
  obtain ⟨p1,p2,p3,p4,p5,p6,p7,p8,p9,p10⟩ := cap_powers hn
  let q := (sources D T).card
  have src : q≤2*n := old.small
  have dim : J.card≤q := old.selection.basis.size
  have cap := ph.cap
  have a : v.mem (20*n^5+2)=q := (mem _ (by omega)).trans old.«meta».2.2.1
  have b : v.mem (28*n^5+M)=J.card := (mem _ (by omega)).trans old.pivots.count
  have size : fullWidth S H n q J.card ≤ 2*n^2 :=
    (Nat.le_mul_of_pos_left _ (Nat.succ_pos _)).trans saved.size
  have dep : fullDepth S H n q J.card ≤ fullWidth S H n q J.card := by
    by_cases h : J.card=0
    · simp [fullDepth,h]
    rw [fullDepth,fullWidth,if_neg h,if_neg h]
    have ok := ph.init src (by omega : 0<J.card) dim
    exact Nat.lt_two_pow_self.le.trans (Nat.pow_le_pow_left ok.par _)
  have b17 : v.reg 36<radix U n := by omega
  have b0 : n^2<radix U n := by omega
  have b1 : n^4<radix U n := by omega
  have b2 : n^5<radix U n := by omega
  have b3 : 20<radix U n := by omega
  have b4 : 20*n^5<radix U n := by omega
  have b5 : 2<radix U n := by omega
  have b6 : 20*n^5+2<radix U n := by omega
  have b7 : q<radix U n := by omega
  have b8 : 28<radix U n := by omega
  have b9 : 28*n^5<radix U n := by omega
  have b10 : 28*n^5+M<radix U n := by omega
  have b11 : J.card<radix U n := by omega
  have b12 : 301<radix U n := by omega
  have b13 : 301*n^5<radix U n := by omega
  have b14 : fullWidth S H n q J.card<radix U n := by omega
  have b15 : 301*n^5+1<radix U n := by omega
  have b16 : fullDepth S H n q J.card<radix U n := by omega
  refine ⟨_,straight_exec U X Y fetchGram tape v,?_,rfl,?_⟩
  · intro j hj; simp only [fetchGram,calculate,Prim.eval,Data.write,if_false,
      show j≠2 by omega,show j≠3 by omega,show j≠4 by omega,show j≠81 by omega,
      show j≠140 by omega,show j≠141 by omega,show j≠147 by omega,show j≠172 by omega]
  · simp (config:={decide:=true}) only [fetchGram,calculate,Prim.eval,Data.write,Op.eval,
      if_true,if_false,base.1,base.2.1,base.2.2,add_zero,Nat.mod_eq_of_lt b17,show n*n=n^2 by ring,show n^2*n^2=n^4 by ring,
      show n^4*n=n^5 by ring,rows,a,b,saved.width,saved.depth,q,
      Nat.mod_eq_of_lt b0,Nat.mod_eq_of_lt b1,Nat.mod_eq_of_lt b2,Nat.mod_eq_of_lt b3,Nat.mod_eq_of_lt b4,Nat.mod_eq_of_lt b5,Nat.mod_eq_of_lt b6,Nat.mod_eq_of_lt b7,Nat.mod_eq_of_lt b8,Nat.mod_eq_of_lt b9,Nat.mod_eq_of_lt b10,Nat.mod_eq_of_lt b11,Nat.mod_eq_of_lt b12,Nat.mod_eq_of_lt b13,Nat.mod_eq_of_lt b14,Nat.mod_eq_of_lt b15,Nat.mod_eq_of_lt b16,and_self]

end
end XYSort.RAM.Request
end

-- Solutions.GramTransfer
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
def Retained (n : ℕ) (s z : Data) :=
  (∀ j, j<2 ∨ j=9 ∨ (34≤j ∧ j≤38) → z.reg j=s.reg j) ∧
  (∀ j, j<201*n^5 ∨ 202*n^5≤j → z.mem j=s.mem j)

theorem after_restore (hn : 5000≤n)
    (st : Stable s v 25) (fr : MS.Frame s v (BlockDraw.out n) (3*n^2))
    (kt : FetchKeeps v z) (mz : z.mem=v.mem) : Retained n s z := by
  obtain ⟨p1,p2,p3,p4,_⟩ := cap_powers hn
  refine ⟨fun j h => (kt _ (by omega)).trans (st _ (by omega)),?_⟩
  intro j h
  rw [mz]
  exact fr _ (by unfold BlockDraw.out;omega)

theorem survey_reuse (hn : 5000≤n) (f : SurveyFrame n s v)
    (fr : MS.Frame v z (BlockDraw.out n) (3*n^2)) : SurveyFrame n s z ∧ CoreFrame n v z := by
  obtain ⟨p1,p2,p3,p4,_⟩ := cap_powers hn
  refine ⟨?_,fun j h => fr j (by unfold BlockDraw.out;omega)⟩
  exact fun i h => (fr _ (by unfold BlockDraw.out;omega)).trans (f _ h)

theorem Retained.part {k N : ℕ} {F : Finset (Fin M)} {b : Fin M → ℕ} {R : RowPartition F b k}
    {B : ℕ} (r : Retained n s z) (space : Cut.Size n M N B) (hn : 5000≤n)
    (p : PartitionAt s n R) (ids : ∀ i, R.id i<N) : PartitionAt z n R := by
  have hk := active_limit R ids
  have sm := space.hm
  have hd := space.hb
  obtain ⟨a,b,c,d,_⟩ := cap_powers hn
  refine ⟨(r.1 _ (by decide)).trans p.length,?_,?_,?_,?_,?_,?_,?_⟩
  · intro i;exact (r.2 _ (by unfold aid;omega)).trans (p.ids i)
  · intro i;exact (r.2 _ (by unfold invID;omega)).trans (p.inverse i)
  · intro i;exact (r.2 _ (by unfold rowsAt;omega)).trans (p.rows i)
  · intro i j;exact (r.2 _ (by unfold elt;omega)).trans (p.atRow i j)
  · intro i j;exact (r.2 _ (by unfold blk;omega)).trans (p.block i j)
  · intro i j;exact (r.2 _ (by unfold ord;omega)).trans (p.rank i j)
  · intro t ht;exact (r.2 _ (by unfold ord;omega)).trans (p.absent t ht)

theorem Retained.tables {qG : Type} {A : Plan M qG} {g : Finset (Fin M)} {B : ℕ}
    (r : Retained n s z) (space : Cut.Size n M A.N B) (hn : 5000≤n)
    (p : Cut.Columns.Tables n s A g) (can : Canonical n s A g) : Cut.Columns.Tables n z A g ∧ Canonical n z A g := by
  obtain ⟨h,part,ids,cols⟩ := can
  have live := active_limit _ ids
  have small := space.hb
  obtain ⟨a,b,c,d,_⟩ := cap_powers hn
  have now := r.part space hn part ids
  let R := Cut.partition h
  have cc (i : Fin (Cut.active A.N (A.kept n (Hpar n) g) (A.block (Hpar n))).card) :
      z.mem (Cut.Columns.destination n i.val)=(A.cols (Hpar n) digitRounds (R.id i)).card :=
    (r.2 _ (by unfold Cut.Columns.destination;omega)).trans (cols i)
  refine ⟨⟨?_,?_,?_,_,_,now,ids,cc⟩,h,now,ids,cc⟩
  · intro i hi;exact (r.2 _ (by unfold localEnd;omega)).trans (p.ends i hi)
  · intro i hi;exact (r.2 _ (by unfold numberAddr;omega)).trans (p.ids i hi)
  · intro i hi;exact (r.2 _ (by unfold Events.blockCount;omega)).trans (p.blockSize i hi)

set_option maxHeartbeats 1300000 in
theorem Surveyed.move {e : Order (selectedPlan tag P Q D T hp G J α L) n}
    (a : Surveyed S H s v tag P Q D T hp G J α L e) (ph : Phase S H n U) (hm : M≤n^2)
    (r : Retained n v z) : Surveyed S H s z tag P Q D T hp G J α L e := by
  have hn := ph.big
  have count : (G∪J).card≤M := by simpa using card_le_univ (G∪J)
  have space := Cut.size U ph.factor (by omega) hm (L.size.trans (count.trans hm)) ph.win
  have sp := Bins.space_of ph.factor hn hm count
  obtain ⟨built,rep⟩ := move_layout sp a.built a.rep (r.1 _ (by decide))
    (r.1 _ (by decide)) (fun j hj _ => r.2 j (by omega))
  obtain ⟨tab,can⟩ := r.tables space hn a.tab a.canon
  refine ⟨⟨(r.1 _ (by decide)).trans a.base.1,(r.1 _ (by decide)).trans a.base.2.1,
    (r.1 _ (by decide)).trans a.base.2.2⟩,(r.1 _ (by decide)).trans a.rows,
    fun j h => (r.2 j (by omega)).trans (a.frame _ h),a.keep.move hn hm
      (fun j h => r.2 j (by omega)),built,rep,fun i hi => (r.2 _ (by omega)).trans (a.weights i hi),tab,?_,can⟩
  intro b x
  refine (r.2 _ ?_).trans (a.nums b x)
  right
  unfold Events.seen
  unfold Bins.record
  omega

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

set_option maxHeartbeats 1100000 in
theorem Recovered.reduction {l : ℕ} {A : Plan M ↥(G∪J)}
    (hn : 4096≤n) (hs : sourceLimit n≤2*n) (_hm : M≤n^2)
    (recov : Recovered U s B D T hp G J α) (_useful : Useful tag P Q T)
    (_heavy : HeavyOK tag P Q (lightR n) D)
    (v : Valid A n (Hpar n) (digitDepth n) digitRounds (goodRows tag P Q D T hp)
      Subtype.val (inputs tag P Q D T hp) (compactGaps P Q (transforms tag P Q D T hp) (G∪J)))
    (R : RowPartition (A.kept n (Hpar n) (goodRows tag P Q D T hp)) (A.block (Hpar n)) l) :
    let F := family n A (compactGaps P Q (transforms tag P Q D T hp) (G∪J)) R
    F.Reduces P Q ∧ (∑ i, F.q i) ≤ 30002*n := by
  intro F
  have sys := recov.extended (by omega) hs
  refine ⟨reduced hp sys.loss v sys.size (fun i hi => (Nat.le_add_left _ _).trans
    (sys.mass i hi)) sys.causal (model_lists P Q _ _ _) R,?_⟩
  apply (ofPlan n A _ R).count.trans
  have p := v.basis.size.trans recov.small
  have j := sys.gapCount
  rw [Fintype.card_coe,digitRounds]
  omega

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
set_option maxHeartbeats 1400000 in
theorem finishSample (U : Program) (X Y : Fin n → ℝ) (tape : ℕ → Fin (radix U n))
    (ph : Phase S H n U) (hm : M≤n^2) (old : Recovered U s B D T hp G J α)
    (h : Surveyed S H s v tag P Q D T hp G J α L e) (part : PartitionAt v n rowsPart)
    (ids : ∀ i, rowsPart.id i<(A₀).N)
    (cols : ∀ i, v.mem (Cut.Columns.destination n i.val)=((A₀).cols (Hpar n) digitRounds (rowsPart.id i)).card)
    (valid : Valid A₀ n (Hpar n) (digitDepth n) digitRounds F₀ Subtype.val
      (inputs tag P Q D T hp) C₀)
    (red : (D₀).Reduces P Q) (bounds : BlockDraw.Bounds n D₀)
    (total : (∑ i, (D₀).q i)≤30002*n)
    {t : ℕ} (_ht : t≤5000*n^2) {a : Data} (ea : Exec U X Y tape BlockDraw.sample v t a)
    (ka : Stable v a 25) (fa : MS.Frame v a (BlockDraw.out n) (3*n^2))
    (gen : Generalizes D₀ n y) (calls : ∀ i, BlockDraw.Produced y a i) :
    ∃ z, Exec U X Y tape sampleStage v (t+18) z ∧ Sampled S H s z tag P Q D T hp G J α L rowsPart e y := by
  have hn := ph.big
  obtain ⟨a1,a2,a3,a4,_⟩ := cap_powers hn
  have count : (G∪J).card≤M := by simpa using card_le_univ (G∪J)
  have space := Cut.size U ph.factor (by omega) hm (L.size.trans (count.trans hm)) ph.win
  have ⟨frame,core⟩ := survey_reuse hn h.frame fa
  obtain ⟨z,ez,kz,mz,bins,src,rk,wd,dp⟩ := fetchGram_run U X Y (dropTape tape t) ph hm old
    frame (h.keep.move hn hm core) (UF.base_eq h.base ka) ((ka _ (by decide)).trans h.rows)
      (by rw [ka _ (by decide),h.built.boundary.1.count];exact L.size.trans (count.trans hm))
  have saved := after_restore hn ka fa kz mz
  have inc : l≤n^2 := bounds.num
  refine ⟨z,.seq ea ez,h.move ph hm saved,saved.part space hn part ids,?_,valid,bins.trans ((ka _ (by decide)).trans h.built.boundary.1.count),src,rk,wd,dp,
    red,bounds,total,gen,?_⟩
  · intro i
    exact (saved.2 _ (by unfold Cut.Columns.destination;omega)).trans (cols i)
  · intro i
    unfold BlockDraw.Produced
    rw [mz]
    exact calls i

end
end XYSort.RAM.Request
end

-- Solutions.GramSettled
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
theorem gather_time {a b c : ℕ} (hn : 5000≤n)
    (ha : a≤setupTimeFactor S H*n^2) (hb : b≤93200*n^2) (hc : c≤5000*n^2) :
    a+(b+(c+18)) ≤ gatherFactor S H*n^2 := by
  have le : n≤n^2 := Nat.le_self_pow (by decide) _
  unfold gatherFactor
  rw [Nat.add_mul]
  omega

def Draws (U : Program) (w : BlockDraw.Coins U n) (D : Family M) :=
  ∀ (e : D.Order) (X Y : Fin n → ℝ) (tape : ℕ → Fin (radix U n)),
    ∀ s, Base n s → BlockDraw.Input n (D.shuffle e) s → BlockDraw.Seed w s →
      ∃ u ≤ 5000*n^2, ∃ z, Exec U X Y tape BlockDraw.sample s u z ∧ Stable s z 25 ∧
        MS.Frame s z (BlockDraw.out n) (3*n^2) ∧
        ∃ y : D.Tape n, Generalizes (D.shuffle e) n y ∧ ∀ i, BlockDraw.Produced y z i

theorem agree {I : Type} {A : Plan M I} {good : Finset (Fin M)}
    (h : Canonical n s A good) (fixed : Cut.Fixed n A good) :
    let p := Cut.partition (S:=A.kept n (Hpar n) good) (b:=A.block (Hpar n)) (N:=A.N) fixed
    PartitionAt s n p ∧ (∀ i, p.id i<A.N) ∧
      ∀ i, s.mem (Cut.Columns.destination n i.val)=(A.cols (Hpar n) digitRounds (p.id i)).card := by
  obtain ⟨_,h⟩ := h
  exact h

local notation "A₀" => (selectedPlan tag P Q D T hp G J α L)
local notation "F₀" => (goodRows tag P Q D T hp)
local notation "C₀" => (compactGaps P Q (transforms tag P Q D T hp) (G∪J))
theorem parcel {l : ℕ}
    {r : RowPartition ((A₀).kept n (Hpar n) F₀) ((A₀).block (Hpar n)) l}
    {e : Order A₀ n} {y : (physical n A₀ C₀ r e).Tape n}
    (h : Sampled S H s z tag P Q D T hp G J α L r e y) :
    Gathered S H s z tag P Q D T hp G J α δ := ⟨L,l,r,e,y,h⟩

theorem Draws.call {w : BlockDraw.Coins U n} {F : Family M} (go : Draws U w F)
    (e : F.Order) (X Y : Fin n → ℝ) (tape : ℕ → Fin (radix U n))
    (base : Base n s) (src : BlockDraw.Input n (F.shuffle e) s) (seed : BlockDraw.Seed w s) :
    ∃ u ≤ 5000*n^2, ∃ z, Exec U X Y tape BlockDraw.sample s u z ∧ Stable s z 25 ∧
      MS.Frame s z (BlockDraw.out n) (3*n^2) ∧
      ∃ y : (F.shuffle e).Tape n, Generalizes (F.shuffle e) n y ∧ ∀ i, BlockDraw.Produced y z i := by
  obtain ⟨u,hu,z,ez,st,mz,y,g,c⟩ := go e X Y tape s base src seed
  exact ⟨u,hu,z,ez,st,mz,y,g,c⟩

theorem Draws.done {w : BlockDraw.Coins U n} {F : Family M} {C : Prop} (go : Draws U w F)
    (e : F.Order) (X Y : Fin n → ℝ) (tape : ℕ → Fin (radix U n))
    (base : Base n s) (src : BlockDraw.Input n (F.shuffle e) s) (seed : BlockDraw.Seed w s)
    (red : F.Reduces P Q) (bounds : BlockDraw.Bounds n F)
    (next : (F.shuffle e).Reduces P Q → BlockDraw.Bounds n (F.shuffle e) →
      ∀ u, u≤5000*n^2 → ∀ z, Exec U X Y tape BlockDraw.sample s u z → Stable s z 25 →
        MS.Frame s z (BlockDraw.out n) (3*n^2) →
        ∀ y : (F.shuffle e).Tape n, Generalizes (F.shuffle e) n y → (∀ i, BlockDraw.Produced y z i) → C) :
    C := by
  obtain ⟨u,hu,z,ez,st,mz,y,g,c⟩ := go.call e X Y tape base src seed
  exact next (red.shuffle e) ⟨bounds.num,bounds.pos,bounds.rows,bounds.fits⟩ u hu z ez st mz y g c

theorem gather_close {a b t : ℕ} {o : Data} (X Y : Fin n → ℝ) (tape : ℕ → Fin (radix U n))
    (hn : 5000≤n) (ha : a≤setupTimeFactor S H*n^2)
    (hb : b≤93200*n^2) (ht : t≤5000*n^2) (ev : Exec U X Y tape (buildPlan S H) s a v)
    (eo : Exec U X Y (dropTape tape a) Cut.Columns.command v b o)
    (ez : Exec U X Y (dropTape (dropTape tape a) b) sampleStage o (t+18) z)
    (data : Gathered S H s z tag P Q D T hp G J α δ) :
    ∃ t≤gatherFactor S H*n^2, ∃ z, Exec U X Y tape (gather S H) s t z ∧
      Gathered S H s z tag P Q D T hp G J α δ :=
  ⟨a+(b+(t+18)),gather_time hn ha hb ht,z,.seq ev (.seq eo ez),data⟩

set_option maxHeartbeats 500000 in
theorem settled {l : ℕ}
    {r : RowPartition ((A₀).kept n (Hpar n) F₀) ((A₀).block (Hpar n)) l}
    {e : Order A₀ n} {a b : ℕ} {o : Data} {w : BlockDraw.Coins U n}
    (X Y : Fin n → ℝ) (tape : ℕ → Fin (radix U n)) (ph : Phase S H n U)
    (small : M≤n^2) (recov : Recovered U s B D T hp G J α)
    (seed : BlockDraw.Seed w s) (ha : a≤setupTimeFactor S H*n^2)
    (hb : b≤93200*n^2) (ev : Exec U X Y tape (buildPlan S H) s a v)
    (eo : Exec U X Y (dropTape tape a) Cut.Columns.command v b o)
    (pv : Planned S H s v tag P Q D T hp G J α L)
    (ho : Surveyed S H s o tag P Q D T hp G J α L e)
    (part : PartitionAt o n r) (ids : ∀ i, r.id i<(A₀).N)
    (cols : ∀ i, o.mem (Cut.Columns.destination n i.val)=((A₀).cols (Hpar n) digitRounds (r.id i)).card)
    (red : (family n A₀ C₀ r).Reduces P Q)
    (total : (∑ i,(family n A₀ C₀ r).q i)≤30002*n)
    (bounds : BlockDraw.Bounds n (family n A₀ C₀ r))
    (go : Draws U w (family n A₀ C₀ r)) :
    ∃ t≤gatherFactor S H*n^2, ∃ z, Exec U X Y tape (gather S H) s t z ∧
      Gathered S H s z tag P Q D T hp G J α δ := by
  have hn := ph.big
  have src : BlockDraw.Input n (physical n A₀ C₀ r e) o := ⟨part.length,part.rows,cols⟩
  let τ := dropTape (dropTape tape a) b
  refine go.done (perm n A₀ C₀ r e) X Y τ ho.base src (ho.frame.seed hn seed) red bounds ?_
  intro red' bounds' t ht x ex kx fx y gen calls
  obtain ⟨z,ez,data⟩ := finishSample (rowsPart:=r) (e:=e) (y:=y) U X Y τ ph small recov
    ho part ids cols pv.valid red' bounds' total ht ex kx fx gen calls
  exact gather_close X Y tape hn ha hb ht ev eo ez (parcel data)

end
end XYSort.RAM.Request
end

-- Solutions.GramGather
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
set_option maxHeartbeats 500000 in
theorem solution (U : Program) (X Y : Fin n → ℝ) (ph : Phase S H n U)
    (hm : M≤sampleLength n) (pert : Perturbation X Y queryArity ε)
    (mono : Monotone (gap P Q (signedInputs X Y ε))) (pos : ∀ i, 0<gap P Q (signedInputs X Y ε) i)
    (useful : Useful tag P Q T) (heavy : HeavyOK tag P Q (lightR n) D)
    (some : ∃ s, Recovered U s B D T hp G J α) :
    ∃ bad : Finset (BlockDraw.Coins U n),
      (bad.card:ℝ)/Fintype.card (BlockDraw.Coins U n) ≤ 2/(n:ℝ)^8 ∧
      ∀ w ∉ bad, ∀ s, Recovered U s B D T hp G J α → BlockDraw.Seed w s →
        ∀ (tape : ℕ → Fin (radix U n)),
        ∃ t≤gatherFactor S H*n^2, ∃ z, Exec U X Y tape (gather S H) s t z ∧
          Gathered S H s z tag P Q D T hp G J α (gap P Q (signedInputs X Y ε)) := by
  have hn := ph.big
  have small := hm.trans (sampleLength_le (by omega))
  obtain ⟨L⟩ := Bins.layout_exists ((G∪J).orderEmbOfFin rfl).strictMono mono pos
  let A := selectedPlan tag P Q D T hp G J α L
  let good := goodRows tag P Q D T hp
  let c := compactGaps P Q (transforms tag P Q D T hp) (G∪J)
  obtain ⟨u,old⟩ := some
  obtain ⟨_,_,_,_,p⟩ := buildPlan_run U X Y (fun _ => ⟨0,radix_pos U n⟩) u ph hm pert mono pos old L
  have fixed : Cut.Fixed n A good := fixed_of_input (B:=A) (p.input old hn small)
  let R := Cut.partition (S:=A.kept n (Hpar n) good) (b:=A.block (Hpar n)) (N:=A.N) fixed
  obtain ⟨red,total⟩ := old.reduction (by omega) ph.few small useful heavy p.valid R
  obtain ⟨bounds,bad,risk,go⟩ := draw_fixed U ph.sp ph.draw ph.hn ph.factor small red total
  refine ⟨bad,risk,?_⟩
  intro w hw s recov seed tape
  obtain ⟨a,ha,v,ev,pv⟩ := buildPlan_run U X Y tape s ph hm pert mono pos recov L
  obtain ⟨b,hb,o,eo,e,ho⟩ := pv.arrange recov ph small X Y (dropTape tape a)
  obtain ⟨part,ids,cols⟩ := agree ho.canon fixed
  exact settled (r:=R) X Y tape ph small recov seed ha hb ev eo pv ho part ids cols red total bounds (go w hw)
end
end
