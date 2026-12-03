-- Prove2me | solution 1 for ExactPatternStream.ImplementationProof.close_parked_emitted_group
-- status  : ACCEPTED   (prove)
-- author  : @cecece
-- created : 2026-12-02T21:37:13.386264+00:00
-- url     : https://prove2.me/submissions/8af27fe6-a028-4bb0-a636-5fd1d8486c8b

import Definitions.hex_e0.hex_6e.Def_DynBrooks_Machine
import Definitions.hex_c2.hex_9e.Def_ExactPatternStream_Build
import Definitions.hex_98.hex_87.Def_ExactPatternStream_Candidates
import Definitions.hex_6e.hex_4c.Def_ExactPatternStream_Counters
import Definitions.hex_d9.hex_68.Def_ExactPatternStream_HashFamily
import Definitions.hex_b5.hex_ec.Def_ExactPatternStream_LinearMaps
import Definitions.hex_35.hex_14.Def_ExactPatternStream_Pad
import Definitions.hex_aa.hex_a9.Def_ExactPatternStream_ParseTree
import Definitions.hex_b1.hex_0e.Def_ExactPatternStream_SeededHash
import Definitions.hex_6f.hex_92.Def_ExactPatternStream_StreamRun
import Definitions.hex_d5.hex_64.Def_ExactPatternStream_StreamingImplementation
import Definitions.hex_37.hex_0d.Def_ExactPatternStream_Strings
import Init.Data.BitVec.Lemmas
import Init.Data.List.Find
import Init.Data.List.Lemmas
import Init.Data.Nat.Bitwise.Lemmas
import Lean.Elab.Tactic.Omega
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.Field.ZMod
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.Log.Base
import Mathlib.Data.BitVec
import Mathlib.Data.FinEnum
import Mathlib.Data.Finset.Interval
import Mathlib.Data.Finset.Lattice.Lemmas
import Mathlib.Data.Finset.Option
import Mathlib.Data.List.Basic
import Mathlib.Data.List.OfFn
import Mathlib.Data.List.PeriodicityLemma
import Mathlib.Data.Nat.Bitwise
import Mathlib.Data.Nat.Find
import Mathlib.Data.Nat.Log
import Mathlib.Data.ZMod.Basic
import Mathlib.FieldTheory.Finiteness
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.Logic.Function.Iterate
import Mathlib.MeasureTheory.Measure.Count
import Mathlib.NumberTheory.Bertrand
import Mathlib.Order.Interval.Finset.Nat
import Mathlib.Probability.Distributions.Uniform
import Mathlib.Probability.Independence.InfinitePi
import Mathlib.Tactic.Abel
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.SplitIfs
import Std.Tactic
import Theorems.hex_23.hex_b1.Thm_ExactPatternStream_HashProof_protected_long_digest

/- Stage.Run -/
section
namespace ExactPatternStream.MachineProof
open DynBrooks

variable {w : ℕ} (Q : Program) (ω : ℕ → BitVec w)

@[simp] theorem run_zero (c : Config w) : run Q ω c 0 = c := rfl

theorem run_succ (c : Config w) (t : ℕ) :
    run Q ω c (t+1) = step Q ω (run Q ω c t) := Function.iterate_succ_apply' _ _ _

theorem run_succ_first (c : Config w) (t : ℕ) :
    run Q ω c (t+1) = run Q ω (step Q ω c) t := Function.iterate_succ_apply _ _ _

theorem run_add (c : Config w) (a b : ℕ) : run Q ω c (a+b) = run Q ω (run Q ω c a) b := by
  rw [Nat.add_comm, run, Function.iterate_add_apply]
  rfl

end ExactPatternStream.MachineProof
end

/- Stage.Registers -/
section
namespace ExactPatternStream.MachineProof
open DynBrooks

theorem step_within {Q : Program} {w : ℕ} (ω : ℕ → BitVec w) {R : Finset ℕ}
    (bound : ∀ I ∈ Q, WritesWithin R I) (c : Config w) (hc : c.written ⊆ R) :
    (step Q ω c).written ⊆ R := by
  cases hf : Q[c.pc]? with
  | none => simpa [step, hf] using hc
  | some I =>
    have hI := bound I (List.mem_of_getElem? hf)
    cases I <;> simp only [step, hf, WritesWithin, Config.assign] at hI ⊢
    all_goals first
      | exact hc
      | exact Finset.insert_subset hI hc
      | exact False.elim hI
      | split <;> exact hc
      | split <;> first | exact hc | exact Finset.insert_subset hI hc

theorem run_within {Q : Program} {w : ℕ} (ω : ℕ → BitVec w) {R : Finset ℕ}
    (bound : ∀ I ∈ Q, WritesWithin R I) (c : Config w) (hc : c.written ⊆ R) (t : ℕ) :
    (run Q ω c t).written ⊆ R := by
  induction t with
  | zero => exact hc
  | succ t ih => rw [run_succ]; exact step_within ω bound _ ih

end ExactPatternStream.MachineProof
end

/- Stage.CounterStackImage -/
section
namespace ExactPatternStream.CounterProof
open PackedRAM

theorem slots_head_write {w : ℕ} {a b : ℕ→BitVec w} {base off width old new : ℕ}
    (xs : List ℕ) (image : SlotsAt a base off width (old::xs))
    (bits : ∀ j,readBit b base j =
      if off ≤ j ∧ j < (off+width) then new.testBit (j-off) else readBit a base j) :
    SlotsAt b base off width (new::xs) := by
  refine ⟨?_,slots_same xs image.2 ?_⟩
  · intro j hj
    rw [bits,if_pos (by omega),Nat.add_sub_cancel_left]
  · intro j hj
    rw [bits,if_neg (by omega)]

theorem slot_read_exact {w : ℕ} {mem : ℕ→BitVec w} {base off width digit : ℕ}
    (xs : List ℕ) (image : SlotsAt mem base off width (digit::xs))
    (fit : digit < 2^width) (result : BitVec w)
    (bits : ∀ j,result.getLsbD j=if j < width then readBit mem base (off+j) else false) :
    result=BitVec.ofNat w digit := by
  apply BitVec.eq_of_getLsbD_eq
  intro j h
  rw [bits,BitVec.getLsbD_ofNat]
  by_cases bound : j < width
  · simp [bound,h,image.1 j bound]
  · have above := Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le fit (Nat.pow_le_pow_right (by decide) (by omega : width ≤ j)))
    simp [bound,above]

theorem slot_signed_bound {w width digit : ℕ} (fit : digit < 2^width) (widthFit : width+1 ≤ w) :
    2*digit < 2^w := by
  have rise := Nat.mul_lt_mul_of_pos_left fit (by decide : 0 < 2)
  have times : 2*2^width=2^(width+1) := by rw [Nat.pow_succ,Nat.mul_comm]
  rw [times] at rise
  exact Nat.lt_of_lt_of_le rise (Nat.pow_le_pow_right (by decide) widthFit)

end ExactPatternStream.CounterProof
end

/- Stage.HierarchySize -/
section
namespace ExactPatternStream.ResidualProof
open ExactPatternStream

theorem trigger_separation {α : Type*} [DecidableEq α]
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

private theorem lemma92HierarchySize_padCount_le (c d : ℕ) : padCount c d  ≤  c + 1 := by
  unfold padCount
  have ht := Int.emod_lt_of_pos (1 - (d : ℤ)) (show (0 : ℤ) < c + 2 by omega)
  omega

private theorem lemma92HierarchySize_shift_le (c n prev : ℕ) (xs : List ℕ)
    (hs : xs.Pairwise (fun a b => a + c + 1  ≤  b))
    (hb : ∀ x ∈ xs, prev  ≤  x ∧ x + c + 1  ≤  n) : padShift c n prev xs  ≤  n - prev := by
  induction xs generalizing prev with
  | nil => simp [padShift]
  | cons x xs ih =>
    obtain ⟨hprev, hn⟩ := hb x (by simp)
    have hrec := ih (x + c + 1) (List.pairwise_cons.mp hs).2
      (fun y hy => ⟨(List.pairwise_cons.mp hs).1 y hy, (hb y (by simp [hy])).2⟩)
    simp [padShift, hn]
    have := lemma92HierarchySize_padCount_le c (x - prev)
    omega

private theorem lemma92HierarchySize_padRho_end_le {α : Type*} [DecidableEq α]
    (S : List α) (A : List Bool) (u : α) (c : ℕ) (v : α) (huv : u ≠ v) :
    padRho S A u c v S.length  ≤  2 * S.length := by
  let xs := trigOcc S A u c v
  have hinc : xs.Pairwise (· < ·) := List.pairwise_lt_range.filter _
  have hsep : xs.Pairwise (fun a b => a + c + 1  ≤  b) :=
    hinc.imp_of_mem fun h₁ h₂ hlt => trigger_separation huv h₁ h₂ hlt
  have h := lemma92HierarchySize_shift_le c S.length 0 xs hsep (by
    intro x hx
    have := (List.mem_filter.mp hx).1
    simp only [List.mem_range] at this
    omega)
  simp only [Nat.sub_zero] at h
  change S.length + padShift c S.length 0 xs  ≤  2 * S.length
  omega

private theorem lemma92HierarchySize_run_boundary (xs : List Label) (u : Label)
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
      have hu := lemma92HierarchySize_run_boundary (u :: ys) u hc''
      change 1  ≤  c ∧ c + 2  ≤  ys.length + 1 + 1 ∧ u ≠ (u :: ys).getD c default
      exact ⟨by simp [c], by simpa using Nat.add_le_add_right hc'' 1, Ne.symm hu⟩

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
  have hρ := lemma92HierarchySize_padRho_end_le (labels S) A u c v huv
  simp only [labels, List.length_map] at hρ
  calc
    _  ≤  (r.2.zip hatS).length := Nat.mul_div_le _ _
    _  ≤  hatS.length := hzip
    _ = ρ S.length := hlen
    _  ≤  2 * S.length := hρ

private theorem lemma92HierarchySize_cubic_step (g p q : ℕ) (hg : 3  ≤  g) (hgp : g  ≤  p) (hq : g * q  ≤  2 * p) :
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

private theorem lemma92HierarchySize_groupProduct_single (l : Level) : lemma92HierarchySize_groupProduct [l] = 1 := by
  simp [lemma92HierarchySize_groupProduct, topIndex]

private theorem lemma92HierarchySize_groupProduct_cons (l : Level) (B : List Level) (h : B ≠ []) :
    lemma92HierarchySize_groupProduct (l :: B) = (l.c + 2) * lemma92HierarchySize_groupProduct B := by
  cases B with
  | nil => contradiction
  | cons b bs =>
    simp only [lemma92HierarchySize_groupProduct, topIndex, List.length_cons, Nat.add_one_sub_one]
    rw [Finset.prod_range_succ']
    simp [lvl, List.getD, mul_comm]

theorem buildFrom_ne_nil (F : GroupHash) (fuel i w : ℕ) (P : List ParseTree)
    (AP : List Bool) (T : List ParseTree) (AT : List Bool) (RP RT sP sT : List ParseTree) :
    buildFrom F fuel i w P AP T AT RP RT sP sT ≠ [] := by
  cases fuel with
  | zero => simp [buildFrom]
  | succ fuel => simp only [buildFrom]; split_ifs <;> exact List.cons_ne_nil _ _

private theorem lemma92HierarchySize_groupProduct_bound (F : GroupHash) (fuel i w : ℕ) (P : List ParseTree)
    (AP : List Bool) (T : List ParseTree) (AT : List Bool) (RP RT sP sT : List ParseTree) :
    lemma92HierarchySize_groupProduct (buildFrom F fuel i w P AP T AT RP RT sP sT)  ≤  (max 1 P.length) ^ 3 := by
  induction fuel generalizing i w P AP T AT RP RT sP sT with
  | zero => simp only [buildFrom, lemma92HierarchySize_groupProduct_single]; apply Nat.one_le_pow; omega
  | succ fuel ih =>
    rw [buildFrom]
    dsimp only
    split
    · rw [lemma92HierarchySize_groupProduct_single]; apply Nat.one_le_pow; omega
    rename_i h₁
    split
    · rw [lemma92HierarchySize_groupProduct_single]; apply Nat.one_le_pow; omega
    rename_i h₂
    rw [lemma92HierarchySize_groupProduct_cons _ _ (by apply buildFrom_ne_nil)]
    obtain ⟨hc, hgp, huv⟩ := trigger_parameters (labels P) h₁ h₂
    simp only [labels, List.length_map] at hgp
    apply le_trans (Nat.mul_le_mul_left _ (ih ..))
    apply lemma92HierarchySize_cubic_step _ _ _ (Nat.add_le_add_right hc 2) hgp
    exact parent_length _ _ _ _ _ _ _ _ huv

theorem group_sizes_product (F : GroupHash) (P T : List ℕ) :
    let B := build F P T
    (∏ i ∈ Finset.range (topIndex B), ((lvl B i).c+2)) ≤ (P.length+1)^3 := by
  have hb := lemma92HierarchySize_groupProduct_bound F (P.length+2) 0 1
    (.base Leaf.guard false :: P.map (fun a => ParseTree.base (.sym a) true))
    (false :: List.replicate (P.length+1) true) (T.map (fun a => ParseTree.base (.sym a) true))
    (List.replicate (T.length+1) true) [] [] [] []
  simpa [lemma92HierarchySize_groupProduct,build,Nat.max_eq_right] using hb

end ExactPatternStream.ResidualProof
end

/- Stage.WeightBudget -/
section
namespace ExactPatternStream.WeightProof
open ExactPatternStream
open ResidualProof

theorem cost_zero (B : List Level) : cost B 0=0 := by simp [cost]

theorem cost_tail (L : Level) (B : List Level) (j : ℕ) :
    cost (L::B) (j+1)=Nat.clog 2 (L.c+2)+cost B j := by
  rw [cost,Finset.sum_range_succ']
  simp [cost,lvl,List.getD,Nat.add_comm]

private theorem lemma92WeightBudget_ceil_power (g : ℕ) (hg : 2≤ g) : 2^Nat.clog 2 g ≤ g^2 := by
  have hp := Nat.clog_pos (by decide : 1<2) (show 1< g by omega)
  have h := Nat.pow_pred_clog_lt_self (by decide : 1<2) (show 1< g by omega)
  have he : (Nat.clog 2 g).pred+1=Nat.clog 2 g := Nat.succ_pred_eq_of_pos hp
  calc
    _ = 2^(Nat.clog 2 g).pred*2 := by rw [← pow_succ,he]
    _ ≤ g*2 := Nat.mul_le_mul_right _ h.le
    _ ≤ g^2 := by nlinarith

theorem cost_bound {σ : ℕ} (P T : List (Fin σ)) (ω : Seeds σ P.length)
    (hm : 1≤ P.length) {j : ℕ} (hj : j≤ topIndex (seededBuild P T ω)) :
    cost (seededBuild P T ω) j ≤ bigL σ P.length := by
  let F := seededF ω
  let B := seededBuild P T ω
  let g (i : ℕ) := (lvl B i).c+2
  have hg : (∏ i ∈ Finset.range (topIndex B), g i) ≤ (P.length+1)^3 := by
    simpa [g,B,seededBuild,F,rawStr] using (group_sizes_product F (rawStr P) (rawStr T))
  have hprefix : (∏ i ∈ Finset.range j, g i) ≤ ∏ i ∈ Finset.range (topIndex B), g i :=
    Finset.prod_le_prod_of_subset_of_one_le' (Finset.range_mono hj) (fun i _ _ => by dsimp [g]; omega)
  have hσ : 1≤ σ := lt_of_le_of_lt (Nat.zero_le _) (P[0]'hm).isLt
  let q := Nat.clog 2 (P.length+σ)
  have hm2 : P.length+1≤2^q := (Nat.add_le_add_left hσ _).trans (Nat.le_pow_clog (by decide) _)
  apply (Nat.pow_le_pow_iff_right (by decide : 1<2)).mp
  calc
    2 ^ cost B j = ∏ i ∈ Finset.range j, (2:ℕ)^Nat.clog 2 (g i) :=
      (Finset.prod_pow_eq_pow_sum _ _ _).symm
    _ ≤ ∏ i ∈ Finset.range j, g i ^ 2 :=
      Finset.prod_le_prod' (fun i _ => lemma92WeightBudget_ceil_power _ (by dsimp [g]; omega))
    _ = (∏ i ∈ Finset.range j, g i)^2 := Finset.prod_pow _ _ _
    _ ≤ ((P.length+1)^3)^2 := Nat.pow_le_pow_left (hprefix.trans hg) _
    _ ≤ ((2^q)^3)^2 := Nat.pow_le_pow_left (Nat.pow_le_pow_left hm2 _) _
    _ = 2^(q*6) := by rw [← pow_mul,← pow_mul]
    _ ≤ 2^bigL σ P.length := Nat.pow_le_pow_right (by decide) (by dsimp [q,bigL]; omega)

end ExactPatternStream.WeightProof
end

/- Stage.ResourceBounds -/
section
namespace ExactPatternStream.MainProof
open ExactPatternStream

theorem ell_pos (n : ℕ) : 1 ≤ ell n := le_max_left _ _

theorem lt_pow_ell (n : ℕ) : n < 2^ell n := by
  have h := Nat.le_pow_clog (by decide : 1 < 2) (n+1)
  exact h.trans (Nat.pow_le_pow_right (by decide) (le_max_right _ _))

end ExactPatternStream.MainProof
end

/- Stage.PackedBudget -/
section
namespace ExactPatternStream.ImplementationProof
open ExactPatternStream ResidualProof

theorem packed_widths {σ m : ℕ} (hσ : 1 ≤ σ) (hm : 1 ≤ m) :
    1 ≤ hashB σ m ∧ levelBits σ m 0 ≤ bigL σ m ∧
      (∀ i, 0 < i → levelBits σ m i ≤ 2 * hashB σ m) := by
  let A := Nat.clog 2 (m + σ)
  let L := bigL σ m
  let q := Nat.clog 2 L
  have ha : 0 < A := Nat.clog_pos (by decide) (by omega)
  have hL : 8 ≤ L := by dsimp [L,bigL]; omega
  have hq : 0 < q := Nat.clog_pos (by decide) (by omega)
  have hp : L ≤ 2 ^ q := Nat.le_pow_clog (by decide) _
  have hcnt : kCnt σ m ≤ q + 2 := by
    apply Nat.clog_le_of_le_pow
    change 4*L ≤ 2^(q+2)
    rw [pow_add]; omega
  have he : expBits σ m ≤ q+1 := by
    apply Nat.clog_le_of_le_pow
    change L+1 ≤ 2^(q+1)
    rw [pow_succ]; omega
  have hzero : Nat.clog 2 (σ+2) ≤ A+1 := by
    apply Nat.clog_le_of_le_pow
    have hpowA : m+σ ≤ 2^A := Nat.le_pow_clog (by decide : 1 < 2) (m+σ)
    change σ+2 ≤ 2^(A+1)
    rw [pow_succ]; omega
  change 1 ≤ 16*q ∧ levelBits σ m 0 ≤ L ∧ _
  refine ⟨by omega,?_,?_⟩
  · simp only [levelBits,if_true]; change _ ≤ 8*A; omega
  · intro i hi
    simp only [levelBits,if_neg (by omega : i≠0),bCnt]
    change 2+16*q+(kCnt σ m+1+expBits σ m) ≤ 2*(16*q)
    omega

end ExactPatternStream.ImplementationProof
end

/- Stage.PrimeChoice -/
section
namespace ExactPatternStream.ImplementationProof
open ExactPatternStream MainProof

theorem residualPrime_bounds (k n m σ : ℕ) (hmn : m≤ n) (hn : 3≤ n) (hσ : σ≤ n^k) :
    2^(4*bigL σ m) < (residualPrime n m σ : ℕ) ∧
      Real.logb 2 (residualPrime n m σ : ℕ) ≤ ((64*(k+1)+33 : ℕ):ℝ)*Real.logb 2 n := by
  have h2 : (1:ℝ)<2 := by norm_num
  have hn2 : (2:ℝ)≤ n := by exact_mod_cast (show 2≤ n by omega)
  have hr := firstPrimeAbove_spec (x:=2^(4*bigL σ m)) (by positivity)
  refine ⟨hr.2.1,?_⟩
  have hnpos : 1≤ n := by omega
  have hdom : n≤ n^(k+1) := Nat.le_self_pow (by omega) n
  have hdom' : n^k≤ n^(k+1) := Nat.pow_le_pow_right hnpos (by omega)
  let elln := Nat.log 2 n + 1
  have hnExp : n≤2^elln := (Nat.lt_pow_succ_log_self (by decide) n).le
  have hlog : Nat.clog 2 (m+σ) ≤ 1+elln*(k+1) := by
    apply Nat.clog_le_of_le_pow
    calc
      _ ≤ 2*n^(k+1) := by omega
      _ ≤ 2*(2^elln)^(k+1) := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hnExp _)
      _ = 2^(1+elln*(k+1)) := by rw [pow_add 2 1 (elln*(k+1)),pow_one,pow_mul]
  have he : (residualPrime n m σ : ℕ) ≤ 2^(4*bigL σ m+1) := by
    simpa [residualPrime,pow_succ,Nat.mul_comm] using hr.2.2
  have hp : (0:ℝ)<(residualPrime n m σ:ℕ) := by exact_mod_cast (residualPrime n m σ).property.pos
  have hlogp := Real.logb_le_logb_of_le h2 hp (show ((residualPrime n m σ:ℕ):ℝ)≤(2:ℝ)^(4*bigL σ m+1) by exact_mod_cast he)
  rw [Real.logb_pow,Real.logb_self_eq_one h2,mul_one] at hlogp
  have h1 : 1≤ Real.logb 2 n := by
    simpa [Real.logb_self_eq_one h2] using (Real.logb_le_logb_of_le h2 (by norm_num : (0:ℝ)<2) hn2)
  have hE : (elln:ℝ) ≤ 2*Real.logb 2 n := by
    dsimp [elln]
    push_cast
    have hl : (Nat.log 2 n : ℝ) ≤ Real.logb 2 n := by simpa using Real.natLog_le_logb n 2
    linarith
  have ht : (Nat.clog 2 (m+σ):ℝ) ≤ 1+(elln:ℝ)*((k:ℝ)+1) := by exact_mod_cast hlog
  dsimp [bigL] at hlogp
  push_cast at hlogp ⊢
  nlinarith [mul_le_mul_of_nonneg_right hE (show 0≤(k:ℝ)+1 by positivity)]

end ExactPatternStream.ImplementationProof
end

/- Stage.CounterEstimates -/
section
namespace ExactPatternStream.CounterProof
open ExactPatternStream

private theorem lemma92CounterEstimates_rounds (k t : ℕ) (zs : List (ℕ×ℕ)) (hlen : zs.length=2^t)
    (hv : ∀ z∈zs, IsCounter k z) :
    ∃ z, (mergePairs k)^[t] zs = [z] ∧ IsCounter k z ∧ val z≤(zs.map val).sum ∧
      ((zs.map val).sum:ℝ) ≤ Real.exp ((t:ℝ)*(2:ℝ)⁻¹^k)*(val z:ℝ) := by
  induction t generalizing zs with
  | zero =>
    have hh : zs.length=1 := by simpa using hlen
    obtain ⟨z,rfl⟩ := List.length_eq_one_iff.mp hh
    exact ⟨z, rfl, hv _ (by simp),by simp,by simp⟩
  | succ t ih =>
    have hs := merge_spec k zs hv
    have hl : (mergePairs k zs).length=2^t := by rw [merge_len,hlen,pow_succ]; omega
    obtain ⟨z,hz,hv',hlo,hup⟩ := ih _ hl hs.1
    refine ⟨z,?_,hv',hlo.trans hs.2.1,?_⟩
    · simpa only [Function.iterate_succ_apply] using hz
    calc
      _ ≤ _ := hs.2.2
      _ ≤ Real.exp ((2:ℝ)⁻¹^k)*(Real.exp ((t:ℝ)*(2:ℝ)⁻¹^k)*(val z:ℝ)) :=
        mul_le_mul_of_nonneg_left hup (Real.exp_pos _).le
      _ = _ := by rw [← mul_assoc,← Real.exp_add]; push_cast; ring_nf

theorem sum_spec (k : ℕ) (zs : List (ℕ×ℕ)) (hv : ∀ z∈zs, IsCounter k z) :
    IsCounter k (sumK k zs) ∧ val (sumK k zs)≤(zs.map val).sum ∧
    ((zs.map val).sum:ℝ) ≤ Real.exp ((Nat.clog 2 zs.length:ℝ)*(2:ℝ)⁻¹^k) * (val (sumK k zs):ℝ) := by
  let t := Nat.clog 2 zs.length
  let padded := zs ++ List.replicate (2^t-zs.length) (0,0)
  have hl : padded.length=2^t := by
    have := Nat.le_pow_clog (by decide : 1<2) zs.length
    simp [padded]; dsimp [t]; omega
  have hv' : ∀ z∈padded, IsCounter k z := by
    intro z hz
    rcases List.mem_append.mp hz with h|h
    · exact hv _ h
    · have he := (List.mem_replicate.mp h).2
      subst z
      simp [IsCounter]
  obtain ⟨z,he,h1,h2,h3⟩ := lemma92CounterEstimates_rounds k t padded hl hv'
  have hout : sumK k zs=z := by unfold sumK; change ((mergePairs k)^[t] padded).headD _ = _; simp [he]
  have hs : (padded.map val).sum=(zs.map val).sum := by simp [padded,val]
  rw [hout]
  exact ⟨h1,hs ▸ h2,hs ▸ h3⟩

theorem sum_propagation (k : ℕ) (zs : List (ℕ×ℕ)) (hv : ∀ z∈zs, IsCounter k z)
    (xs : List ℝ) (θ : ℝ)
    (hh : List.Forall₂ (fun z x => (val z:ℝ)≤ x ∧ x≤ Real.exp θ*(val z:ℝ)) zs xs) :
    (val (sumK k zs):ℝ)≤ xs.sum ∧
    xs.sum ≤ Real.exp (θ+(Nat.clog 2 zs.length:ℝ)*(2:ℝ)⁻¹^k)*(val (sumK k zs):ℝ) := by
  obtain ⟨_,hlo,hup⟩ := sum_spec k zs hv
  have aux {ys : List (ℕ×ℕ)} {ws : List ℝ}
      (h : List.Forall₂ (fun z x => (val z:ℝ)≤ x ∧ x≤ Real.exp θ*(val z:ℝ)) ys ws) :
      ((ys.map val).sum:ℝ)≤ ws.sum ∧ ws.sum≤ Real.exp θ*((ys.map val).sum:ℝ) := by
    induction h with
    | nil => simp
    | cons hab _ ih =>
      simp only [List.map_cons,List.sum_cons,Nat.cast_add,mul_add]
      exact ⟨add_le_add hab.1 ih.1,add_le_add hab.2 ih.2⟩
  obtain ⟨hl,hh'⟩ := aux hh
  refine ⟨le_trans (by exact_mod_cast hlo) hl,?_⟩
  rw [Real.exp_add, mul_assoc]
  exact hh'.trans (mul_le_mul_of_nonneg_left hup (Real.exp_pos _).le)

end ExactPatternStream.CounterProof
end

/- Stage.PackedCharge -/
section
namespace ExactPatternStream.PackedRAM
open DynBrooks MachineProof

theorem step_written_mono {w : ℕ} (Q : Program) (ω : ℕ → BitVec w) (c : Config w) :
    c.written ⊆ (step Q ω c).written := by
  cases h : Q[c.pc]? with
  | none => simp [step,h]
  | some I =>
    cases I <;> simp only [step,h,Config.assign]
    all_goals first | exact Finset.subset_insert _ _ | exact Finset.Subset.refl _ | split <;> simp [Config.assign]

theorem run_written_mono {w : ℕ} (Q : Program) (ω : ℕ → BitVec w) (c : Config w)
    {s t : ℕ} (h : s≤ t) : (run Q ω c s).written ⊆ (run Q ω c t).written := by
  induction t with
  | zero => have := Nat.eq_zero_of_le_zero h; subst s; rfl
  | succ t ih =>
    rcases Nat.eq_or_lt_of_le h with rfl | hh
    · exact Finset.Subset.refl _
    · rw [run_succ]; exact (ih (by omega)).trans (step_written_mono Q ω _)

end ExactPatternStream.PackedRAM
end

/- Stage.StraightLine -/
section
namespace ExactPatternStream.MachineProof
open DynBrooks

theorem inline_block {P Q : Program} {base w : ℕ} (ω : ℕ → BitVec w)
    (body : ∀ i< Q.length, P[base+i]?=Q[i]?) (fall : ∀ I∈Q,FallThrough I)
    (c : Config w) (pc : c.pc=0) (t : ℕ) (ht : t≤ Q.length) :
    run P ω (atBase base c) t = atBase base (run Q ω c t) ∧
      (run Q ω c t).pc=t := by
  induction t with
  | zero => exact ⟨rfl,pc⟩
  | succ t ih =>
    obtain ⟨rec,ctr⟩ := ih (by omega)
    rw [run_succ,run_succ,rec]
    generalize hc : run Q ω c t=d at ctr ⊢
    have hi : t< Q.length := by omega
    have hinst : Q[t]?=some Q[t] := List.getElem?_eq_getElem hi
    have hP := (body t hi).trans hinst
    have hQ := fall Q[t] (List.getElem_mem hi)
    cases he : Q[t] with
    | halt | jmp _ | bltz _ _ | read _ => simp [he,FallThrough] at hQ
    | _ => simp [step,atBase,ctr,hP,hinst,he,Config.assign,Nat.add_assoc]

theorem inline_append (pre Q next : Program) (i : ℕ) (hi : i< Q.length) :
    (pre++Q++next)[pre.length+i]?=Q[i]? := by
  rw [List.append_assoc,List.getElem?_append_right (by omega),Nat.add_sub_cancel_left,
    List.getElem?_append_left hi]

end ExactPatternStream.MachineProof
end

/- Stage.InlineBoundary -/
section
namespace ExactPatternStream.MachineProof
open DynBrooks

theorem atBoundary_step {P Q : Program} {b s w : ℕ} (contains : AtBoundary P Q b s)
    (ω : ℕ → BitVec w) (c : Config w) (below : c.pc< s) :
    step P ω (atBase b c)=atBase b (step Q ω c) := by
  have inst:=contains c.pc below
  cases eqn : Q[c.pc]? with
  | none => simp [step,atBase,inst,eqn]
  | some I =>
    simp only [eqn,Option.map_some] at inst
    cases I <;> simp only [step,atBase,inst,eqn,offsetInstr,Config.assign]
    all_goals first | rfl | simp [Nat.add_assoc]
    all_goals split <;> rfl

private theorem lemma92InlineBoundary_frozen {Q : Program} {w : ℕ} (ω : ℕ → BitVec w) (c : Config w)
    (h : step Q ω c=c) (t : ℕ) : run Q ω c t=c := by
  induction t with
  | zero => rfl
  | succ t ih => rw [run_succ,ih,h]

theorem inline_to_boundary {P Q : Program} {b s w : ℕ} (contains : AtBoundary P Q b s)
    (length : Q.length ≤ s+1) (atExit : Q[s]?=none ∨ Q[s]?=some .halt)
    (ω : ℕ → BitVec w) (c d : Config w) (t : ℕ) (atT : run Q ω c t=d) (exitPC : d.pc=s) :
    ∃ k≤ t, run P ω (atBase b c) k=atBase b d ∧
      ∀ j≤ k, run P ω (atBase b c) j=atBase b (run Q ω c j) := by
  classical
  have ex : ∃ t,(run Q ω c t).pc=s := ⟨t,atT ▸ exitPC⟩
  let k:=Nat.find ex
  have hit : (run Q ω c k).pc=s := Nat.find_spec ex
  have kt : k≤ t := Nat.find_min' ex (atT ▸ exitPC)
  have track {j l : ℕ} (hj : j≤ l) (h : step Q ω (run Q ω c j)=run Q ω c j) :
      run Q ω c l=run Q ω c j := by
    rw [show l=j+(l-j) by omega,run_add,lemma92InlineBoundary_frozen ω _ h]
  have same : run Q ω c k=d :=
    (track kt (by rcases atExit with h|h <;> simp [step,hit,h])).symm.trans atT
  have below (j : ℕ) (hj : j< k) : (run Q ω c j).pc< s := by
    have ne : (run Q ω c j).pc≠s := Nat.find_min ex hj
    by_contra! ge
    have bound : Q.length≤(run Q ω c j).pc := by omega
    have stuck := track hj.le (by simp [step,List.getElem?_eq_none bound])
    exact ne (stuck ▸ hit)
  have states (j : ℕ) (hj : j≤ k) : run P ω (atBase b c) j=atBase b (run Q ω c j) := by
    induction j with
    | zero => rfl
    | succ j ih => rw [run_succ,run_succ,ih (by omega),atBoundary_step contains ω _ (below j (by omega))]
  exact ⟨k,kt,(states k le_rfl).trans (congrArg (atBase b) same),states⟩

theorem inline_to_end {P Q : Program} {b w : ℕ} (contains : AtBoundary P Q b Q.length)
    (ω : ℕ → BitVec w) (c d : Config w) (t : ℕ) (atT : run Q ω c t=d) (exitPC : d.pc=Q.length) :
    ∃ k≤ t, run P ω (atBase b c) k=atBase b d ∧
      ∀ j≤ k, run P ω (atBase b c) j=atBase b (run Q ω c j) :=
  inline_to_boundary contains (Nat.le_succ _) (.inl (List.getElem?_eq_none le_rfl)) ω c d t atT exitPC

end ExactPatternStream.MachineProof
end

/- Stage.PackedRecordArithmetic -/
section
namespace ExactPatternStream.PackedRAM

theorem decode_reversed_test_bits {c d : Nat} (fit : c<2^d) :
    (BitVec.ofBoolListBE ((List.range d).reverse.map fun j => c.testBit j)).toNat=c := by
  apply Nat.eq_of_testBit_eq
  intro j
  change (BitVec.ofBoolListBE ((List.range d).reverse.map fun j => c.testBit j)).getLsbD j=c.testBit j
  rw [BitVec.getLsbD_ofBoolListBE,show ((List.range d).reverse.map fun j => c.testBit j).length=d by simp]
  by_cases h : j< d
  · have valid : d-1-j< d := by omega
    have rev : d-1-(d-1-j)=j := by omega
    simp [h,List.getD_eq_getElem?_getD,valid,List.getElem_reverse,rev]
  · have p : 2^d≤2^j := Nat.pow_le_pow_right (by decide) (by omega)
    simp [h,Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le fit p)]

theorem header_zero_test {w : Nat} (hw : 0< w) (x : BitVec w) (small : 2*x.toNat<2^w) :
    (x-1).msb=decide (x.toNat=0) := by
  by_cases zero : x.toNat=0
  · have eq : x=0 := BitVec.eq_of_toNat_eq (by simpa using zero)
    simp [eq,BitVec.neg_one_eq_allOnes,BitVec.msb_allOnes hw]
  · rw [decide_eq_false zero]
    apply BitVec.msb_eq_false_iff_two_mul_lt.mpr
    have nowrap : ¬ BitVec.usubOverflow x 1 := by
      simp [BitVec.usubOverflow,BitVec.toNat_one hw]
      omega
    rw [BitVec.toNat_sub_of_not_usubOverflow nowrap]
    change 2*(x.toNat-(1#w).toNat)<2^w
    rw [BitVec.toNat_one hw]
    omega

end ExactPatternStream.PackedRAM
end

/- Stage.CounterRecordSlotFields -/
section
namespace ExactPatternStream.CounterProof
open DynBrooks PackedRAM ImplementationProof

theorem counter_fields_length (width : ℕ) (ds : List ℕ) :
    (counterFields width ds).length = ds.length * width := by
  induction ds with
  | nil => simp [counterFields]
  | cons d ds ih =>
    change (counterField width d ++ counterFields width ds).length = _
    simp [ih,counterField,Nat.succ_mul,Nat.add_comm]

theorem header_image_append_iff {w base off : ℕ} (c : Config w) (x y : List Bool) :
    HeaderImage c base off (x++y) ↔
      HeaderImage c base off x ∧ HeaderImage c base (off+x.length) y := by
  constructor
  · intro h
    refine ⟨fun j hj => ?_,fun j hj => ?_⟩
    · rw [h j (by simp only [List.length_append]; omega),List.getElem?_append_left hj]
    · rw [Nat.add_assoc,h _ (by simp only [List.length_append]; omega),
        List.getElem?_append_right (Nat.le_add_right _ _),Nat.add_sub_cancel_left]
  · rintro ⟨hx,hy⟩ j hj
    by_cases h : j < x.length
    · rw [List.getElem?_append_left h,hx _ h]
    · have q := Nat.le_of_not_gt h
      rw [List.getElem?_append_right q]
      have atBit := hy (j-x.length) (by simp only [List.length_append] at hj; omega)
      rwa [show off+x.length+(j-x.length)=off+j by omega] at atBit

theorem counter_fields_image {w base off width : ℕ} (c : Config w) (ds : List ℕ) :
    HeaderImage c base off (counterFields width ds) ↔ SlotsAt c.mem base off width ds := by
  induction ds generalizing off with
  | nil => simp [counterFields,HeaderImage,SlotsAt]
  | cons d ds ih =>
    change HeaderImage c base off (counterField width d ++ counterFields width ds) ↔ _ ∧ _
    rw [header_image_append_iff, ih]
    have sz : (counterField width d).length = width := by simp [counterField]
    rw [sz]
    apply and_congr_left
    intro _
    constructor
    · intro image j hj
      simpa [counterField,List.getElem?_ofFn,hj] using image j (by rw [sz]; exact hj)
    · intro image j hj
      have inside : j < width := sz ▸ hj
      simpa [counterField,List.getElem?_ofFn,inside] using image j inside

theorem counter_record_prefix_length (h u c : ℕ) (seed hash : Fin h → Bool)
    (x y : Fin u → Bool) (tr : Fin (c+2) × Bool) (r q : Fin (c+2)) :
    (counterRecordPrefix h u c seed hash x y tr r q).length =
      2*h + 2*u + Nat.clog 2 (2*(c+2)) + 2*Nat.clog 2 (c+2) := by
  simp only [counterRecordPrefix,List.length_append,counterField,List.length_ofFn]
  omega

theorem counter_record_slot_patch {w base pos width : ℕ} (c d : Config w)
    (pre flags : List Bool) (xs ys : List ℕ) (size : ys.length = xs.length)
    (old : HeaderImage c base pos (pre ++ (counterFields width xs ++ flags)))
    (next : SlotsAt d.mem base (pos+pre.length) width ys)
    (outside : ∀ j, j< pos+pre.length ∨ pos+pre.length+xs.length*width≤ j →
      readBit d.mem base j=readBit c.mem base j) :
    HeaderImage d base pos (pre ++ (counterFields width ys ++ flags)) := by
  obtain ⟨head,body⟩ := (header_image_append_iff c pre _).mp old
  obtain ⟨_,tail⟩ := (header_image_append_iff c _ flags).mp body
  apply (header_image_append_iff d pre _).mpr
  refine ⟨fun j hj => (outside _ (.inl (by omega))).trans (head j hj),?_⟩
  apply (header_image_append_iff d _ flags).mpr
  refine ⟨(counter_fields_image d ys).mpr next,?_⟩
  rw [counter_fields_length,size]
  rw [counter_fields_length] at tail
  exact fun j hj => (outside _ (.inr (Nat.le_add_right _ _))).trans (tail j hj)

end ExactPatternStream.CounterProof
end

/- Stage.HashDimensions -/
section
namespace ExactPatternStream.HashProof
open ExactPatternStream

theorem hash_width (L b : ℕ) (s : HSeed L b) (x : List Bool) (hx : x.length=L) :
    (hashEval L b s x).length=b := by
  classical
  unfold hashEval
  split_ifs with hab small
  · simp [hx]; omega
  · simp
  · have hd:=at_least_three_blocks (Nat.lt_of_not_ge hab) (show 4≤ b by omega)
    have hw : (applyRounds (List.ofFn s) (hashPhi L b x)).length=2 := by
      rw [rounds_len,List.length_ofFn]
      simpa [hashRounds,hab,small,hashPhi] using rounds_reach (hashBlocks L b) (by omega)
    obtain ⟨a,c,he⟩:=List.length_eq_two.mp hw
    rw [he]; simp [hashPsi,natBits,hashQ]; omega

end ExactPatternStream.HashProof
end

/- Stage.RegisterCircuit -/
section
namespace ExactPatternStream.MachineProof
open DynBrooks

theorem reg_circuit {w : ℕ} (Q : Program) (ω : ℕ→BitVec w) (s : List Assignment) (c : Config w)
    (code : ∀ i< s.length,Q[c.pc+i]?=(s[i]?.map Assignment.instr)) :
    let d:=run Q ω c s.length
    d.pc=c.pc+s.length ∧ d.mem=regEval s c.mem ∧ d.input=c.input ∧ d.output=c.output ∧
      d.coinPos=c.coinPos ∧ d.written=c.written∪regCells s := by
  induction s generalizing c with
  | nil => simp [run,regEval,regCells]
  | cons a xs ih =>
    have inst : Q[c.pc]?=some a.instr := by simpa using code 0 (by simp)
    let d:=c.assign a.dst (a.op.eval (c.mem a.left) (c.mem a.right))
    have one : step Q ω c=d := by
      obtain ⟨op,k,u,v⟩:=a
      cases op <;> simp [step,inst,Assignment.instr,RegOp.eval,d] at *
    have tail : ∀ i< xs.length,Q[d.pc+i]?=(xs[i]?.map Assignment.instr) := by
      intro i hi
      simpa [d,Config.assign,Nat.add_assoc,Nat.add_comm, Nat.add_left_comm] using code (i+1) (by simpa)
    have rest:=ih d tail
    dsimp only at rest ⊢
    rw [List.length_cons,show xs.length+1=1+xs.length by omega,run_add]
    rw [show run Q ω c 1=d from one]
    obtain ⟨pc,mem,inp,out,cur,wr⟩:=rest
    refine ⟨by rw [pc]; dsimp [d,Config.assign]; omega,mem,inp,out,cur,?_⟩
    rw [wr]
    simp [d,Config.assign,regCells,Finset.union_insert]

end ExactPatternStream.MachineProof
end

/- Stage.LabelCode -/
section
namespace ExactPatternStream.SoundProof
open ExactPatternStream

theorem counter_fields {σ m : ℕ} {z : ℕ×ℕ} (h : IsCounter (kCnt σ m) z)
    (hv : val z≤2^bigL σ m) : z.1<2^(kCnt σ m+1) ∧ z.2<2^expBits σ m := by
  refine ⟨h.1,?_⟩
  have hb : bigL σ m+1≤2^expBits σ m := Nat.le_pow_clog (by decide) _
  by_cases hz : z.1=0
  · have he:=h.2 (by rw [hz]; positivity); omega
  · have le : 2^z.2≤ val z := by unfold val; exact Nat.le_mul_of_pos_left _ (by omega)
    have exp := (Nat.pow_le_pow_iff_right (by decide : 1<2)).mp (le.trans hv)
    omega

end ExactPatternStream.SoundProof
end

/- Stage.FieldArithmetic -/
section
namespace ExactPatternStream.ImplementationProof
open DynBrooks MachineProof

theorem residual_square_fits (k n m σ : ℕ) (hmn : m≤ n) (hn : 3≤ n) (hσ : σ≤ n^k) :
    let p : ℕ := residualPrime n m σ
    p*p ≤ 2^((2*(64*(k+1)+33))*ell n) := by
  let C := 64*(k+1)+33
  let p : ℕ := residualPrime n m σ
  have h2 : (1:ℝ)<2 := by norm_num
  have hp : (0:ℝ)< p := by exact_mod_cast (residualPrime n m σ).property.pos
  have hnpos : (0:ℝ)< n := by exact_mod_cast (by omega : 0< n)
  have hlog := (residualPrime_bounds k n m σ hmn hn hσ).2
  have hell := MainProof.lt_pow_ell n
  have hlogn := Real.logb_le_logb_of_le h2 hnpos
    (show (n:ℝ)≤(2:ℝ)^(ell n) by exact_mod_cast hell.le)
  rw [Real.logb_pow,Real.logb_self_eq_one h2,mul_one] at hlogn
  have hcap : p≤2^(C*ell n) := by
    have hh : Real.logb 2 p ≤ Real.logb 2 ((2:ℝ)^(C*ell n)) := by
      rw [Real.logb_pow,Real.logb_self_eq_one h2,mul_one,Nat.cast_mul]
      exact hlog.trans (mul_le_mul_of_nonneg_left hlogn (by positivity))
    exact_mod_cast (Real.logb_le_logb h2 hp (by positivity)).mp hh
  calc
    p*p ≤ 2^(C*ell n)*2^(C*ell n) := Nat.mul_le_mul hcap hcap
    _ = _ := by rw [←pow_add]; congr 1; dsimp [C]; ring

end ExactPatternStream.ImplementationProof
end

/- Stage.PackedLabelRAM -/
section
namespace ExactPatternStream.MachineProof
open SoundProof ImplementationProof

theorem seeded_label_word_fits (k n m σ i : ℕ) (hmn : m ≤ n) (hn : 3 ≤ n)
    (small : n ≤ 2*m) (nonempty : 1 ≤ σ) (alphabet : σ ≤ n^k) :
    levelBits σ m i ≤ (2*(64*(k+1)+33))*ell n := by
  let A := Nat.clog 2 (m+σ)
  let L := bigL σ m
  let w := (2*(64*(k+1)+33))*ell n
  let p : ℕ := residualPrime n m σ
  have A2 : 2 ≤ A := by
    by_contra! insufficient
    have b : m+σ ≤ 2^A := Nat.le_pow_clog (by decide) _
    have h : 2^A ≤ 2^1 := Nat.pow_le_pow_right (by decide) (by omega)
    omega
  have qBound : Nat.clog 2 L ≤ 2*A := by
    apply Nat.clog_le_of_le_pow
    change 8*A ≤ 2^(2*A)
    rcases Nat.eq_or_lt_of_le A2 with h | h
    · rw [← h]
      decide
    · calc
        8*A ≤ 8*2^A := Nat.mul_le_mul_left _ Nat.lt_two_pow_self.le
        _ = 2^(3+A) := by rw [pow_add]; rfl
        _ ≤ 2^(2*A) := Nat.pow_le_pow_right (by decide) (by omega)
  have pAbove : 2^(4*L) < p := (residualPrime_bounds k n m σ hmn hn alphabet).1
  have pSquare : p*p ≤ 2^w := residual_square_fits k n m σ hmn hn alphabet
  have squareBelow : 2^(8*L) < p*p := by
    rw [show 8*L=4*L+4*L by omega,pow_add]
    exact Nat.mul_lt_mul_of_lt_of_lt pAbove pAbove
  have wLarge : 8*L < w := (Nat.pow_lt_pow_iff_right (by decide : 1 < 2)).mp (squareBelow.trans_le pSquare)
  have LA : L=8*A := rfl
  obtain ⟨_,root,rest⟩ := packed_widths nonempty (by omega : 1 ≤ m)
  cases i with
  | zero =>
    apply root.trans
    change L ≤ w
    omega
  | succ j =>
    apply (rest (j+1) (by omega)).trans
    change 2*(16*Nat.clog 2 L) ≤ w
    omega

end ExactPatternStream.MachineProof
end

/- Stage.LinearEvaluation -/
section
namespace ExactPatternStream.MachineProof
open DynBrooks

private theorem lemma92LinearEvaluation_step_local {w : ℕ} (ω : ℕ → BitVec w) (c : Config w) {P : Program} {I : Instr}
    (lookup : P[c.pc]?=some I) (ok : isStraight I=true) :
    step P ω c=localInstruction ω c I ∧ (step P ω c).pc=c.pc+1 := by
  cases I <;> simp [isStraight] at ok <;> simp [localInstruction,atBase,step,lookup,Config.assign]

theorem run_instruction_fold {w : ℕ} (ω : ℕ → BitVec w) (P body : Program) (c : Config w)
    (lookup : ∀ i, i < body.length → P[c.pc+i]?=body[i]?)
    (straight : body.all isStraight=true) :
    run P ω c body.length=body.foldl (localInstruction ω) c := by
  induction body generalizing c with
  | nil => rfl
  | cons op ops ih =>
    have li : P[c.pc]?=some op := by simpa using lookup 0 (by simp)
    simp only [List.all_cons,Bool.and_eq_true] at straight
    obtain ⟨act,pc⟩:=lemma92LinearEvaluation_step_local ω c li straight.1
    rw [List.length_cons,run_succ_first,List.foldl_cons,←act]
    apply ih _ _ straight.2
    intro i hi
    have l:=lookup (i+1) (by simpa using hi)
    simpa [pc,Nat.add_assoc,Nat.add_comm 1 i] using l

theorem own_instruction_fold {w : ℕ} (ω : ℕ → BitVec w) (body : Program) (c : Config w)
    (pc : c.pc=0) (straight : body.all isStraight=true) :
    run body ω c body.length=body.foldl (localInstruction ω) c :=
  run_instruction_fold ω body body c (by simp [pc]) straight

end ExactPatternStream.MachineProof
end

/- Stage.HashReaderPacked -/
section
namespace ExactPatternStream.HashProof
open DynBrooks PackedRAM MachineProof

theorem lowBits_bit {w q : ℕ} (hq : q ≤ w) (j : ℕ) : (lowBits w q).getLsbD j=decide (j < q) := by
  rw [lowBits,BitVec.getLsbD_ushiftRight,BitVec.getLsbD_allOnes]
  rw [decide_eq_decide]
  omega

theorem windowBits_bit {w o q : ℕ} (lo hi : BitVec w) (ho : o < w) (hq : q ≤ w) (j : ℕ) :
    (windowBits lo hi o q).getLsbD j =
      if j < q then if o+j < w then lo.getLsbD (o+j) else hi.getLsbD (o+j-w) else false := by
  rw [windowBits,BitVec.getLsbD_and,BitVec.getLsbD_or,BitVec.getLsbD_ushiftRight,
    BitVec.getLsbD_shiftLeft,lowBits_bit hq]
  by_cases hj : j < q
  · have jw : j < w := by omega
    by_cases h : o+j < w
    · simp [hj,h,jw,show j < w-o by omega]
    · simp [hj,h,jw,show ¬j < w-o by omega,BitVec.getLsbD_of_ge lo _ (by omega : w ≤ o+j),
        show j-(w-o)=o+j-w by omega]
  · simp [hj]

theorem heap_window {w : ℕ} (hw : 0 < w) (mem : ℕ→BitVec w) (base i q : ℕ) (hq : q ≤ w) (j : ℕ) :
    (windowBits (mem (base+i/w)) (mem (base+i/w+1)) (i%w) q).getLsbD j =
      (if j < q then readBit mem base (i+j) else false) := by
  have ho:=Nat.mod_lt i hw
  rw [windowBits_bit _ _ ho hq]
  by_cases hj : j < q
  · rw [if_pos hj,if_pos hj]
    have pos : i+j=i%w+j+(i/w)*w := by have e:=Nat.div_add_mod' i w; omega
    rw [readBit,pos,Nat.add_mul_div_right _ _ hw,Nat.add_mul_mod_self_right]
    by_cases small : i%w+j < w
    · simp [small,Nat.div_eq_of_lt small,Nat.mod_eq_of_lt small]
    · have rem : (i%w+j-w) < w := by omega
      have mod : (i%w+j)%w=i%w+j-w := by rw [Nat.mod_eq_sub_mod (by omega),Nat.mod_eq_of_lt rem]
      have div : (i%w+j)/w=1 := by
        have upper : (i%w+j)/w<2 := (Nat.div_lt_iff_lt_mul hw).mpr (by omega)
        have lower : 1≤(i%w+j)/w := (Nat.le_div_iff_mul_le hw).mpr (by omega)
        omega
      simp [small,mod,div]; congr 2 <;> omega
  · simp [hj]

theorem get_field_word {w base i q : ℕ} (hw : 0 < w) (hq : q ≤ w) (ω : ℕ→BitVec w) (c : Config w)
    (pc : c.pc=0) (ix : (c.mem 1).toNat=i) (sw : (c.mem 2).toNat=w)
    (bs : (c.mem 3).toNat=base) (field : (c.mem 4).toNat=q)
    (safe : 11 ≤ base) (cap : base+i/w+1<2^w) :
    (run getFieldCode ω c 16).mem 7=windowBits (c.mem (base+i/w)) (c.mem (base+i/w+1)) (i%w) q := by
  have ho:=Nat.mod_lt i hw
  have one : (BitVec.ofNat w 1).toNat=1 := Nat.mod_eq_of_lt (Nat.one_lt_two_pow_iff.mpr hw.ne')
  have val (a b : BitVec w) (leq : b.toNat ≤ a.toNat) : (a-b).toNat=a.toNat-b.toNat := by
    have hb:=b.isLt
    have ha:=a.isLt
    rw [BitVec.toNat_sub,show 2^w-b.toNat+a.toNat=2^w+(a.toNat-b.toNat) by omega]
    simp [Nat.mod_eq_of_lt (show a.toNat-b.toNat<2^w by omega)]
  have address : (c.mem 3+c.mem 1/c.mem 2).toNat=base+i/w := by
    simp [BitVec.toNat_add,BitVec.toNat_udiv,bs,ix,sw,Nat.mod_eq_of_lt (show base+i/w<2^w by omega)]
  have next : (c.mem 3+c.mem 1/c.mem 2+1).toNat=base+i/w+1 := by
    rw [BitVec.toNat_add,address]; simp [one,Nat.mod_eq_of_lt cap]
  have nextNat : ((c.mem 3).toNat+(c.mem 1).toNat/(c.mem 2).toNat+1)%2^w=base+i/w+1 := by
    rw [bs,ix,sw,Nat.mod_eq_of_lt cap]
  have off : (c.mem 1%c.mem 2).toNat=i%w := by simp [BitVec.toNat_umod,ix,sw]
  have delta : (c.mem 2-c.mem 1%c.mem 2).toNat=w-i%w := by
    rw [val _ _ (by rw [off,sw]; omega),off,sw]
  have shift : (c.mem 2-c.mem 4).toNat=w-q := by
    rw [val _ _ (by rw [field,sw]; exact hq),sw,field]
  have r0 (k : ℕ) (hk : k < 11) : k≠base+i/w :=
    (hk.trans_le (safe.trans (Nat.le_add_right _ _))).ne
  have r1 (k : ℕ) (hk : k < 11) : k≠base+i/w+1 :=
    (hk.trans_le (safe.trans ((Nat.le_add_right base (i/w)).trans (Nat.le_succ _)))).ne
  have a0 (k : ℕ) (hk : k < 11) : base+i/w≠k := Ne.symm (r0 k hk)
  have a1 (k : ℕ) (hk : k < 11) : base+i/w+1≠k := Ne.symm (r1 k hk)
  rw [show 16=getFieldCode.length by rfl,own_instruction_fold ω getFieldCode c pc (by decide)]
  simp [getFieldCode,localInstruction,atBase,step,Config.assign,Function.update,BitVec.udiv_eq,
    BitVec.umod_eq,address,next,nextNat,off,shift,delta,a0,a1,r0,r1,BitVec.neg_one_eq_allOnes,
    Nat.mod_eq_of_lt cap,windowBits,lowBits]

theorem packed_field_read {w base i q : ℕ} (hw : 0 < w) (hq : q ≤ w) (ω : ℕ→BitVec w) (c : Config w)
    (pc : c.pc=0) (ix : (c.mem 1).toNat=i) (sw : (c.mem 2).toNat=w)
    (bs : (c.mem 3).toNat=base) (field : (c.mem 4).toNat=q)
    (safe : 11 ≤ base) (cap : base+i/w+1<2^w) (j : ℕ) :
    ((run getFieldCode ω c 16).mem 7).getLsbD j=if j < q then readBit c.mem base (i+j) else false := by
  rw [get_field_word hw hq ω c pc ix sw bs field safe cap,heap_window hw _ _ _ _ hq]

end ExactPatternStream.HashProof
end

/- Stage.HashReaderPackedWrite -/
section
namespace ExactPatternStream.HashProof
open DynBrooks PackedRAM MachineProof

private theorem lemma92HashReaderPackedWrite_masked_bit {w : ℕ} (old mask src : BitVec w) (j : ℕ) :
    (maskedWord old mask src).getLsbD j=if mask.getLsbD j then src.getLsbD j else old.getLsbD j := by
  cases a : old.getLsbD j <;> cases b : mask.getLsbD j <;> cases d : src.getLsbD j <;>
    simp [maskedWord,a,b,d]

theorem write_window_lo {w q : ℕ} (hq : q ≤ w) (lo hi src : BitVec w) (o j : ℕ) (hj : j < w) :
    ((writeWindow lo hi src o q).1).getLsbD j=
      if o ≤ j ∧ j < o+q then src.getLsbD (j-o) else lo.getLsbD j := by
  simp only [writeWindow,lemma92HashReaderPackedWrite_masked_bit,BitVec.getLsbD_shiftLeft,hj,decide_true,Bool.true_and,lowBits_bit hq]
  by_cases h : j < o
  · simp [h,(Nat.not_le.mpr h)]
  · by_cases hi : j < o+q
    · simp [h,hi,show o ≤ j by omega,show j-o < q by omega]
    · simp [h,hi,show ¬j-o < q by omega]

theorem write_window_hi {w q : ℕ} (hq : q ≤ w) (lo hi src : BitVec w) (o j : ℕ) :
    ((writeWindow lo hi src o q).2).getLsbD j=
      if w-o+j < q then src.getLsbD (w-o+j) else hi.getLsbD j := by
  simp [writeWindow,lemma92HashReaderPackedWrite_masked_bit,lowBits_bit hq]

theorem write_field_bit {w : ℕ} (hw : 0 < w) (mem : ℕ→BitVec w) (base i q : ℕ)
    (src : BitVec w) (hq : q ≤ w) (j : ℕ) :
    readBit (writeField mem base i q src) base j =
      if i ≤ j ∧ j < i+q then src.getLsbD (j-i) else readBit mem base j := by
  have hi:=Nat.mod_lt i hw
  have hj:=Nat.mod_lt j hw
  have di:=Nat.div_add_mod' i w
  have dj:=Nat.div_add_mod' j w
  by_cases same : j/w=i/w
  · have addr : base+j/w=base+i/w := by rw [same]
    have memE : writeField mem base i q src (base+j/w) =
        (writeWindow (mem (base+i/w)) (mem (base+i/w+1)) src (i%w) q).1 := by
      rw [addr]
      simp [writeField, Nat.ne_of_lt (Nat.lt_succ_self (base+i/w))]
    rw [same] at dj
    have eq : (i%w ≤ j%w ∧ j%w < i%w+q) ↔ (i ≤ j ∧ j < i+q) := by omega
    have diff : j%w-i%w=j-i := by omega
    unfold readBit
    rw [memE,write_window_lo hq _ _ _ _ _ hj]
    simp only [eq]
    rw [diff,addr]
  by_cases next : j/w=i/w+1
  · have addr : base+j/w=base+i/w+1 := by omega
    have memE : writeField mem base i q src (base+j/w) =
        (writeWindow (mem (base+i/w)) (mem (base+i/w+1)) src (i%w) q).2 := by
      rw [addr]
      simp [writeField]
    rw [next,Nat.add_mul,one_mul] at dj
    have eq : w-i%w+j%w < q ↔ i ≤ j ∧ j < i+q := by omega
    have diff : w-i%w+j%w=j-i := by omega
    unfold readBit
    rw [memE,write_window_hi hq]
    simp only [eq]
    rw [diff,addr]
  have ne0 : base+j/w≠base+i/w := by omega
  have ne1 : base+j/w≠base+i/w+1 := by omega
  have out : ¬(i ≤ j ∧ j < i+q) := by
    rintro ⟨hle,hrt⟩
    have jm : i/w ≤ j/w := Nat.div_le_div_right hle
    have upper : j/w ≤ i/w+1 := by
      have bound : j<(i/w+2)*w := by rw [Nat.add_mul]; omega
      have v: j/w < i/w+2 := (Nat.div_lt_iff_lt_mul hw).mpr bound
      omega
    omega
  simp [readBit,writeField,Function.update_of_ne ne1,Function.update_of_ne ne0,out]

set_option maxRecDepth 8000 in
set_option maxHeartbeats 1200000 in
theorem put_field_words {w base i q : ℕ} (hw : 0 < w) (hq : q ≤ w) (ω : ℕ→BitVec w) (c : Config w)
    (pc : c.pc=0) (ix : (c.mem 1).toNat=i) (sw : (c.mem 2).toNat=w)
    (bs : (c.mem 3).toNat=base) (fw : (c.mem 4).toNat=q)
    (safe : 16 ≤ base) (cap : base+i/w+1<2^w) (r : ℕ) (hr : 16 ≤ r) :
    (run putFieldCode ω c 26).mem r = writeField c.mem base i q (c.mem 15) r := by
  have ho:=Nat.mod_lt i hw
  have one : (BitVec.ofNat w 1).toNat=1 := Nat.mod_eq_of_lt (Nat.one_lt_two_pow_iff.mpr hw.ne')
  have val (a b : BitVec w) (leq : b.toNat ≤ a.toNat) : (a-b).toNat=a.toNat-b.toNat := by
    have hb:=b.isLt
    have ha:=a.isLt
    rw [BitVec.toNat_sub,show 2^w-b.toNat+a.toNat=2^w+(a.toNat-b.toNat) by omega]
    simp [Nat.mod_eq_of_lt (show a.toNat-b.toNat<2^w by omega)]
  have address : (c.mem 3+c.mem 1/c.mem 2).toNat=base+i/w := by
    simp [BitVec.toNat_add,BitVec.toNat_udiv,bs,ix,sw,Nat.mod_eq_of_lt (show base+i/w<2^w by omega)]
  have next : (c.mem 3+c.mem 1/c.mem 2+1).toNat=base+i/w+1 := by
    rw [BitVec.toNat_add,address]; simp [one,Nat.mod_eq_of_lt cap]
  have nextNat : ((c.mem 3).toNat+(c.mem 1).toNat/(c.mem 2).toNat+1)%2^w=base+i/w+1 := by
    rw [bs,ix,sw,Nat.mod_eq_of_lt cap]
  have off : (c.mem 1%c.mem 2).toNat=i%w := by simp [BitVec.toNat_umod,ix,sw]
  have delta : (c.mem 2-c.mem 1%c.mem 2).toNat=w-i%w := by
    rw [val _ _ (by rw [off,sw]; omega),off,sw]
  have shift : (c.mem 2-c.mem 4).toNat=w-q := by
    rw [val _ _ (by rw [fw,sw]; exact hq),sw,fw]
  have r0 (k : ℕ) (hk : k < 16) : k≠base+i/w :=
    (hk.trans_le (safe.trans (Nat.le_add_right _ _))).ne
  have r1 (k : ℕ) (hk : k < 16) : k≠base+i/w+1 :=
    (hk.trans_le (safe.trans ((Nat.le_add_right base (i/w)).trans (Nat.le_succ _)))).ne
  have a0 (k : ℕ) (hk : k < 16) : base+i/w≠k := Ne.symm (r0 k hk)
  have a1 (k : ℕ) (hk : k < 16) : base+i/w+1≠k := Ne.symm (r1 k hk)
  rw [show 26=putFieldCode.length by rfl,own_instruction_fold ω putFieldCode c pc (by decide)]
  have reg (k : ℕ) (hk : k < 16) : r≠k := (hk.trans_le hr).ne.symm
  by_cases e : r=base+i/w <;> by_cases f : r=base+i/w+1
  · omega
  all_goals simp [putFieldCode,localInstruction,atBase,step,Config.assign,Function.update,BitVec.udiv_eq,
    BitVec.umod_eq,address,next,nextNat,off,shift,delta,a0,a1,r0,r1,BitVec.neg_one_eq_allOnes,
    Nat.mod_eq_of_lt cap,writeField,
    writeWindow,maskedWord,lowBits,e,f,reg]

theorem packed_field_write {w base i q : ℕ} (hw : 0 < w) (hq : q ≤ w) (ω : ℕ→BitVec w) (c : Config w)
    (pc : c.pc=0) (ix : (c.mem 1).toNat=i) (sw : (c.mem 2).toNat=w)
    (bs : (c.mem 3).toNat=base) (fw : (c.mem 4).toNat=q)
    (safe : 16 ≤ base) (cap : base+i/w+1<2^w) (j : ℕ) :
    readBit (run putFieldCode ω c 26).mem base j =
      if i ≤ j ∧ j < i+q then (c.mem 15).getLsbD (j-i) else readBit c.mem base j := by
  rw [←write_field_bit hw c.mem base i q (c.mem 15) hq j]
  unfold readBit
  rw [put_field_words hw hq ω c pc ix sw bs fw safe cap _ (safe.trans (Nat.le_add_right _ _))]

end ExactPatternStream.HashProof
end

/- Stage.PackedFieldStoreFrame -/
section
namespace ExactPatternStream.HashProof
open DynBrooks PackedRAM MachineProof

private theorem lemma92PackedFieldStoreFrame_put_field_straight (I : Instr) (h : I ∈ putFieldCode) :
    FallThrough I := by
  simp only [putFieldCode,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|
    rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> trivial

set_option maxRecDepth 8000 in
set_option maxHeartbeats 1200000 in
private theorem lemma92PackedFieldStoreFrame_put_field_local_frame {w base i : ℕ} (hw : 0< w)
    (ω : ℕ → BitVec w) (c : Config w) (pc : c.pc=0) (index : (c.mem 1).toNat=i)
    (width : (c.mem 2).toNat=w) (area : (c.mem 3).toNat=base) (safe : 16≤ base)
    (cap : base+i/w+1<2^w) :
    let d := run putFieldCode ω c 26
    d.input=c.input ∧ d.output=c.output ∧ d.coinPos=c.coinPos ∧
    d.written ⊆ c.written∪putFieldCells base i w := by
  have address : ((c.mem 3).toNat+(c.mem 1).toNat/(c.mem 2).toNat)%2^w=base+i/w := by
    rw [index,width,area,Nat.mod_eq_of_lt (by omega)]
  have scratch (r : ℕ) (hr : r<16) : r≠base+i/w :=
    (hr.trans_le (safe.trans (Nat.le_add_right _ _))).ne
  have writer (r : ℕ) (hr : r<16) : r∈c.written∪putFieldCells base i w :=
    Finset.mem_union_right _ (Finset.mem_union_left _ (Finset.mem_range.mpr hr))
  have word0 : base+i/w ∈ c.written∪putFieldCells base i w := by simp [putFieldCells]
  have word1 : base+i/w+1 ∈ c.written∪putFieldCells base i w := by simp [putFieldCells]
  rw [show 26=putFieldCode.length by rfl,own_instruction_fold ω putFieldCode c pc (by decide)]
  simp [putFieldCode,localInstruction,atBase,step,Config.assign,Function.update,
    BitVec.udiv_eq,address,Nat.mod_eq_of_lt cap,BitVec.toNat_one hw,scratch,Finset.insert_subset_iff,word0,word1,writer,
    Finset.subset_union_left]

set_option maxHeartbeats 1600000 in
set_option maxRecDepth 4000 in

theorem inline_packed_field_store {Q : Program} {w entry base i q : ℕ}
    (code : ∀ j<26,Q[entry+j]?=putFieldCode[j]?)
    (ω : ℕ → BitVec w) (c : Config w) (pc : c.pc=entry)
    (hw : 0< w) (hq : q≤ w) (index : (c.mem 1).toNat=i) (width : (c.mem 2).toNat=w)
    (area : (c.mem 3).toNat=base) (field : (c.mem 4).toNat=q)
    (safe : 16≤ base) (cap : base+i/w+1<2^w) :
    let d := run Q ω c 26
    d.pc=entry+26 ∧ d.input=c.input ∧ d.output=c.output ∧ d.coinPos=c.coinPos ∧
    (∀ j,readBit d.mem base j =
      if i ≤ j ∧ j < (i + q) then (c.mem 15).getLsbD (j-i) else readBit c.mem base j) ∧
    (∀ a∉putFieldCells base i w,d.mem a=c.mem a) ∧
    ∀ t≤26,(run Q ω c t).written ⊆ c.written∪putFieldCells base i w := by
  let z : Config w := {c with pc:=0}
  have start : atBase entry z=c := by cases c; simp_all [z,atBase]
  obtain ⟨loc,halt⟩ := inline_block ω (base:=entry) (Q:=putFieldCode)
    code lemma92PackedFieldStoreFrame_put_field_straight z rfl 26 (by decide)
  rw [start] at loc
  obtain ⟨input,output,coin,writes⟩ := lemma92PackedFieldStoreFrame_put_field_local_frame hw ω z rfl index width area safe cap
  have bits (j : ℕ) :=
    packed_field_write hw hq ω z rfl index width area field safe cap j
  have keeps (a : ℕ) (away : a∉putFieldCells base i w) :
      (run putFieldCode ω z 26).mem a=z.mem a := by
    have outside : 16≤ a ∧ a≠base+i/w ∧ a≠base+i/w+1 := by
      simpa [putFieldCells,not_lt,and_assoc,and_comm,and_left_comm] using away
    rw [put_field_words hw hq ω z rfl index width area field safe cap a outside.1]
    simp [writeField,Function.update_of_ne outside.2.1,Function.update_of_ne outside.2.2]
  generalize hResult : run putFieldCode ω z 26 = result at loc halt input output coin writes bits keeps
  dsimp only
  rw [loc]
  refine ⟨congrArg (entry+·) halt,input,output,coin,bits,keeps,?_⟩
  intro t ht
  apply (run_written_mono Q ω c ht).trans
  rw [loc]
  exact writes

end ExactPatternStream.HashProof
end

/- Stage.ExpansionAlign -/
section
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
    {j : ℕ} (hj : j< S.length) :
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
    (hn : ∀ i< S.length, ρ i≠j) : (expand S ρ z).getD j z=z := by
  have he : (List.range S.length).find? (fun i => ρ i == j)=none := by
    apply List.find?_eq_none.mpr
    intro k hk
    simp [hn k (List.mem_range.mp hk)]
  by_cases hj : j< ρ S.length <;>
    simp [expand,List.getD_eq_getElem?_getD,List.getElem?_map,List.getElem?_range,hj,he]

end ExactPatternStream.CompletenessProof
end

/- Stage.LeafPrefix -/
section
namespace ExactPatternStream.CompletenessProof
open ExactPatternStream

theorem leaves_append (P T : List ParseTree) : leavesOf (P++T)=leavesOf P ++ leavesOf T := by
  simp [leavesOf]

theorem prefix_split {A : Type*} (s : List A) (i j : ℕ) (h : i ≤ j) :
    s.take j=s.take i++slice s i j := by
  unfold slice
  rw [← List.take_add, Nat.add_sub_of_le h]

theorem position_split {α : Type*} (S : List α) (r : ℕ → ℕ) (h : StrictMono r)
    (pad : α) (q : ℕ) (hq : q< S.length) :
    let H:=expand S r pad
    slice H (r q) (r (q+1)) =
      S[q] :: List.replicate (r (q+1)-r q-1) pad := by
  let H := expand S r pad
  have hspan : r q< r (q+1) := h (Nat.lt_succ_self q)
  have hmax : r (q+1) ≤ H.length := by simpa [H,expand] using h.monotone hq
  have hlen : (slice H (r q) (r (q+1))).length = r (q+1)-r q := by simp [slice]; omega
  change slice H (r q) (r (q+1)) = _
  have hlenR : (slice H (r q) (r (q+1))).length=(S[q] :: List.replicate (r (q+1)-r q-1) pad).length := by
    rw [hlen]; simp only [List.length_cons,List.length_replicate]; omega
  apply List.ext_getElem hlenR
  intro i hi _
  rw [hlen] at hi
  have hxi : r q+i< H.length := by omega
  cases i with
  | zero =>
    have he := expand_eq S r pad h hq
    simpa [H,slice,List.getD_eq_getElem?_getD,List.getElem?_eq_getElem (show r q< H.length by omega),
      List.getElem?_eq_getElem hq] using he
  | succ i =>
    have he := expand_other S r pad (r q+(i+1)) (by
      intro k _ hk
      have hl : q< k := h.lt_iff_lt.mp (by omega)
      have hu : k< q+1 := h.lt_iff_lt.mp (by omega)
      omega)
    simpa [slice,List.getD_eq_getElem?_getD,List.getElem?_eq_getElem hxi,H] using he

theorem erase_pad_leaves (i w n : ℕ) :
    erase (leavesOf (List.replicate n (ParseTree.padding i w))) .hash=[] := by
  induction n with
  | zero => rfl
  | succ n ih =>
    simpa [List.replicate_succ,leavesOf,ParseTree.leaves,erase,List.filter_append] using ih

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
      List.take_succ_eq_append_getElem (by omega : q< S.length)]
    simp only [leaves_append,List.singleton_append]
    change erase (leavesOf (H.take (r q)) ++ (S[q].leaves ++
      leavesOf (List.replicate (r (q+1)-r q-1) (.padding i w)))) .hash = _
    simp only [erase,List.filter_append] at ih ⊢
    rw [ih]
    have hp := erase_pad_leaves i w (r (q+1)-r q-1)
    simp only [erase] at hp
    simp [hp,leavesOf,ParseTree.leaves]

end ExactPatternStream.CompletenessProof
end

/- Stage.EndpointTransport -/
section
namespace ExactPatternStream.CompletenessProof
open ExactPatternStream

theorem flat_length {A B : Type*} (f : A → List B) (xs : List A) (q : ℕ)
    (h : ∀ x ∈ xs, (f x).length = q) : (xs.flatMap f).length = xs.length*q := by
  induction xs with
  | nil => simp
  | cons x xs ih =>
    simp [h x (by simp), ih (fun a ha => h a (by simp [ha])), Nat.add_mul, Nat.add_comm]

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

end ExactPatternStream.CompletenessProof
end

/- Stage.ForestGroups -/
section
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
end

/- Stage.PadGeometry -/
section
namespace ExactPatternStream.CompletenessProof
open ExactPatternStream

private theorem lemma92PadGeometry_trigger_separation {α : Type*} [DecidableEq α]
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

private theorem lemma92PadGeometry_slice_len {α : Type*} (S : List α) {p y : ℕ} (hy : y ≤ S.length) :
    (slice S p y).length = y-p := by simp [slice]; omega

private theorem lemma92PadGeometry_valid_tail {α : Type*} {S : List α} {u v : α} {c p a : ℕ} {xs : List ℕ}
    (h : lemma92PadGeometry_Valid S u v c p (a::xs)) : lemma92PadGeometry_Valid S u v c (a+c+1) xs :=
  ⟨(List.pairwise_cons.mp h.sep).2, fun z hz =>
    ⟨(List.pairwise_cons.mp h.sep).1 z hz, (h.at_pos z (by simp [hz])).2⟩⟩

private theorem lemma92PadGeometry_valid_triggers {α : Type*} [DecidableEq α] (S : List α) (A : List Bool)
    (u v : α) (c : ℕ) (hne : u ≠ v) : lemma92PadGeometry_Valid S u v c 0 (trigOcc S A u c v) := by
  have h : (trigOcc S A u c v).Pairwise (· < ·) := List.pairwise_lt_range.filter _
  refine ⟨h.imp_of_mem (fun hx hy hxy => lemma92PadGeometry_trigger_separation hne hx hy hxy), ?_⟩
  intro a ha
  simp [trigOcc] at ha
  exact ⟨by omega, by omega, ha.2.1⟩

private theorem lemma92PadGeometry_piece_len {α : Type*} (S : List α) (u v hash : α) (c p a : ℕ) (ha : a ≤ S.length) :
    (lemma92PadGeometry_piece S u v hash c p a).length = (a-p) + c + 1 + padCount c (a-p) := by
  simp [lemma92PadGeometry_piece, lemma92PadGeometry_slice_len S ha]; omega

private theorem lemma92PadGeometry_marks_len {n : ℕ} (hn : 0 < n) : (lemma92PadGeometry_marks n).length = n := by simp [lemma92PadGeometry_marks]; omega

private theorem lemma92PadGeometry_loop_lengths {α : Type*} (S : List α) (u v z : α) (c p : ℕ) (xs : List ℕ)
    (hv : lemma92PadGeometry_Valid S u v c p xs) (hp : p ≤ S.length) :
    let R:=padLoop S u c v z p xs
    R.1.length=S.length-p+padShift c S.length p xs ∧ R.2.length=R.1.length := by
  induction xs generalizing p with
  | nil => simp [padLoop,padShift,lemma92PadGeometry_slice_len]
  | cons a xs ih =>
    obtain ⟨hpa,he,_⟩ := hv.at_pos a (.head _)
    have hh := ih (a+c+1) (lemma92PadGeometry_valid_tail hv) he
    let Y:=lemma92PadGeometry_piece S u v z c p a
    let R:=padLoop S u c v z (a+c+1) xs
    have hy : Y.length=a-p+c+1+padCount c (a-p) := lemma92PadGeometry_piece_len S u v z c p a (by omega)
    change (Y++R.1).length=_ ∧ (lemma92PadGeometry_marks Y.length++R.2).length=(Y++R.1).length
    simp only [List.length_append,lemma92PadGeometry_marks_len (show 0< Y.length by omega),padShift,if_pos he]
    change R.1.length=_ ∧ R.2.length=R.1.length at hh
    omega

theorem pad_sizes {α : Type*} [DecidableEq α] (S : List α) (A : List Bool)
    (u v z : α) (c : ℕ) (hne : u≠v) :
    let R:=pad S A u c v z
    R.1.length=padRho S A u c v S.length ∧ R.2.length=R.1.length+1 := by
  have hh := lemma92PadGeometry_loop_lengths S u v z c 0 _ (lemma92PadGeometry_valid_triggers S A u v c hne) (Nat.zero_le _)
  simpa [pad,padRho] using And.intro hh.1 hh.2

private theorem lemma92PadGeometry_shift_at_start (c x : ℕ) (xs : List ℕ) (hx : ∀ z ∈ xs, x ≤ z) :
    padShift c x x xs = 0 := by
  cases xs with
  | nil => rfl
  | cons z zs =>
    have := hx z (by simp)
    simp only [padShift, if_neg (show ¬ z+c+1 ≤ x by omega)]

private theorem lemma92PadGeometry_split_at_trigger {α : Type*} (S : List α) (u v hash : α) (c a p y : ℕ)
    (xs : List ℕ) (h : lemma92PadGeometry_Valid S u v c p xs) (ha : a ∈ xs) (hy : a+c+1 ≤ y) :
    let x := a+c+1
    ∃ (tail : List ℕ) (U : List α) (J : List Bool),
      (∀ z, z ∈ tail ↔ z ∈ xs ∧ x ≤ z) ∧ lemma92PadGeometry_Valid S u v c x tail ∧
      (padLoop S u c v hash p xs).1 = U ++ (padLoop S u c v hash x tail).1 ∧
      (padLoop S u c v hash p xs).2 = J ++ true :: (padLoop S u c v hash x tail).2 ∧
      U.length = x-p+padShift c x p xs ∧ J.length+1 = U.length ∧
      padShift c y p xs = padShift c x p xs + padShift c y x tail := by
  dsimp only
  induction xs generalizing p with
  | nil => simp at ha
  | cons z zs ih =>
    obtain ⟨hpz, hend, _⟩ := h.at_pos z (by simp)
    let Y := lemma92PadGeometry_piece S u v hash c p z
    have hlen : Y.length = (z-p)+c+1+padCount c (z-p) := lemma92PadGeometry_piece_len S u v hash c p z (by omega)
    have hvalid := lemma92PadGeometry_valid_tail h
    rcases List.mem_cons.mp ha with heq|ha'
    · subst a
      have hzero := lemma92PadGeometry_shift_at_start c (z+c+1) zs (fun k hk => (hvalid.at_pos k hk).1)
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
      refine ⟨tail, Y++U, lemma92PadGeometry_marks Y.length ++ J, ?_, hv, ?_, ?_, ?_, ?_, ?_⟩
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
      · change lemma92PadGeometry_marks Y.length ++ (padLoop S u c v hash (z+c+1) zs).2 = _
        simp only [hj, List.append_assoc]
      · simp only [List.length_append, padShift, if_pos (show z+c+1 ≤ a+c+1 by omega)]
        omega
      · rw [List.length_append, lemma92PadGeometry_marks_len (by omega), List.length_append]; omega
      · simp only [padShift, if_pos (show z+c+1 ≤ y by omega), if_pos (show z+c+1 ≤ a+c+1 by omega)]
        omega

private theorem lemma92PadGeometry_piece_dvd (c x : ℕ) : c+2 ∣ x+c+1+padCount c x := by
  have h := Int.dvd_emod_sub_self (x:=1-(x:ℤ)) (m:=(c:ℤ)+2)
  have hnon := Int.emod_nonneg (1-(x:ℤ)) (show (c:ℤ)+2≠0 by omega)
  have he : (padCount c x:ℤ)= (1-(x:ℤ))%((c:ℤ)+2) := Int.toNat_of_nonneg hnon
  have h' := dvd_add (dvd_refl ((c:ℤ)+2)) h
  have hh : (c:ℤ)+2 ∣ (x:ℤ)+c+1+(padCount c x:ℤ)  := by
    rw [he,show (x:ℤ)+c+1+((1-(x:ℤ))%((c:ℤ)+2)) =
      ((c:ℤ)+2)+(((1-(x:ℤ))%((c:ℤ)+2))-(1-(x:ℤ))) by ring]
    exact h'
  exact_mod_cast hh

private theorem lemma92PadGeometry_trigger_dvd_aux {α : Type*} (S : List α) (u v : α) (c p a : ℕ)
    (xs : List ℕ) (hv : lemma92PadGeometry_Valid S u v c p xs) (ha : a∈xs) :
    c+2 ∣ a+c+1-p+padShift c (a+c+1) p xs := by
  induction xs generalizing p with
  | nil => simp at ha
  | cons z zs ih =>
    obtain ⟨hpz,_,_⟩ := hv.at_pos z (.head _)
    have hval := lemma92PadGeometry_valid_tail hv
    rcases List.mem_cons.mp ha with rfl|hz
    · rw [padShift,if_pos le_rfl,lemma92PadGeometry_shift_at_start _ _ _ (fun k hk => (hval.at_pos k hk).1)]
      convert lemma92PadGeometry_piece_dvd c (a-p) using 1 <;> omega
    · have hza := (hval.at_pos a hz).1
      have hi := ih _ hval hz
      rw [padShift,if_pos (by omega)]
      have eqn : a+c+1-p+(padCount c (z-p)+padShift c (a+c+1) (z+c+1) zs) =
          (z-p+c+1+padCount c (z-p)) + (a+c+1-(z+c+1)+padShift c (a+c+1) (z+c+1) zs) := by omega
      rw [eqn]; exact dvd_add (lemma92PadGeometry_piece_dvd c (z-p)) hi

theorem trigger_boundary {α : Type*} [DecidableEq α] (S : List α) (A : List Bool)
    (u v z : α) (c a : ℕ) (hne : u≠v) (ha : a∈trigOcc S A u c v) :
    let e := padRho S A u c v (a+c+1)
    c+2 ∣ e ∧ (pad S A u c v z).2.getD e false=true := by
  have hv := lemma92PadGeometry_valid_triggers S A u v c hne
  have hdiv := lemma92PadGeometry_trigger_dvd_aux S u v c 0 a _ hv ha
  obtain ⟨tail,U,J,_,_,_,hJ,hUlen,hJlen,_⟩ := lemma92PadGeometry_split_at_trigger S u v z c a 0 (a+c+1) _ hv ha le_rfl
  have hlen : padRho S A u c v (a+c+1)=(false::J).length := by
    simp only [padRho,List.length_cons] ; omega
  refine ⟨by simpa [padRho] using hdiv,?_⟩
  unfold pad
  dsimp only
  rw [hJ,hlen]
  change ((false::J) ++ true::_).getD (false::J).length false=true
  simp [List.getD_eq_getElem?_getD]

end ExactPatternStream.CompletenessProof
end

/- Stage.LevelShape -/
section
namespace ExactPatternStream.CompletenessProof
open ExactPatternStream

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
    have hj' : j< q := by simpa [chunks,q] using hj
    have he : (j+1)*g ≤ Z.length := (Nat.mul_le_mul_right g hj').trans (Nat.div_mul_le_self _ _)
    have hg : 0< g := by dsimp [g]; omega
    have hstart : j*g< Z.length := by rw [Nat.add_mul,one_mul] at he; omega
    have hs : (slice Z (j*g) ((j+1)*g)).head?=some Z[j*g] := by
      simp [slice,Nat.add_mul,List.head?_take,List.head?_drop,hg.ne',List.getElem?_eq_getElem hstart]
    have hget : (groupedBits C q g).getD j false=C.getD (j*g) false := by
      simp [groupedBits,List.getD_eq_getElem?_getD,show j< q+1 by omega]
    rw [hget]
    simp only [chunks,List.getElem_map,List.getElem_range,par,parentNode,nodeAnn,hs,Option.map_some,Option.getD_some]
    have hpos : j*g< C.length := by omega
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
    have hmod := Nat.mod_lt Z.length (show 0< g by dsimp [g]; omega)
    have lim := Nat.mul_le_mul_right w hmod
    rw [Nat.succ_mul] at lim
    have ht := h.remainder
    omega

end ExactPatternStream.CompletenessProof
end

/- Stage.RootShape -/
section
namespace ExactPatternStream.CompletenessProof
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
        simp [nodeAnn,List.getD,List.getElem?_eq_getElem,show j< P.length+1 by omega]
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
      simp [nodeAnn,List.getD,show j< T.length+1 by omega]
    · intro i; simp [labels,ParseTree.label,List.map_map,Function.comp_def]
    · intro t ht; obtain ⟨a,_,rfl⟩ := List.mem_map.mp ht; rfl
    · decide

end ExactPatternStream.CompletenessProof
end

/- Stage.ReachableShape -/
section
namespace ExactPatternStream.CompletenessProof
open ExactPatternStream ResidualProof

private theorem lemma92ReachableShape_all_shapes (F : GroupHash) (fuel i w : ℕ) (P T : List ParseTree) (A C : List Bool)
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

theorem reachable_shape (F : GroupHash) (P T : List ℕ) (j : ℕ) (hj : j≤ topIndex (build F P T)) :
    BothShapes (lvl (build F P T) j) := by
  let B:=build F P T
  have hn : B≠[] := by apply buildFrom_ne_nil
  have hj' : j< B.length := by change j≤ B.length-1 at hj; have := List.length_pos_iff.mpr hn; omega
  have hmem : lvl B j ∈ B := by simpa [lvl,List.getD_eq_getElem?_getD,List.getElem?_eq_getElem hj'] using List.getElem_mem hj'
  obtain ⟨hp,ht⟩ := root_shapes P T
  exact lemma92ReachableShape_all_shapes F _ _ _ _ _ _ _ _ _ _ _ hp ht _ hmem

end ExactPatternStream.CompletenessProof
end

/- Stage.GridOrigin -/
section
namespace ExactPatternStream.SoundProof
open ExactPatternStream CompletenessProof

private theorem lemma92GridOrigin_count_lt (c d : ℕ) : padCount c d < c+2 := by
  have h:=Int.emod_lt_of_pos (1-(d:ℤ)) (show (0:ℤ)< c+2 by omega)
  unfold padCount; omega

private theorem lemma92GridOrigin_increment (c j p : ℕ) (xs : List ℕ) (hs : xs.Pairwise (·<·)) :
    let s:=padShift c j p xs
    let t:=padShift c (j+1) p xs
    t ≤ s+(c+1) ∧ (s< t → ∃ a∈xs, a+c+1=j+1) := by
  dsimp only
  induction xs generalizing p with
  | nil => simp [padShift]
  | cons x xs ih =>
    obtain ⟨hf,ho⟩:=List.pairwise_cons.mp hs
    by_cases h : x+c+1≤ j
    · simp only [padShift,if_pos h,if_pos (show x+c+1≤ j+1 by omega)]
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
        exact ⟨by have := lemma92GridOrigin_count_lt c (x-p); omega, fun _ => ⟨x,by simp,e⟩⟩
      · simp only [padShift,if_neg h,if_neg (show ¬x+c+1≤ j+1 by omega)]; simp

theorem rho_gap {A : Type*} [DecidableEq A] (S : List A) (C : List Bool) (u v z : A)
    (c k : ℕ) (hne : u≠v) :
    let r:=padRho S C u c v
    r (k+1)≤ r k+(c+2) ∧ (r k+1< r (k+1) → c+2∣r (k+1)) := by
  let U:=trigOcc S C u c v
  have hs : U.Pairwise (·<·) := List.pairwise_lt_range.filter _
  obtain ⟨hb,he⟩:=lemma92GridOrigin_increment c k 0 U hs
  constructor
  · change k+1+padShift c (k+1) 0 U≤(k+padShift c k 0 U)+(c+2)
    omega
  · intro hg
    change k+padShift c k 0 U+1< k+1+padShift c (k+1) 0 U at hg
    obtain ⟨a,ha,he'⟩:=he (by omega)
    have hdiv := (trigger_boundary S C u v z c a hne ha).1
    rwa [he'] at hdiv

theorem grid_origin (r : ℕ→ℕ) (g n b : ℕ) (hr : StrictMono r) (hz : r 0=0) (hg : 0< g)
    (hgap : ∀ k, r (k+1)≤ r k+g ∧ (r k+1< r (k+1) → g∣r (k+1)))
    (hd : g∣b) (hb : b< r n) : ∃ k< n, r k=b := by
  have hex : ∃ j, b< r j := ⟨n,hb⟩
  let j:=Nat.find hex
  have hj : b< r j := Nat.find_spec hex
  have hjn : j≤ n := Nat.find_min' hex hb
  have hjp : j≠0 := by rintro he; rw [he,hz] at hj; omega
  obtain ⟨k,hk⟩ := Nat.exists_eq_succ_of_ne_zero hjp
  have hlo : r k≤ b := le_of_not_gt (Nat.find_min hex (show k< j by omega))
  refine ⟨k,by omega,?_⟩
  by_contra! hne
  have hlt : r k< b := by omega
  rw [hk] at hj
  change b< r (k+1) at hj
  obtain ⟨hwidth,hdiv⟩:=hgap k
  obtain ⟨v,hv⟩:=hdiv (by omega)
  obtain ⟨q,hq⟩:=hd
  have hprod : g*q< g*v := by omega
  have hqv : q< v := Nat.lt_of_mul_lt_mul_left hprod
  have hh:=Nat.mul_le_mul_left g (show q+1≤ v by omega)
  rw [Nat.mul_succ] at hh
  omega

theorem tree_at_boundary (S : List ParseTree) (C : List Bool) (u v : Label) (c i w b : ℕ)
    (hne : u≠v) (hd : c+2∣b) (hb : b<(paddedNodes S C i w u c v).length) :
    ∃ k< S.length, padRho (labels S) C u c v k=b ∧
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

end ExactPatternStream.SoundProof
end

/- Stage.ActiveTrigger -/
section
namespace ExactPatternStream.CompletenessProof
open ExactPatternStream

private theorem lemma92ActiveTrigger_run_prefix (s : List Label) (u : Label) :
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
  have hp := lemma92ActiveTrigger_run_prefix X u
  have hx : (X.takeWhile (·=u)).length=c := hc
  rw [hx] at hp
  have h : c< X.length := by simp [X]; omega
  change X.take (c+2-1)=_
  rw [show c+2-1=c+1 by omega,List.take_succ_eq_append_getElem h,hp]
  simp [X,List.getD_eq_getElem?_getD,List.getElem?_eq_getElem (show c+1< s.length by omega),Nat.add_comm]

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
    have hb : ∀ z∈xs, 1< z := (List.pairwise_cons.mp hsort).1
    have hz : padShift c (c+2) (1+c+1) xs=0 := by
      cases xs with
      | nil => rfl
      | cons y ys =>
        have hy := hb y (.head _)
        simp [padShift,show ¬y+c+1 ≤ c+2 by omega]
    simp [padShift,show 1+c+1 ≤ c+2 by omega,hz,padCount]

end ExactPatternStream.CompletenessProof
end

/- Stage.PatternBoundary -/
section
namespace ExactPatternStream.SoundProof
open ExactPatternStream CompletenessProof ResidualProof

theorem pattern_boundary (F : GroupHash) (i w : ℕ) (P : List ParseTree) (A : List Bool)
    (h0 : A.getD 0 false=false) (h1 : A.getD 1 false=true)
    (hl : (labels P).length ≠ 1)
    (hs : runLength (labels P) ((labels P).getD 1 default) ≠ (labels P).length-1) :
    let u:=(labels P).getD 1 default
    let c:=runLength (labels P) u
    let v:=(labels P).getD (c+1) default
    let G:=padGroup F i w u c v P A
    u≠v ∧ c+2≤ P.length ∧ padRho (labels P) A u c v (c+2)=c+2 ∧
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
  have hQ : 1 ≤ Z.length/g := (Nat.le_div_iff_mul_le (show 0< g by dsimp [g]; omega)).mpr (by simpa using hz)
  have hzero : p.2.2.2.2.2.1.getD 0 false=false := by
    change (groupedBits D (Z.length/g) g).getD 0 false=false
    simp [groupedBits,D,paddedBits,pad,List.getD]
  have hone : p.2.2.2.2.2.1.getD 1 false=true := by
    change (groupedBits D (Z.length/g) g).getD 1 false=true
    simpa [groupedBits,List.getD_eq_getElem?_getD,show 1< Z.length/g+1 by omega] using bits
  exact ⟨huv,hgs,hstart,hzero,hone⟩

end ExactPatternStream.SoundProof
end

/- Stage.RawHeads -/
section
namespace ExactPatternStream.SoundProof
open ExactPatternStream CompletenessProof

private theorem lemma92RawHeads_head_forest {S : List ParseTree} {h : 0< S.length} (hh : RawHead S[0].leaves) :
    RawHead (leavesOf S) := by
  cases S with
  | nil => simp at h
  | cons t ts =>
    obtain ⟨a,ha⟩:=hh
    refine ⟨a,?_⟩
    change (t.leaves++leavesOf ts).head?=_
    simp [List.head?_append,show t.leaves.head?=some (.sym a) from ha]

private theorem lemma92RawHeads_head_slice (S : List ParseTree) {b e : ℕ} (hb : b< S.length) (he : b< e)
    (h : RawHead S[b].leaves) : RawHead (leavesOf (slice S b e)) := by
  have hpos : 0<(slice S b e).length := by simp [slice]; omega
  apply lemma92RawHeads_head_forest (h:=hpos)
  simpa only [slice,List.getElem_take,List.getElem_drop,Nat.add_zero] using h

private theorem lemma92RawHeads_good_grid (S : List ParseTree) (C : List Bool) (u v : Label) (c i w skip j : ℕ)
    (hne : u≠v) (hs : RawNodes skip S) (hskip : skip≤1) (hb : skip≤ j)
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
  have hjp : 0< j := by omega
  have hz:=Nat.mul_pos hjp (show 0< c+2 by omega)
  omega

theorem raw_group (F : GroupHash) (S : List ParseTree) (C : List Bool) (u v : Label)
    (c i w skip : ℕ) (hne : u≠v) (hs : RawNodes skip S) (hskip : skip≤1) :
    let G:=padGroup F i w u c v S C
    RawNodes skip G.2.2.2.2.1 ∧
      (skip≤ G.2.2.2.2.1.length → G.2.2.2.2.2.2≠[] → RawHead (leavesOf G.2.2.2.2.2.2)) := by
  let g:=c+2
  let H:=paddedNodes S C i w u c v
  let Z:=payload S C i w u c v
  let f:=parentNode F i u v c
  let q:=Z.length/g
  have hg : 0< g := by dsimp [g]; omega
  have hz : Z.map Prod.snd=H := (payload_spec S C i w u c v hne).2.2
  have hlen : Z.length=H.length := (payload_spec S C i w u c v hne).2.1
  have maps (a b : ℕ) : (slice Z a b).map Prod.snd=slice H a b := by simp [←hz,slice]
  constructor
  · intro j hj hsj
    change j<(chunks f Z g).length at hj
    have hjq : j< q := by simpa [chunks,q] using hj
    have hbound := (Nat.mul_le_mul_right g (show j+1≤ q by omega)).trans (Nat.div_mul_le_self Z.length g)
    have hjh : j*g< H.length := by rw [Nat.add_mul,one_mul] at hbound; omega
    have hhead:=lemma92RawHeads_good_grid S C u v c i w skip j hne hs hskip hsj hjh
    have hcur:=lemma92RawHeads_head_slice H hjh (show j*g<(j+1)*g by rw [Nat.add_mul,one_mul]; omega) hhead
    change RawHead ((chunks f Z g)[j]).leaves
    simpa [chunks,f,parent_leaves,maps] using hcur
  · intro hsq hR
    change skip≤(chunks f Z g).length at hsq
    have hskipq : skip≤ q := by simpa [chunks,q] using hsq
    change (slice Z (q*g) Z.length).map Prod.snd≠[] at hR
    have hbound : q*g< Z.length := by
      by_contra! bad
      simp [slice,List.drop_eq_nil_of_le bad] at hR
    have hjh : q*g< H.length := hbound.trans_eq hlen
    have hhead := lemma92RawHeads_good_grid S C u v c i w skip q hne hs hskip hskipq hjh
    change RawHead (leavesOf ((slice Z (q*g) Z.length).map Prod.snd))
    rw [maps]
    exact lemma92RawHeads_head_slice H hjh hbound hhead

end ExactPatternStream.SoundProof
end

/- Stage.ReachableHeads -/
section
namespace ExactPatternStream.SoundProof
open ExactPatternStream CompletenessProof ResidualProof

private theorem lemma92ReachableHeads_all_heads (F : GroupHash) (fuel i w : ℕ) (P T : List ParseTree) (A C : List Bool)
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
        have hq : 1≤ G.2.2.2.2.1.length := by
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

theorem reachable_heads (F : GroupHash) (P T : List ℕ) (j : ℕ) (hj : j≤ topIndex (build F P T)) :
    HeadInvariant (lvl (build F P T) j) := by
  let B:=build F P T
  have hn : B≠[] := by apply buildFrom_ne_nil
  have hj' : j< B.length := by change j≤ B.length-1 at hj; have := List.length_pos_iff.mpr hn; omega
  have hmem : lvl B j∈B := by simpa [lvl,List.getD_eq_getElem?_getD,List.getElem?_eq_getElem hj'] using List.getElem_mem hj'
  apply lemma92ReachableHeads_all_heads F _ _ _ _ _ _ _ _ _ _ _ rfl (by simp [List.getD]) _ _ _ _ hmem
  · intro z hz hpos
    cases z with
    | zero => omega
    | succ z => exact ⟨P[z]'(by simpa using hz), by simp [ParseTree.leaves]⟩
  · intro z hz _; exact ⟨T[z]'(by simpa using hz),by simp [ParseTree.leaves]⟩
  · simp [leavesOf]

end ExactPatternStream.SoundProof
end

/- Stage.Adjacent -/
section
namespace ExactPatternStream.SoundProof
open ExactPatternStream CompletenessProof ResidualProof

private theorem lemma92Adjacent_core_first (F : GroupHash) (fuel i w : ℕ) (P T : List ParseTree) (A C : List Bool)
    (RP RT sP sT : List ParseTree) : Core (lvl (buildFrom F fuel i w P A T C RP RT sP sT) 0) w P T A C sP sT := by
  cases fuel with
  | zero => constructor <;> rfl
  | succ f => rw [buildFrom]; dsimp only; split_ifs <;> constructor <;> rfl

private theorem lemma92Adjacent_tail_index {L : Level} {B : List Level} {j : ℕ} (hj : j+1< topIndex (L::B)) : j< topIndex B := by
  simp [topIndex] at *; omega

private theorem lemma92Adjacent_all_pairs (F : GroupHash) (fuel i w : ℕ) (P T : List ParseTree) (A C : List Bool)
    (RP RT sP sT : List ParseTree) (h0 : A.getD 0 false=false) (h1 : A.getD 1 false=true) :
    let B:=buildFrom F fuel i w P A T C RP RT sP sT
    ∀ j< topIndex B, Adjacent F (lvl B j) (lvl B (j+1)) := by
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
        · apply lemma92Adjacent_core_first
      | succ j => exact ih _ _ _ _ _ _ _ _ _ _ hz ho j (lemma92Adjacent_tail_index hj)

theorem adjacent (F : GroupHash) (P T : List ℕ) (j : ℕ) (hj : j< topIndex (build F P T)) :
    Adjacent F (lvl (build F P T) j) (lvl (build F P T) (j+1)) :=
  lemma92Adjacent_all_pairs F (P.length+2) 0 1 _ _ _ _ [] [] [] [] rfl (by simp [List.getD]) j hj

end ExactPatternStream.SoundProof
end

/- Stage.ReportCompletionRAM -/
section
namespace ExactPatternStream.MachineProof
open DynBrooks ImplementationProof OnlineReport

theorem regEval_preserves {w : ℕ} (ops : List Assignment) (mem : ℕ → BitVec w)
    (i : ℕ) (outside : i ∉ regCells ops) : regEval ops mem i = mem i := by
  induction ops generalizing mem with
  | nil => rfl
  | cons a ops ih =>
    simp only [regCells,List.map_cons,List.toFinset_cons,Finset.mem_insert,not_or] at outside
    rw [show regEval (a::ops) mem = regEval ops (a.apply mem) from rfl,
      ih _ outside.2]
    exact Function.update_of_ne outside.1 _ _

end ExactPatternStream.MachineProof
end

/- Stage.PackedFieldReadFrame -/
section
namespace ExactPatternStream.HashProof
open DynBrooks PackedRAM MachineProof

private theorem lemma92PackedFieldReadFrame_get_field_straight (I : Instr) (h : I∈getFieldCode) :
    FallThrough I := by
  simp only [getFieldCode,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> trivial

private theorem lemma92PackedFieldReadFrame_get_field_local_frame {w : ℕ} (ω : ℕ→BitVec w) (c : Config w) (t : ℕ) :
    let d := run getFieldCode ω c t
    d.input=c.input ∧ d.output=c.output ∧ d.coinPos=c.coinPos ∧
    (∀ a∉getFieldCells,d.mem a=c.mem a) ∧ d.written⊆c.written∪getFieldCells := by
  have once (z : Config w) :
      let d := step getFieldCode ω z
      d.input=z.input ∧ d.output=z.output ∧ d.coinPos=z.coinPos ∧
      (∀ a∉getFieldCells,d.mem a=z.mem a) ∧ d.written⊆z.written∪getFieldCells := by
    cases f : getFieldCode[z.pc]? with
    | none => simp [step,f,Finset.subset_union_left]
    | some I =>
      have found := List.mem_of_getElem? f
      simp only [getFieldCode,List.mem_cons,List.not_mem_nil,or_false] at found
      have changeReg (r : ℕ) (v : BitVec w) (dst : r∈getFieldCells) :
          let d := z.assign r v
          d.input=z.input ∧ d.output=z.output ∧ d.coinPos=z.coinPos ∧
          (∀ a∉getFieldCells,d.mem a=z.mem a) ∧ d.written⊆z.written∪getFieldCells := by
        refine ⟨rfl,rfl,rfl,?_,?_⟩
        · intro a away
          have ne : a≠r := fun h=> away (h.symm ▸ dst)
          exact Function.update_of_ne ne _ _
        · change insert r z.written⊆z.written∪getFieldCells
          exact Finset.insert_subset_iff.mpr
            ⟨Finset.mem_union_right _ dst,Finset.subset_union_left⟩
      rcases found with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
      · rw [step, f]; exact changeReg 5 _ (by decide)
      · rw [step, f]; exact changeReg 5 _ (by decide)
      · rw [step, f]; exact changeReg 6 _ (by decide)
      · rw [step, f]; exact changeReg 7 _ (by decide)
      · rw [step, f]; exact changeReg 8 _ (by decide)
      · rw [step, f]; exact changeReg 9 _ (by decide)
      · rw [step, f]; exact changeReg 9 _ (by decide)
      · rw [step, f]; exact changeReg 7 _ (by decide)
      · rw [step, f]; exact changeReg 10 _ (by decide)
      · rw [step, f]; exact changeReg 9 _ (by decide)
      · rw [step, f]; exact changeReg 7 _ (by decide)
      · rw [step, f]; exact changeReg 9 _ (by decide)
      · rw [step, f]; exact changeReg 9 _ (by decide)
      · rw [step, f]; exact changeReg 10 _ (by decide)
      · rw [step, f]; exact changeReg 9 _ (by decide)
      · rw [step, f]; exact changeReg 7 _ (by decide)
  induction t with
  | zero => exact ⟨rfl,rfl,rfl,fun _ _=> rfl,Finset.subset_union_left⟩
  | succ t ih =>
    rw [run_succ]
    obtain ⟨inp,out,coin,keep,writes⟩ := once (run getFieldCode ω c t)
    refine ⟨inp.trans ih.1,out.trans ih.2.1,coin.trans ih.2.2.1,
      fun a ha=>(keep a ha).trans (ih.2.2.2.1 a ha),?_⟩
    exact writes.trans (Finset.union_subset ih.2.2.2.2 Finset.subset_union_right)

theorem inline_packed_field_read {Q : Program} {w entry base i q : ℕ}
    (code : ∀ j < 16,Q[entry+j]?=getFieldCode[j]?)
    (ω : ℕ→BitVec w) (c : Config w) (pc : c.pc=entry)
    (hw : 0 < w) (hq : q ≤ w) (index : (c.mem 1).toNat=i) (width : (c.mem 2).toNat=w)
    (area : (c.mem 3).toNat=base) (field : (c.mem 4).toNat=q)
    (safe : 11 ≤ base) (cap : base+i/w+1 < 2^w) :
    let d := run Q ω c 16
    d.pc=entry+16 ∧ d.input=c.input ∧ d.output=c.output ∧ d.coinPos=c.coinPos ∧
    (∀ j,(d.mem 7).getLsbD j = if j < q then readBit c.mem base (i+j) else false) ∧
    (∀ a∉getFieldCells,d.mem a=c.mem a) ∧
    ∀ t ≤ 16,(run Q ω c t).written⊆c.written∪getFieldCells := by
  let z : Config w := {c with pc:=0}
  have start : atBase entry z=c := by cases c; simp_all [z,atBase]
  obtain ⟨loc,halt⟩ := inline_block ω (base:=entry) (Q:=getFieldCode)
    code lemma92PackedFieldReadFrame_get_field_straight z rfl 16 (by decide)
  rw [start] at loc
  obtain ⟨input,output,coin,keeps,writes⟩ := lemma92PackedFieldReadFrame_get_field_local_frame ω z 16
  have bits (j : ℕ) := packed_field_read hw hq ω z rfl index width area field safe cap j
  generalize state : run getFieldCode ω z 16 = d at loc halt input output coin keeps writes bits
  dsimp only
  rw [loc]
  refine ⟨congrArg (entry+·) halt,input,output,coin,bits,keeps,?_⟩
  intro t ht
  apply (run_written_mono Q ω c ht).trans
  rw [loc]
  exact writes

end ExactPatternStream.HashProof
end

/- Stage.CounterSlotDispatchRAM -/
section
namespace ExactPatternStream.CounterProof
open DynBrooks MachineProof PackedRAM

theorem inline_slot_dispatch {Q : Program} {entry vacant w : ℕ}
    (code : ∀ j < 5,Q[entry+j]?=(slotDispatchCode vacant)[j]?)
    (ω : ℕ→BitVec w) (c : Config w) (loc : c.pc=entry) (hw : 0 < w)
    (bound : 2*(c.mem 7).toNat < 2^w) :
    let d := run Q ω c 5
    d.pc=(if c.mem 7=0 then vacant else entry+5) ∧
    d.input=c.input ∧ d.output=c.output ∧ d.coinPos=c.coinPos ∧
    d.mem 20=c.mem 7 ∧ d.mem 5=c.mem 28 ∧ d.mem 8=1 ∧
    (∀ i∉regCells slotDispatchOps,d.mem i=c.mem i) ∧
    ∀ s ≤ 5,(run Q ω c s).written⊆c.written∪regCells slotDispatchOps := by
  let a := run Q ω c 4
  have setup : ∀ j < slotDispatchOps.length,Q[c.pc+j]? = slotDispatchOps[j]?.map Assignment.instr := by
    intro j hj
    rw [loc,code j (by change j < 4 at hj; omega),slotDispatchCode,
      List.getElem?_append_left (by simpa using hj),List.getElem?_map]
  obtain ⟨aLoc,aMem,inp,out,cur,writes⟩ := reg_circuit Q ω slotDispatchOps c setup
  have address : a.pc=entry+4 := aLoc.trans (congrArg (·+4) loc)
  change a.mem=regEval slotDispatchOps c.mem at aMem
  have branch : Q[a.pc]?=some (.bltz 14 vacant) := by
    rw [address,code 4 (by decide)]
    rfl
  have test : (a.mem 14).msb=decide (c.mem 7=0) := by
    rw [aMem]
    have h := header_zero_test hw (c.mem 7) bound
    have zero : (c.mem 7).toNat=0 ↔ c.mem 7=(0 : BitVec w) := by
      exact (BitVec.toNat_eq (x:=c.mem 7) (y:=0)).symm
    simp only [zero] at h
    simpa [slotDispatchOps,regEval,Assignment.apply,RegOp.eval] using h
  let d : Config w := {a with pc:=if c.mem 7=0 then vacant else entry+5}
  have final : step Q ω a=d := by
    rw [step,branch]
    change (if (a.mem 14).msb then {a with pc:=vacant} else {a with pc:=a.pc+1})=d
    rw [test,address]
    by_cases hz : c.mem 7=(0 : BitVec w)
    · rw [decide_eq_true hz]; simp only [d,if_pos hz]; rfl
    · rw [decide_eq_false hz]; simp only [d,if_neg hz]; rfl
  have runEq : run Q ω c 5=d := by
    change run Q ω c (4+1)=d
    rw [run_succ]
    exact final
  have keep (i : ℕ) (outside : i∉regCells slotDispatchOps) : a.mem i=c.mem i := by
    have apart : i≠8 ∧ i≠20 ∧ i≠5 ∧ i≠14 := by
      simpa [regCells,slotDispatchOps,and_assoc] using outside
    obtain ⟨h8,h20,h5,h14⟩ := apart
    rw [aMem]
    simp [slotDispatchOps,regEval,Assignment.apply,Function.update_of_ne,h8,h20,h5,h14]
  dsimp only
  rw [runEq]
  refine ⟨rfl,inp,out,cur,?_,?_,?_,keep,?_⟩
  · change a.mem 20=c.mem 7
    rw [aMem]
    simp [slotDispatchOps,regEval,Assignment.apply,RegOp.eval]
  · change a.mem 5=c.mem 28
    rw [aMem]
    simp [slotDispatchOps,regEval,Assignment.apply,RegOp.eval]
  · change a.mem 8=1
    rw [aMem]
    rfl
  · intro s hs
    apply (run_written_mono Q ω c hs).trans
    rw [runEq]
    exact writes.le

end ExactPatternStream.CounterProof
end

/- Stage.CounterSlotRootRAM -/
section
namespace ExactPatternStream.CounterProof
open DynBrooks MachineProof PackedRAM

theorem inline_slot_root {Q : Program} {w entry root remain : ℕ}
    (code : ∀ j < 3,Q[entry+j]?=(rootSlotCode root)[j]?)
    (ω : ℕ→BitVec w) (c : Config w) (loc : c.pc=entry) (hw : 0 < w)
    (left : (c.mem 29).toNat=remain) (bound : 2*remain < 2^w) :
    let d := run Q ω c 3
    d.pc=(if remain=0 then root else entry+3) ∧
    d.input=c.input ∧ d.output=c.output ∧ d.coinPos=c.coinPos ∧
    (∀ i ∉ ({8,14} : Finset ℕ),d.mem i=c.mem i) ∧
    ∀ s ≤ 3,(run Q ω c s).written⊆c.written∪{8,14} := by
  let a := c.assign 8 1
  let b := a.assign 14 (c.mem 29-1)
  have aLoc : a.pc=entry+1 := by simp [a,Config.assign,loc]
  have bLoc : b.pc=entry+2 := by simp [b,Config.assign,aLoc]
  have first : step Q ω c=a := by
    have i0 : Q[entry]?=some (.one 8) := code 0 (by decide)
    rw [step,loc,i0]
  have second : step Q ω a=b := by
    have i1 : Q[entry+1]?=some (.sub 14 29 8) := code 1 (by decide)
    rw [step,aLoc,i1]
    rfl
  have test : (b.mem 14).msb=decide (remain=0) := by
    have h := header_zero_test hw (c.mem 29) (by rwa [left])
    simpa only [b,Config.assign,Function.update_self,left] using h
  let d : Config w := {b with pc:=if remain=0 then root else entry+3}
  have final : step Q ω b=d := by
    have i2 : Q[entry+2]?=some (.bltz 14 root) := code 2 (by decide)
    rw [step,bLoc,i2]
    change (if (b.mem 14).msb then {b with pc:=root} else {b with pc:=entry+2+1})=d
    rw [test]
    by_cases h : remain=0
    · rw [decide_eq_true h]; simp only [d,if_pos h]; rfl
    · rw [decide_eq_false h]; simp only [d,if_neg h]; rfl
  have full : run Q ω c 3=d := by
    change run Q ω c (0+1+1+1)=d
    rw [run_succ,run_succ,run_succ,run_zero,first,second,final]
  dsimp only
  rw [full]
  refine ⟨rfl,rfl,rfl,rfl,?_,?_⟩
  · intro i outside
    have apart : i≠8 ∧ i≠14 := by simpa using outside
    simp [d,b,a,Config.assign,Function.update_of_ne,apart.1,apart.2]
  · intro s hs
    apply (run_written_mono Q ω c hs).trans
    rw [full]
    change insert 14 (insert 8 c.written)⊆c.written∪{8,14}
    apply Finset.insert_subset_iff.mpr
    refine ⟨Finset.mem_union_right _ (by decide),Finset.insert_subset_iff.mpr ?_⟩
    exact ⟨Finset.mem_union_right _ (by decide),Finset.subset_union_left⟩

end ExactPatternStream.CounterProof
end

/- Stage.CounterSlotAdvanceRAM -/
section
namespace ExactPatternStream.CounterProof
open DynBrooks MachineProof PackedRAM

theorem inline_slot_advance {Q : Program} {w entry next off width remain : ℕ}
    (code : ∀ j < 8,Q[entry+j]?=(slotAdvanceCode next)[j]?)
    (ω : ℕ→BitVec w) (c : Config w) (loc : c.pc=entry)
    (hw : 0 < w) (cursor : (c.mem 24).toNat=off) (stepSize : (c.mem 27).toNat=width)
    (counter : (c.mem 29).toNat=remain+1) (fit : off+width < 2^w) :
    let d := run Q ω c 8
    d.pc=next ∧ d.input=c.input ∧ d.output=c.output ∧ d.coinPos=c.coinPos ∧
    (d.mem 24).toNat=off+width ∧ (d.mem 29).toNat=remain ∧
    d.mem 1=d.mem 24 ∧ d.mem 2=c.mem 25 ∧ d.mem 3=c.mem 26 ∧ d.mem 4=c.mem 27 ∧
    (∀ i∉regCells slotAdvanceOps,d.mem i=c.mem i) ∧
    ∀ s ≤ 8,(run Q ω c s).written⊆c.written∪regCells slotAdvanceOps := by
  let a := run Q ω c 7
  have setup : ∀ j < slotAdvanceOps.length,Q[c.pc+j]?=slotAdvanceOps[j]?.map Assignment.instr := by
    intro j hj
    rw [loc,code j (by change j < 7 at hj; omega),slotAdvanceCode,
      List.getElem?_append_left (by simpa using hj),List.getElem?_map]
  obtain ⟨aLoc,aMem,inp,out,cur,writes⟩:=reg_circuit Q ω slotAdvanceOps c setup
  have address : a.pc=entry+7 := aLoc.trans (congrArg (·+7) loc)
  change a.mem=regEval slotAdvanceOps c.mem at aMem
  have jump : Q[a.pc]?=some (.jmp next) := by rw [address,code 7 (by decide)]; rfl
  have final : run Q ω c 8={a with pc:=next} := by
    change run Q ω c (7+1)=_
    rw [run_succ,step,jump]
  have advance : (c.mem 24+c.mem 27).toNat=off+width := by
    rw [BitVec.toNat_add,cursor,stepSize,Nat.mod_eq_of_lt fit]
  have one : (1 : BitVec w).toNat=1 := BitVec.toNat_one hw
  have sub : (c.mem 29-1).toNat=remain := by
    have h : (1:BitVec w) ≤ c.mem 29 := by
      rw [BitVec.le_def,one,counter]
      omega
    rw [BitVec.toNat_sub_of_le h,counter,one,Nat.add_sub_cancel]
  have keep (i : ℕ) (outside : i∉regCells slotAdvanceOps) : a.mem i=c.mem i := by
    obtain ⟨h24,h8,h29,h1,h2,h3,h4⟩ :
        i≠24 ∧ i≠8 ∧ i≠29 ∧ i≠1 ∧ i≠2 ∧ i≠3 ∧ i≠4 := by
      simpa [regCells,slotAdvanceOps,and_assoc] using outside
    rw [aMem]
    simp [slotAdvanceOps,regEval,Assignment.apply,Function.update_of_ne,h24,h8,h29,h1,h2,h3,h4]
  dsimp only
  rw [final]
  refine ⟨rfl,inp,out,cur,?_,?_,?_,?_,?_,?_,keep,?_⟩
  · change (a.mem 24).toNat=off+width
    rw [aMem]; exact advance
  · change (a.mem 29).toNat=remain
    rw [aMem]; exact sub
  · change a.mem 1=a.mem 24
    rw [aMem]; simp [slotAdvanceOps,regEval,Assignment.apply,RegOp.eval]
  · change a.mem 2=c.mem 25
    rw [aMem]; simp [slotAdvanceOps,regEval,Assignment.apply,RegOp.eval]
  · change a.mem 3=c.mem 26
    rw [aMem]; simp [slotAdvanceOps,regEval,Assignment.apply,RegOp.eval]
  · change a.mem 4=c.mem 27
    rw [aMem]; simp [slotAdvanceOps,regEval,Assignment.apply,RegOp.eval]
  · intro s hs
    apply (run_written_mono Q ω c hs).trans
    rw [final]
    exact writes.le

end ExactPatternStream.CounterProof
end

/- Stage.CounterSlots -/
section
namespace ExactPatternStream.CounterProof

theorem decode_cell {k N : ℕ} (x : Cell k N) : decodeDigit k (cellDigit x)=unpack x := by
  obtain ⟨m,e⟩:=x
  simp [cellDigit,decodeDigit,unpack,Nat.add_mul_div_left,Nat.mod_eq_of_lt m.isLt,
    Nat.div_eq_of_lt m.isLt]

theorem digit_bounded {k N : ℕ} (x : Cell k N) : cellDigit x<2^slotBits k N := by
  let b:=2^(k+1)
  let h:=Nat.clog 2 (Nat.log 2 N+1)
  have cap : Nat.log 2 N+1≤2^h := Nat.le_pow_clog (by decide) _
  have e : x.2.val+1≤2^h := (Nat.succ_le_of_lt x.2.isLt).trans cap
  have m : x.1.val< b := x.1.isLt
  have large:=Nat.mul_le_mul_left b e
  rw [Nat.mul_succ] at large
  have factor : 2^slotBits k N=2*(b*2^h) := by
    change 2^(k+2+h)=_; rw [pow_add,pow_succ]; dsimp [b]; ring
  rw [factor]; change 1+(x.1.val+b*x.2.val)< _
  have : 0< b*2^h := by dsimp [b]; positivity
  omega

theorem slots_init {k N : ℕ} (d : Cell k N) (t : ℕ) :
    slotsOf t (pipeInit d t)=(List.replicate t 0,cellDigit d) := by
  induction t <;> simp_all [slotsOf,pipeInit,List.replicate_succ]

theorem slots_output {k N : ℕ} (t : ℕ) (s : Pipe (Cell k N) t) :
    (slotsOf t s).2=cellDigit (pipeOut t s) := by
  induction t with
  | zero => rfl
  | succ t ih => exact ih s.2

theorem push_slots_correct {k N : ℕ} (t : ℕ) (s : Pipe (Cell k N) t) (x : Cell k N) :
    pushSlots k N (slotsOf t s).1 (slotsOf t s).2 (cellDigit x)=
      slotsOf t (pipeStep (cellMerge k N) t s x) := by
  induction t generalizing x with
  | zero => rfl
  | succ t ih =>
    obtain ⟨new,q⟩:=s
    cases new with
    | none => rfl
    | some y =>
      have pos : cellDigit y≠0 := by simp [cellDigit]
      have merge : mergeDigit k N (cellDigit y) (cellDigit x)=cellDigit (cellMerge k N y x) := by
        simp [mergeDigit,decode_cell,cellMerge]
      simp [slotsOf,pushSlots,pos,pipeStep,merge,ih]

theorem slots_fold (k N t : ℕ) (xs : List (ℕ×ℕ)) (s : Pipe (Cell k N) t) :
    xs.foldl (slotsRead k N) (slotsOf t s)=
      slotsOf t ((xs.map (pack k N)).foldl (pipeStep (cellMerge k N) t) s) := by
  induction xs generalizing s with
  | nil => rfl
  | cons z zs ih => simp [slotsRead,push_slots_correct,ih]

theorem slots_sumK (k N : ℕ) (xs : List (ℕ×ℕ))
    (valid : ∀ z∈xs,IsCounter k z) (cap : (xs.map val).sum≤ N) :
    let t:=Nat.clog 2 xs.length
    let padded:=xs++List.replicate (2^t-xs.length) (0,0)
    let q:=padded.foldl (slotsRead k N) (List.replicate t 0,cellDigit (pack k N (0,0)))
    decodeDigit k q.2=sumK k xs := by
  let t:=Nat.clog 2 xs.length
  let padded:=xs++List.replicate (2^t-xs.length) (0,0)
  have len : padded.length=2^t := by
    have h:=Nat.le_pow_clog (by decide : 1<2) xs.length
    simp [padded,t]; omega
  have good : ∀ z∈padded,IsCounter k z := by
    intro z hz
    rcases List.mem_append.mp hz with yes|zero
    · exact valid z yes
    · have eqn:=(List.mem_replicate.mp zero).2; subst z; simp [IsCounter]
  have total : (padded.map val).sum≤ N := by simpa [padded,val] using cap
  dsimp only
  change decodeDigit k (padded.foldl (slotsRead k N) (List.replicate t 0,cellDigit (pack k N (0,0)))).2=_
  rw [←slots_init,slots_fold,slots_output,decode_cell,pipeline_reads k N t padded len good total]
  rfl

end ExactPatternStream.CounterProof
end

/- Stage.PackedCounterCodec -/
section
namespace ExactPatternStream.CounterProof
open DynBrooks MachineProof

theorem inline_decode_counter_pair {w : ℕ} (Q : Program) (ω : ℕ→BitVec w) (c : Config w)
    (code : ∀ j< decodeCounterPairOps.length,Q[c.pc+j]?=decodeCounterPairOps[j]?.map Assignment.instr)
    (k left right : ℕ) (hl : 0< left) (hr : 0< right)
    (a : (c.mem 20).toNat=left) (b : (c.mem 21).toNat=right)
    (radix : (c.mem 23).toNat=2^(k+1)) (unit : (c.mem 8).toNat=1) :
    let d := run Q ω c decodeCounterPairOps.length
    d.pc=c.pc+6 ∧ d.input=c.input ∧ d.output=c.output ∧ d.coinPos=c.coinPos ∧
    ((d.mem 1).toNat,(d.mem 2).toNat)=decodeDigit k left ∧
    ((d.mem 3).toNat,(d.mem 4).toNat)=decodeDigit k right ∧
    d.mem 5=c.mem 5 ∧ d.mem 23=c.mem 23 ∧ d.written=c.written∪regCells decodeCounterPairOps := by
  obtain ⟨pc,mem,input,output,coin,charged⟩ := reg_circuit Q ω decodeCounterPairOps c code
  have x : (c.mem 20-c.mem 8).toNat=left-1 := by
    rw [BitVec.toNat_sub_of_le (by rw [BitVec.le_def,unit,a]; omega),a,unit]
  have y : (c.mem 21-c.mem 8).toNat=right-1 := by
    rw [BitVec.toNat_sub_of_le (by rw [BitVec.le_def,unit,b]; omega),b,unit]
  refine ⟨pc,input,output,coin,?_,?_,?_,?_,charged⟩ <;>
    rw [mem] <;> simp [decodeCounterPairOps,regEval,Assignment.apply,RegOp.eval,
      decodeDigit,BitVec.toNat_udiv,BitVec.toNat_umod,x,y,radix]

theorem inline_encode_counter_result {w : ℕ} (Q : Program) (ω : ℕ→BitVec w) (c : Config w)
    (code : ∀ j< encodeCounterResultOps.length,Q[c.pc+j]?=encodeCounterResultOps[j]?.map Assignment.instr)
    (k m e : ℕ) (mantissa : (c.mem 8).toNat=m) (exponent : (c.mem 9).toNat=e)
    (radix : (c.mem 23).toNat=2^(k+1)) (unit : (c.mem 6).toNat=1)
    (fit : 1+(m+2^(k+1)*e)<2^w) :
    let d := run Q ω c encodeCounterResultOps.length
    d.pc=c.pc+3 ∧ d.input=c.input ∧ d.output=c.output ∧ d.coinPos=c.coinPos ∧
    (d.mem 15).toNat=1+(m+2^(k+1)*e) ∧ d.written=c.written∪regCells encodeCounterResultOps := by
  obtain ⟨pc,mem,input,output,coin,charged⟩ := reg_circuit Q ω encodeCounterResultOps c code
  have prod : 2^(k+1)*e<2^w := by omega
  have packed : 2^(k+1)*e+m<2^w := by omega
  have sum : 2^(k+1)*e+m+1<2^w := by omega
  have word : (c.mem 23*c.mem 9+c.mem 8+c.mem 6).toNat=1+(m+2^(k+1)*e) := by
    rw [BitVec.toNat_add,BitVec.toNat_add,BitVec.toNat_mul,radix,exponent,mantissa,unit,
      Nat.mod_eq_of_lt prod,Nat.mod_eq_of_lt packed,Nat.mod_eq_of_lt sum]
    omega
  refine ⟨pc,input,output,coin,?_,charged⟩
  rw [mem]
  exact word

end ExactPatternStream.CounterProof
end

/- Stage.CounterMergeRAM -/
section
namespace ExactPatternStream.ImplementationProof
open DynBrooks MachineProof

private theorem lemma92CounterMergeRAM_merge_start {w : ℕ} (ω : ℕ→BitVec w) (c : Config w) (pc : c.pc=0)
    (u v : ℕ×ℕ) (k : ℕ) (h1 : (c.mem 1).toNat=u.1) (h2 : (c.mem 2).toNat=u.2)
    (h3 : (c.mem 3).toNat=v.1) (h4 : (c.mem 4).toNat=v.2) (hk : (c.mem 5).toNat=k)
    (hkcap : k+1<2^w) (hcap : val u + val v<2^w) :
    lemma92CounterMergeRAM_MergeLoop (run mergeCounterCode ω c 6) k (val u+val v) 0 := by
  have one : (1:BitVec w).toNat=1 := Nat.mod_eq_of_lt (show 1<2^w by omega)
  have hu : val u<2^w := by omega
  have hv : val v<2^w := by omega
  have hvalue : ((c.mem 1 <<< (c.mem 2).toNat)+(c.mem 3 <<< (c.mem 4).toNat)).toNat =
      val u+val v := by
    rw [BitVec.toNat_add,BitVec.toNat_shiftLeft,BitVec.toNat_shiftLeft,h1,h2,h3,h4,
      Nat.shiftLeft_eq,Nat.shiftLeft_eq]
    change ((val u % 2^w) + (val v % 2^w)) % 2^w = _
    rw [Nat.mod_eq_of_lt hu,Nat.mod_eq_of_lt hv,Nat.mod_eq_of_lt hcap]
  constructor <;> simp [run,Function.iterate_succ_apply',step,mergeCounterCode,pc,Config.assign,
    Function.update,BitVec.toNat_add,hk,Nat.mod_eq_of_lt hkcap,hvalue]

private theorem lemma92CounterMergeRAM_half_test {w : ℕ} (x : BitVec w) (r : ℕ) (hr : 0< r) (hw : 0< w) :
    ((x >>> r)-1).msb = decide (x.toNat/2^r=0) := by
  let q := x.toNat/2^r
  have hq : q<2^w := (Nat.div_le_self _ _).trans_lt x.isLt
  have eq : x>>> r=BitVec.ofNat w q := by
    apply BitVec.eq_of_toNat_eq
    simp [q,BitVec.toNat_ushiftRight,Nat.shiftRight_eq_div_pow,Nat.mod_eq_of_lt hq]
  rw [eq]
  change _=decide (q=0)
  by_cases hz : q=0
  · simp [hz,BitVec.neg_one_eq_allOnes,BitVec.msb_allOnes hw]
  · rw [decide_eq_false hz]
    have hone : 1<2^w := Nat.one_lt_two_pow_iff.mpr hw.ne'
    change (BitVec.ofNat w q-BitVec.ofNat w 1).msb=false
    rw [BitVec.ofNat_sub_ofNat_of_le q 1 hone (Nat.pos_of_ne_zero hz)]
    apply BitVec.msb_eq_false_iff_two_mul_lt.mpr
    have two : 2≤2^r := by simpa using Nat.pow_le_pow_right (by decide : 1≤2) hr
    have lim : 2*q≤ x.toNat :=
      (Nat.mul_le_mul_right q two).trans (by rw [Nat.mul_comm]; exact Nat.div_mul_le_self _ _)
    rw [BitVec.toNat_ofNat,Nat.mod_eq_of_lt (show q-1<2^w by omega)]
    have := x.isLt; omega

private theorem lemma92CounterMergeRAM_merge_test {w : ℕ} {k x a : ℕ} {c : Config w}
    (s : lemma92CounterMergeRAM_MergeLoop c k x a) (hw : 0< w) :
    ((c.mem 8 >>> (c.mem 7).toNat)-c.mem 6).msb = decide (x/2^(a+(k+1))=0) := by
  rw [s.unit,s.threshold,lemma92CounterMergeRAM_half_test _ _ (by omega) hw,s.mantissa,Nat.div_div_eq_div_mul,← pow_add]

private theorem lemma92CounterMergeRAM_merge_more {w : ℕ} (ω : ℕ→BitVec w) (c : Config w) {k x a : ℕ}
    (h : lemma92CounterMergeRAM_MergeLoop c k x a) (ht : x/2^(a+(k+1))≠0) (hi : a+1<2^w) :
    lemma92CounterMergeRAM_MergeLoop (run mergeCounterCode ω c 6) k x (a+1) := by
  have hw : 0< w := by cases w <;> simp_all
  have test := lemma92CounterMergeRAM_merge_test h hw
  rw [decide_eq_false ht] at test
  have one : (1:BitVec w).toNat=1 := Nat.mod_eq_of_lt (show 1<2^w by omega)
  have half : (c.mem 8 >>> (c.mem 6).toNat).toNat=x/2^(a+1) := by
    rw [h.unit,one,BitVec.toNat_ushiftRight,Nat.shiftRight_eq_div_pow,h.mantissa,
      Nat.div_div_eq_div_mul,← pow_add]
  have inc : (c.mem 9+c.mem 6).toNat=a+1 := by
    rw [BitVec.toNat_add,h.exponent,h.unit,one,Nat.mod_eq_of_lt hi]
  let d := run mergeCounterCode ω c 3
  have at9 : d.pc=9 := by
    simp [d,run,Function.iterate_succ_apply',step,mergeCounterCode,h.pc,Config.assign,Function.update,test]
  have cell (i : ℕ) (hn : i≠10) : d.mem i=c.mem i := by
    simp [d,run,Function.iterate_succ_apply',step,mergeCounterCode,h.pc,Config.assign,Function.update,test,hn]
  change lemma92CounterMergeRAM_MergeLoop (run mergeCounterCode ω c (3+3)) _ _ _
  rw [run_add]
  change lemma92CounterMergeRAM_MergeLoop (run mergeCounterCode ω d 3) _ _ _
  constructor <;> simp [run,Function.iterate_succ_apply',step,mergeCounterCode,at9,
    Config.assign,Function.update,cell 6 (by decide),cell 7 (by decide),cell 8 (by decide),cell 9 (by decide)]
  all_goals first | exact h.unit | exact h.threshold | exact half | exact inc

private theorem lemma92CounterMergeRAM_merge_done {w : ℕ} (ω : ℕ→BitVec w) (c : Config w) {k x a : ℕ}
    (h : lemma92CounterMergeRAM_MergeLoop c k x a) (hw : 0< w) (ht : x/2^(a+(k+1))=0) :
    let d:=run mergeCounterCode ω c 3
    d.pc=12 ∧ (d.mem 8).toNat=x/2^a ∧ (d.mem 9).toNat=a := by
  have test := lemma92CounterMergeRAM_merge_test h hw
  rw [decide_eq_true ht] at test
  simp [run,Function.iterate_succ_apply',step,mergeCounterCode,h.pc,Config.assign,
    Function.update,test,h.mantissa,h.exponent]

theorem merge_counter_result {w : ℕ} (ω : ℕ→BitVec w) (c : Config w) (pc : c.pc=0)
    (u v : ℕ×ℕ) (k n : ℕ) (h1 : (c.mem 1).toNat=u.1) (h2 : (c.mem 2).toNat=u.2)
    (h3 : (c.mem 3).toNat=v.1) (h4 : (c.mem 4).toNat=v.2) (hk : (c.mem 5).toNat=k)
    (hkcap : k+1<2^w) (hncap : n<2^w) (hsum : val u+val v≤ n) :
    let x := val u+val v
    let t := 9+6*(Nat.log 2 x-k)
    let d := run mergeCounterCode ω c t
    d.pc=12 ∧ ((d.mem 8).toNat,(d.mem 9).toNat)=roundK k x := by
  let x := val u+val v
  let r := Nat.log 2 x-k
  have cap : x<2^w := hsum.trans_lt hncap
  have hw : 0< w := by cases w <;> simp_all
  have lo : r≤ x := (Nat.sub_le _ _).trans (Nat.log_le_self _ _)
  have invariant (a : ℕ) (ha : a≤ r) : lemma92CounterMergeRAM_MergeLoop (run mergeCounterCode ω c (6+6*a)) k x a := by
    induction a with
    | zero => simpa using lemma92CounterMergeRAM_merge_start ω c pc u v k h1 h2 h3 h4 hk hkcap cap
    | succ a ih =>
      have hlog : a+(k+1)≤ Nat.log 2 x := by dsimp [r] at ha; omega
      have hn0 : x≠0 := by intro he; simp [he] at hlog
      have power := (Nat.le_log_iff_pow_le (by decide : 1<2) hn0).mp hlog
      have nz : x/2^(a+(k+1))≠0 := Nat.ne_of_gt (Nat.div_pos power (by positivity))
      rw [show 6+6*(a+1)=6+6*a+6 by omega,run_add]
      exact lemma92CounterMergeRAM_merge_more ω _ (ih (by omega)) nz (by omega)
  have endPow : x<2^(r+(k+1)) :=
    (Nat.lt_pow_succ_log_self (by decide : 1<2) x).trans_le
      (Nat.pow_le_pow_right (by decide) (by dsimp [r]; omega))
  have endState := lemma92CounterMergeRAM_merge_done ω _ (invariant r le_rfl) hw (Nat.div_eq_of_lt endPow)
  change (run mergeCounterCode ω c (9+6*r)).pc=12 ∧ _
  rw [show 9+6*r=(6+6*r)+3 by omega, run_add]
  refine ⟨endState.1,?_⟩
  have rounded : roundK k x=(x/2^r,r) := by by_cases hz:x=0 <;> simp [roundK,hz,r]
  change _=roundK k x
  rw [rounded,endState.2.1,endState.2.2]

theorem merge_counter_space {w : ℕ} (ω : ℕ→BitVec w) (c : Config w) (t : ℕ) :
    (run mergeCounterCode ω c t).written ⊆ c.written∪{6,7,8,9,10} := by
  apply run_within
  · intro I hi
    simp only [mergeCounterCode,List.mem_cons,List.not_mem_nil,or_false] at hi
    rcases hi with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> simp [WritesWithin]
  · exact Finset.subset_union_left

end ExactPatternStream.ImplementationProof
end

/- Stage.CounterMergeFrame -/
section
namespace ExactPatternStream.ImplementationProof
open DynBrooks MachineProof

theorem merge_counter_frame {w : ℕ} (ω : ℕ→BitVec w) (c : Config w) (t : ℕ) :
    let d := run mergeCounterCode ω c t
    d.input=c.input ∧ d.output=c.output ∧ d.coinPos=c.coinPos ∧
    (∀ a∉({6,7,8,9,10} : Finset ℕ),d.mem a=c.mem a) ∧
    (c.mem 6=1 → d.mem 6=1) := by
  have once (z : Config w) :
      let d := step mergeCounterCode ω z
      d.input=z.input ∧ d.output=z.output ∧ d.coinPos=z.coinPos ∧
      (∀ a∉({6,7,8,9,10} : Finset ℕ),d.mem a=z.mem a) ∧
      (z.mem 6=1 → d.mem 6=1) := by
    cases f : mergeCounterCode[z.pc]? with
    | none => simp [step,f]
    | some I =>
      have found := List.mem_of_getElem? f
      simp only [mergeCounterCode,List.mem_cons,List.not_mem_nil,or_false] at found
      have apart (a : ℕ) (out : a∉({6,7,8,9,10} : Finset ℕ)) :
          a≠6 ∧ a≠7 ∧ a≠8 ∧ a≠9 ∧ a≠10 := by simpa using out
      rcases found with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> first
        | refine ⟨by simp [step,f,Config.assign],by simp [step,f,Config.assign],
            by simp [step,f,Config.assign],?_,?_⟩
          · intro a ha
            obtain ⟨h6,h7,h8,h9,h10⟩ := apart a ha
            simp [step,f,Config.assign,Function.update_of_ne,h6,h7,h8,h9,h10]
          · intro one
            simp [step,f,Config.assign,one]
        | simp only [step,f]
          split <;> exact ⟨rfl,rfl,rfl,fun _ _=> rfl,id⟩
  induction t with
  | zero => exact ⟨rfl,rfl,rfl,fun _ _=> rfl,id⟩
  | succ t ih =>
    rw [run_succ]
    obtain ⟨inp,out,coin,keep,one⟩ := once (run mergeCounterCode ω c t)
    exact ⟨inp.trans ih.1,out.trans ih.2.1,coin.trans ih.2.2.1,
      fun a ha=>(keep a ha).trans (ih.2.2.2.1 a ha),
      fun initial=> one (ih.2.2.2.2 initial)⟩

theorem merge_counter_unit {w : ℕ} (ω : ℕ→BitVec w) (c : Config w) (pc : c.pc=0) (t : ℕ) :
    (run mergeCounterCode ω c (t+1)).mem 6=1 := by
  rw [run_succ_first]
  apply (merge_counter_frame ω (step mergeCounterCode ω c) t).2.2.2.2
  simp [step,mergeCounterCode,pc,Config.assign]

end ExactPatternStream.ImplementationProof
end

/- Stage.InlineCounterMergeFrame -/
section
namespace ExactPatternStream.ImplementationProof
open DynBrooks MachineProof

theorem inline_counter_merge_framed {Q : Program} {w entry : ℕ}
    (code : AtBoundary Q mergeCounterCode entry 12)
    (ω : ℕ→BitVec w) (c : Config w) (pc : c.pc=entry)
    (u v : ℕ×ℕ) (k n : ℕ)
    (u1 : (c.mem 1).toNat=u.1) (u2 : (c.mem 2).toNat=u.2)
    (v1 : (c.mem 3).toNat=v.1) (v2 : (c.mem 4).toNat=v.2)
    (precision : (c.mem 5).toNat=k) (kFit : k+1<2^w) (nFit : n<2^w)
    (sum : val u+val v≤ n) :
    ∃ t,let d := run Q ω c t
      d.pc=entry+12 ∧ ((d.mem 8).toNat,(d.mem 9).toNat)=roundK k (val u+val v) ∧
      d.mem 6=1 ∧ d.input=c.input ∧ d.output=c.output ∧ d.coinPos=c.coinPos ∧
      (∀ a∉({6,7,8,9,10} : Finset ℕ),d.mem a=c.mem a) ∧
      ∀ s≤ t,(run Q ω c s).written⊆c.written∪{6,7,8,9,10} := by
  let start : Config w := {c with pc:=0}
  let steps := 9+6*(Nat.log 2 (val u+val v)-k)
  let z := run mergeCounterCode ω start steps
  obtain ⟨exit,result⟩ := merge_counter_result ω start rfl u v k n
    u1 u2 v1 v2 precision kFit nFit sum
  have lift : atBase entry start=c := by cases c; simp_all [atBase,start]
  obtain ⟨t,_,same,prefixEq⟩ := inline_to_end
    (show AtBoundary Q mergeCounterCode entry mergeCounterCode.length from code)
    ω start z steps rfl exit
  rw [lift] at same prefixEq
  obtain ⟨input,output,coin,frame,_⟩ := merge_counter_frame ω start steps
  have unit : z.mem 6=1 := by
    change (run mergeCounterCode ω start steps).mem 6=1
    rw [show steps=(steps-1)+1 by dsimp [steps]; omega]
    exact merge_counter_unit ω start rfl _
  refine ⟨t,?_⟩
  dsimp only
  rw [same]
  refine ⟨congrArg (entry+·) exit,result,unit,input,output,coin,frame,?_⟩
  intro s hs
  rw [prefixEq s hs]
  exact merge_counter_space ω start s

end ExactPatternStream.ImplementationProof
end

/- Stage.PackedCounterCarry -/
section
namespace ExactPatternStream.CounterProof
open DynBrooks MachineProof ImplementationProof PackedRAM

private theorem lemma92PackedCounterCarry_carry_decode_at {Q : Program} {entry : ℕ} (code : CounterCarryAt Q entry) :
    ∀ j< decodeCounterPairOps.length,Q[entry+j]?=decodeCounterPairOps[j]?.map Assignment.instr := by
  intro j hj
  rw [code j (by change j<6 at hj; omega),counterCarryCode,
    List.getElem?_append_left (by simpa [List.length_append] using (show j<18 by change j<6 at hj; omega) : j<18),
    List.getElem?_append_left (by simpa using hj),List.getElem?_map]

private theorem lemma92PackedCounterCarry_carry_merge_at {Q : Program} {entry : ℕ} (code : CounterCarryAt Q entry) :
    AtBoundary Q mergeCounterCode (entry+6) 12 := by
  intro j hj
  rw [Nat.add_assoc,code (6+j) (by omega),counterCarryCode,
    List.getElem?_append_left (by simpa using (show 6+j<18 by omega) : 6+j<18),
    List.getElem?_append_right (by change 6≤6+j; omega)]
  change (mergeCounterCode.map (offsetInstr (entry+6)))[6+j-6]?=_
  rw [Nat.add_sub_cancel_left,List.getElem?_map]

private theorem lemma92PackedCounterCarry_carry_encode_at {Q : Program} {entry : ℕ} (code : CounterCarryAt Q entry) :
    ∀ j< encodeCounterResultOps.length,Q[entry+18+j]?=encodeCounterResultOps[j]?.map Assignment.instr := by
  intro j hj
  have bound : j<3 := hj
  rw [Nat.add_assoc,code (18+j) (by omega),counterCarryCode,
    List.getElem?_append_right (by change 18≤18+j; omega)]
  change (encodeCounterResultOps.map Assignment.instr)[18+j-18]?=_
  rw [Nat.add_sub_cancel_left,List.getElem?_map]

private theorem lemma92PackedCounterCarry_reg_eval_frame {w : ℕ} (ops : List Assignment) (mem : ℕ→BitVec w)
    (i : ℕ) (keep : i∉regCells ops) : regEval ops mem i=mem i := by
  induction ops generalizing mem with
  | nil => rfl
  | cons op ops ih =>
    have outside : i≠op.dst ∧ i∉regCells ops := by simpa [regCells] using keep
    change regEval ops (op.apply mem) i=mem i
    rw [ih _ outside.2]
    exact Function.update_of_ne outside.1 _ _

theorem inline_counter_carry {Q : Program} {w entry : ℕ} (code : CounterCarryAt Q entry)
    (ω : ℕ→BitVec w) (c : Config w) (pc : c.pc=entry) (k n left right : ℕ)
    (hl : 0< left) (hr : 0< right)
    (a : (c.mem 20).toNat=left) (b : (c.mem 21).toNat=right)
    (radix : (c.mem 23).toNat=2^(k+1)) (unit : (c.mem 8).toNat=1)
    (precision : (c.mem 5).toNat=k) (kFit : k+1<2^w) (nFit : n<2^w)
    (sum : val (decodeDigit k left)+val (decodeDigit k right)≤ n)
    (fit : let z := roundK k (val (decodeDigit k left)+val (decodeDigit k right))
      1+(z.1+2^(k+1)*z.2)<2^w) :
    ∃ t, let d := run Q ω c t
      let z := roundK k (val (decodeDigit k left)+val (decodeDigit k right))
      d.pc=entry+21 ∧ (d.mem 15).toNat=1+(z.1+2^(k+1)*z.2) ∧
      d.input=c.input ∧ d.output=c.output ∧ d.coinPos=c.coinPos ∧
      (∀ i∉counterCarryCells,d.mem i=c.mem i) ∧
      ∀ s≤ t,(run Q ω c s).written⊆c.written∪counterCarryCells := by
  let u := decodeDigit k left
  let v := decodeDigit k right
  let z := roundK k (val u+val v)
  let p := run Q ω c 6
  have dec : ∀ j< decodeCounterPairOps.length,
      Q[c.pc+j]?=decodeCounterPairOps[j]?.map Assignment.instr := pc.symm ▸ lemma92PackedCounterCarry_carry_decode_at code
  obtain ⟨lP,iP,oP,rP,hU,hV,kP,bP,wP⟩ :=
    inline_decode_counter_pair Q ω c dec k left right hl hr a b radix unit
  have lP' : p.pc=entry+6 := lP.trans (congrArg (·+6) pc)
  change p.mem 5=c.mem 5 at kP
  change p.mem 23=c.mem 23 at bP
  change p.written=c.written∪regCells decodeCounterPairOps at wP
  have pMem : p.mem=regEval decodeCounterPairOps c.mem := (reg_circuit Q ω _ c dec).2.1
  obtain ⟨loop,lM,res,one,iM,oM,rM,fM,wM⟩ :=
    inline_counter_merge_framed (lemma92PackedCounterCarry_carry_merge_at code) ω p lP' u v k n
      (congrArg Prod.fst hU) (congrArg Prod.snd hU) (congrArg Prod.fst hV) (congrArg Prod.snd hV)
      (by rw [kP,precision]) kFit nFit sum
  let m := run Q ω p loop
  have lM' : m.pc=entry+18 := lM
  have bM : (m.mem 23).toNat=2^(k+1) := by rw [fM 23 (by decide),bP,radix]
  have enc : ∀ j< encodeCounterResultOps.length,
      Q[m.pc+j]?=encodeCounterResultOps[j]?.map Assignment.instr := lM'.symm ▸ lemma92PackedCounterCarry_carry_encode_at code
  obtain ⟨lD,iD,oD,rD,digit,wD⟩ :=
    inline_encode_counter_result Q ω m enc k z.1 z.2
      (congrArg Prod.fst res) (congrArg Prod.snd res)
      bM (by rw [one]; exact BitVec.toNat_one (by
        by_contra h
        have hw : w=0 := by omega
        simp [hw] at nFit kFit)) fit
  let d := run Q ω m 3
  change d.written=m.written∪regCells encodeCounterResultOps at wD
  have dMem : d.mem=regEval encodeCounterResultOps m.mem := (reg_circuit Q ω _ m enc).2.1
  have lD' : d.pc=entry+21 := lD.trans (congrArg (·+3) lM')
  have full : run Q ω c (6+loop+3)=d := by rw [run_add,run_add]
  have charge : d.written⊆c.written∪counterCarryCells := by
    rw [wD]
    have mid : m.written⊆(c.written∪regCells decodeCounterPairOps)∪{6,7,8,9,10} := by
      have writes := wM loop le_rfl
      rwa [wP] at writes
    simpa [counterCarryCells,Finset.union_assoc] using
      Finset.union_subset_union mid (Finset.Subset.refl _)
  refine ⟨6+loop+3,?_⟩
  dsimp only
  rw [full]
  refine ⟨lD',digit,iD.trans (iM.trans iP),oD.trans (oM.trans oP),rD.trans (rM.trans rP),?_,?_⟩
  · intro i outside
    simp only [counterCarryCells,Finset.mem_union,not_or] at outside
    rw [dMem,lemma92PackedCounterCarry_reg_eval_frame _ _ _ outside.2,fM _ outside.1.2,pMem,lemma92PackedCounterCarry_reg_eval_frame _ _ _ outside.1.1]
  · intro s hs
    apply (run_written_mono Q ω c hs).trans
    rwa [full]

end ExactPatternStream.CounterProof
end

/- Stage.OccupiedCounterSlotRAM -/
section
namespace ExactPatternStream.CounterProof
open DynBrooks MachineProof PackedRAM HashProof

private theorem lemma92OccupiedCounterSlotRAM_carry_cells_below : counterCarryCells⊆Finset.range 28 := by decide
private theorem lemma92OccupiedCounterSlotRAM_clear_cells_below : regCells clearCarryOps⊆Finset.range 28 := by decide

theorem inline_occupied_counter_slot {Q : Program} {w entry : ℕ}
    (code : CounterCarryAt Q entry)
    (prepare : ∀ j < clearCarryOps.length,Q[entry+21+j]?=clearCarryOps[j]?.map Assignment.instr)
    (store : ∀ j < 26,Q[entry+27+j]?=putFieldCode[j]?)
    (ω : ℕ→BitVec w) (c : Config w) (pc : c.pc=entry)
    (k n left right base offset width : ℕ)
    (hl : 0 < left) (hr : 0 < right)
    (a : (c.mem 20).toNat=left) (b : (c.mem 21).toNat=right)
    (radix : (c.mem 23).toNat=2^(k+1)) (unit : (c.mem 8).toNat=1)
    (precision : (c.mem 5).toNat=k) (kFit : k+1 < 2^w) (nFit : n < 2^w)
    (sum : val (decodeDigit k left)+val (decodeDigit k right) ≤ n)
    (fit : let z := roundK k (val (decodeDigit k left)+val (decodeDigit k right))
      1+(z.1+2^(k+1)*z.2) < 2^w)
    (hw : 0 < w) (hq : width ≤ w) (offsetAt : (c.mem 24).toNat=offset)
    (wordAt : (c.mem 25).toNat=w) (baseAt : (c.mem 26).toNat=base)
    (widthAt : (c.mem 27).toNat=width)
    (safe : 28 ≤ base) (cap : base+offset/w+1 < 2^w) :
    ∃ t,let d := run Q ω c t
      let z := roundK k (val (decodeDigit k left)+val (decodeDigit k right))
      d.pc=entry+53 ∧ (d.mem 21).toNat=1+(z.1+2^(k+1)*z.2) ∧
      d.input=c.input ∧ d.output=c.output ∧ d.coinPos=c.coinPos ∧
      (∀ j,readBit d.mem base j=if offset ≤ j ∧ j < (offset+width) then false else readBit c.mem base j) ∧
      (∀ i∉occupiedSlotCells base offset w,d.mem i=c.mem i) ∧
      ∀ s ≤ t,(run Q ω c s).written⊆c.written∪occupiedSlotCells base offset w := by
  obtain ⟨t,loc,digit,inp,out,cur,frame,charges⟩ :=
    inline_counter_carry code ω c pc k n left right hl hr a b radix unit precision kFit nFit sum fit
  let x := run Q ω c t
  change (∀ i∉counterCarryCells,x.mem i=c.mem i) at frame
  have prep : ∀ j < clearCarryOps.length,Q[x.pc+j]?=clearCarryOps[j]?.map Assignment.instr :=
    loc.symm ▸ prepare
  obtain ⟨locY,memY,inpY,outY,curY,chargesY⟩ := reg_circuit Q ω clearCarryOps x prep
  let y := run Q ω x 6
  change y.mem=regEval clearCarryOps x.mem at memY
  change y.written=x.written∪regCells clearCarryOps at chargesY
  have yLoc : y.pc=entry+27 := locY.trans (congrArg (·+6) loc)
  have yOffset : (y.mem 1).toNat=offset := by
    rw [memY]
    simpa [clearCarryOps,regEval,Assignment.apply,RegOp.eval,frame 24 (by decide)] using offsetAt
  have yWord : (y.mem 2).toNat=w := by
    rw [memY]
    simpa [clearCarryOps,regEval,Assignment.apply,RegOp.eval,frame 25 (by decide)] using wordAt
  have yBase : (y.mem 3).toNat=base := by
    rw [memY]
    simpa [clearCarryOps,regEval,Assignment.apply,RegOp.eval,frame 26 (by decide)] using baseAt
  have yWidth : (y.mem 4).toNat=width := by
    rw [memY]
    simpa [clearCarryOps,regEval,Assignment.apply,RegOp.eval,frame 27 (by decide)] using widthAt
  have yDigit : y.mem 21=x.mem 15 := by
    rw [memY]
    simp [clearCarryOps,regEval,Assignment.apply,RegOp.eval]
  have yValue : y.mem 15=0 := by
    rw [memY]
    simp [clearCarryOps,regEval,Assignment.apply,RegOp.eval]
  have yKeep (i : ℕ) (away : i∉regCells clearCarryOps) : y.mem i=x.mem i := by
    have outside : i≠1 ∧ i≠2 ∧ i≠3 ∧ i≠4 ∧ i≠15 ∧ i≠21 := by
      simpa [regCells,clearCarryOps,and_assoc,and_left_comm,and_comm] using away
    obtain ⟨h1,h2,h3,h4,h15,h21⟩ := outside
    rw [memY]
    simp [clearCarryOps,regEval,Assignment.apply,Function.update_of_ne,h1,h2,h3,h4,h15,h21]
  have original (j : ℕ) : readBit y.mem base j=readBit c.mem base j := by
    unfold readBit
    have hi : base+j/w∉Finset.range 28 := fun h=>
      (Nat.not_lt_of_ge (safe.trans (Nat.le_add_right _ _))) (Finset.mem_range.mp h)
    rw [yKeep _ (fun h=> hi (lemma92OccupiedCounterSlotRAM_clear_cells_below h)),frame _ (fun h=> hi (lemma92OccupiedCounterSlotRAM_carry_cells_below h))]
  obtain ⟨locD,inpD,outD,curD,bits,keepD,chargesD⟩ :=
    inline_packed_field_store (base:=base) (i:=offset) (q:=width) store ω y yLoc hw hq yOffset yWord yBase yWidth (by omega) cap
  let d := run Q ω y 26
  have hLow : 21 < base+offset/w := (by decide : 21 < 28).trans_le (safe.trans (Nat.le_add_right _ _))
  have hHigh : 21 < base+offset/w+1 := hLow.trans_le (Nat.le_succ _)
  have carryD : d.mem 21=y.mem 21 :=
    keepD 21 (by simp [putFieldCells,hLow.ne,hHigh.ne])
  have full : run Q ω c (t+6+26)=d := by rw [run_add,run_add]
  have footprint : d.written⊆c.written∪occupiedSlotCells base offset w := by
    have up := chargesD 26 le_rfl
    rw [chargesY] at up
    have upX := charges t le_rfl
    simpa only [occupiedSlotCells,Finset.union_assoc] using
      up.trans (Finset.union_subset_union (Finset.union_subset_union upX (Finset.Subset.refl _))
        (Finset.Subset.refl _))
  refine ⟨t+6+26,?_⟩
  dsimp only
  rw [full]
  refine ⟨locD,by rw [carryD,yDigit]; exact digit,inpD.trans (inpY.trans inp),
    outD.trans (outY.trans out),curD.trans (curY.trans cur),?_,?_,?_⟩
  · intro j
    rw [bits,yValue,original]
    split <;> simp
  · intro i away
    simp only [occupiedSlotCells,Finset.mem_union,not_or] at away
    rw [keepD _ away.2,yKeep _ away.1.2,frame _ away.1.1]
  · intro s hs
    apply (run_written_mono Q ω c hs).trans
    rwa [full]

end ExactPatternStream.CounterProof
end

/- Stage.CounterSlotReadRAM -/
section
namespace ExactPatternStream.CounterProof
open DynBrooks MachineProof PackedRAM HashProof

theorem inline_load_counter_slot {Q : Program} {w entry vacant base off width digit : ℕ}
    (load : ∀ j < 16,Q[entry+j]?=getFieldCode[j]?)
    (test : ∀ j < 5,Q[entry+16+j]?=(slotDispatchCode vacant)[j]?)
    (ω : ℕ→BitVec w) (c : Config w) (loc : c.pc=entry)
    (rest : List ℕ) (image : SlotsAt c.mem base off width (digit::rest))
    (fit : digit < 2^width) (sign : width+1 ≤ w)
    (offsetAt : (c.mem 1).toNat=off) (wordAt : (c.mem 2).toNat=w)
    (baseAt : (c.mem 3).toNat=base) (widthAt : (c.mem 4).toNat=width)
    (safe : 28 ≤ base) (cap : base+off/w+1 < 2^w) :
    let d := run Q ω c 21
    d.pc=(if digit=0 then vacant else entry+21) ∧
    d.input=c.input ∧ d.output=c.output ∧ d.coinPos=c.coinPos ∧
    (d.mem 20).toNat=digit ∧ d.mem 5=c.mem 28 ∧ d.mem 8=1 ∧
    (∀ i∉loadSlotCells,d.mem i=c.mem i) ∧
    ∀ s ≤ 21,(run Q ω c s).written⊆c.written∪loadSlotCells := by
  let a := run Q ω c 16
  have hw : 0 < w := by omega
  obtain ⟨locA,inpA,outA,curA,bits,keepA,writeA⟩ :=
    inline_packed_field_read (base:=base) (i:=off) (q:=width) load ω c loc hw (by omega)
      offsetAt wordAt baseAt widthAt (by omega) cap
  have hasDigit : a.mem 7=BitVec.ofNat w digit := slot_read_exact rest image fit _ bits
  have fullFit : digit < 2^w := fit.trans_le (Nat.pow_le_pow_right (by decide) (by omega))
  have natDigit : (a.mem 7).toNat=digit := by rw [hasDigit,BitVec.toNat_ofNat,Nat.mod_eq_of_lt fullFit]
  have lower : 2*(a.mem 7).toNat < 2^w := by
    rw [natDigit]
    exact slot_signed_bound fit sign
  obtain ⟨locB,inpB,outB,curB,valB,precB,oneB,keepB,writeB⟩ := inline_slot_dispatch test ω a locA hw lower
  let b := run Q ω a 5
  have isVacant : a.mem 7=0 ↔ digit=0 := by
    exact (BitVec.toNat_eq (x:=a.mem 7) (y:=0)).trans (by
      change (a.mem 7).toNat=0 ↔ digit=0
      rw [natDigit])
  have final : run Q ω c 21=b := by
    change run Q ω c (16+5)=b
    rw [run_add]
  dsimp only
  rw [final]
  refine ⟨by simpa only [isVacant] using locB,inpB.trans inpA,outB.trans outA,curB.trans curA,
    by rw [valB]; exact natDigit,precB.trans (keepA 28 (by decide)),oneB,?_,?_⟩
  · intro i outside
    have notA : i∉getFieldCells := fun h=> outside (Finset.mem_union_left _ h)
    have notB : i∉regCells slotDispatchOps := fun h=> outside (Finset.mem_union_right _ h)
    exact (keepB i notB).trans (keepA i notA)
  · intro s hs
    apply (run_written_mono Q ω c hs).trans
    rw [final]
    exact (writeB 5 le_rfl).trans (by
      simpa [loadSlotCells,Finset.union_assoc] using
        Finset.union_subset_union (writeA 16 le_rfl) (Finset.Subset.refl _))

end ExactPatternStream.CounterProof
end

/- Stage.VacantCounterSlotRAM -/
section
namespace ExactPatternStream.CounterProof
open DynBrooks MachineProof PackedRAM HashProof

theorem inline_vacant_counter_slot {Q : Program} {w entry base offset width : ℕ}
    (copy : Q[entry]?=some (.bor 15 21 21))
    (store : ∀ j < 26,Q[entry+1+j]?=putFieldCode[j]?)
    (ω : ℕ→BitVec w) (c : Config w) (loc : c.pc=entry)
    (hw : 0 < w) (hq : width ≤ w) (offsetAt : (c.mem 1).toNat=offset)
    (wordAt : (c.mem 2).toNat=w) (baseAt : (c.mem 3).toNat=base)
    (widthAt : (c.mem 4).toNat=width) (safe : 28 ≤ base) (cap : base+offset/w+1 < 2^w) :
    let d := run Q ω c 27
    d.pc=entry+27 ∧ d.input=c.input ∧ d.output=c.output ∧ d.coinPos=c.coinPos ∧
    (∀ j,readBit d.mem base j =
      if offset ≤ j ∧ j < (offset+width) then (c.mem 21).getLsbD (j-offset) else readBit c.mem base j) ∧
    (∀ i∉putFieldCells base offset w,d.mem i=c.mem i) ∧
    ∀ s ≤ 27,(run Q ω c s).written⊆c.written∪putFieldCells base offset w := by
  let a := c.assign 15 (c.mem 21)
  have firstInstr : step Q ω c=a := by simp [step,loc,copy,a]
  have aLoc : a.pc=entry+1 := by simp [a,Config.assign,loc]
  have live (i : ℕ) (away : i≠15) : a.mem i=c.mem i := Function.update_of_ne away _ _
  have heap (j : ℕ) : readBit a.mem base j=readBit c.mem base j := by
    unfold readBit
    have ge : 28 ≤ base+j/w := safe.trans (Nat.le_add_right _ _)
    rw [live _ ((show 15 < 28 by decide).trans_le ge).ne.symm]
  obtain ⟨dLoc,inp,out,cur,bits,keep,charge⟩ :=
    inline_packed_field_store store ω a aLoc hw hq
      (by rwa [live 1 (by decide)]) (by rwa [live 2 (by decide)]) (by rwa [live 3 (by decide)])
      (by rwa [live 4 (by decide)]) (by omega) cap
  have allSteps : run Q ω c 27=run Q ω a 26 := by
    change run Q ω c (26+1)=run Q ω a 26
    rw [run_succ_first,firstInstr]
  dsimp only
  rw [allSteps]
  refine ⟨dLoc,inp,out,cur,?_,?_,?_⟩
  · intro j
    rw [bits,heap]
    rfl
  · intro i outside
    have i15 : i≠15 := by
      intro eqn
      subst i
      exact outside (Finset.mem_union_left _ (Finset.mem_range.mpr (by decide)))
    exact (keep i outside).trans (live i i15)
  · intro s hs
    have writes : a.written∪putFieldCells base offset w=c.written∪putFieldCells base offset w := by
      change insert 15 c.written∪putFieldCells base offset w=_
      have mem : 15∈putFieldCells base offset w := Finset.mem_union_left _ (Finset.mem_range.mpr (by decide))
      rw [Finset.insert_union,Finset.insert_eq_of_mem (Finset.mem_union_right _ mem)]
    apply (run_written_mono Q ω c hs).trans
    rw [allSteps,←writes]
    exact charge 26 le_rfl

end ExactPatternStream.CounterProof
end

/- Stage.CounterStackCode -/
section
namespace ExactPatternStream.CounterProof
open DynBrooks MachineProof HashProof

private theorem lemma92CounterStackCode_flattened_fetch (parts : List Program) (i j : ℕ)
    (hi : i < parts.length) (hj : j < (parts[i]'hi).length) :
    parts.flatten[(parts.take i).flatten.length+j]?=(parts[i]'hi)[j]? := by
  induction parts generalizing i with
  | nil => simp at hi
  | cons p ps ih =>
    cases i with
    | zero =>
      have eq : (p++ps.flatten)[j]?=p[j]? := List.getElem?_append_left hj
      simpa using eq
    | succ i =>
      have small : i < ps.length := by simpa using hi
      change (p++ps.flatten)[(p++(ps.take i).flatten).length+j]?=(ps[i]'small)[j]?
      rw [List.length_append,Nat.add_assoc,List.getElem?_append_right (Nat.le_add_right _ _),
        Nat.add_sub_cancel_left]
      exact ih i small hj

private theorem lemma92CounterStackCode_stack_site {Q : Program} {entry ret : ℕ} (code : CounterStackAt Q entry ret)
    (i : ℕ) (hi : i < (counterStackParts entry ret).length) (j : ℕ)
    (hj : j < ((counterStackParts entry ret)[i]'hi).length) :
    Q[entry+((counterStackParts entry ret).take i).flatten.length+j]?=
      ((counterStackParts entry ret)[i]'hi)[j]? := by
  let p := counterStackParts entry ret
  have bound : (p.take i).flatten.length+j < p.flatten.length := by
    by_contra! bad
    have miss := List.getElem?_eq_none bad
    rw [lemma92CounterStackCode_flattened_fetch p i j hi hj] at miss
    rw [List.getElem?_eq_getElem hj] at miss
    cases miss
  rw [Nat.add_assoc,code _ bound]
  exact lemma92CounterStackCode_flattened_fetch p i j hi hj

theorem counter_stack_sites {Q : Program} {entry ret : ℕ} (code : CounterStackAt Q entry ret) :
    CounterStackSites Q entry ret := by
  refine ⟨?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩
  · exact fun j hj=> lemma92CounterStackCode_stack_site code 0 (by change 0 < 9; decide) j hj
  · exact fun j hj=> lemma92CounterStackCode_stack_site code 1 (by change 1 < 9; decide) j hj
  · exact fun j hj=> lemma92CounterStackCode_stack_site code 2 (by change 2 < 9; decide) j hj
  · exact fun j hj=> lemma92CounterStackCode_stack_site code 3 (by change 3 < 9; decide) j hj
  · intro j hj
    have h := lemma92CounterStackCode_stack_site code 4 (by change 4 < 9; decide) j (by simpa [counterStackParts] using hj)
    change Q[entry+45+j]?=(clearCarryOps.map Assignment.instr)[j]? at h
    rw [List.getElem?_map] at h
    exact h
  · exact fun j hj=> lemma92CounterStackCode_stack_site code 5 (by change 5 < 9; decide) j hj
  · exact fun j hj=> lemma92CounterStackCode_stack_site code 6 (by change 6 < 9; decide) j hj
  · exact lemma92CounterStackCode_stack_site code 7 (by change 7 < 9; decide) 0 (by change 0 < 27; decide)
  · intro j hj
    have h := lemma92CounterStackCode_stack_site code 7 (by change 7 < 9; decide) (1+j) (by change 1+j < 27; omega)
    rw [show entry+86+j=entry+85+(1+j) by omega]
    change Q[entry+85+(1+j)]?=([.bor 15 21 21]++putFieldCode)[1+j]? at h
    rw [h,List.getElem?_append_right (by change 1 ≤ 1+j; omega)]
    change putFieldCode[1+j-1]?=putFieldCode[j]?
    rw [Nat.add_sub_cancel_left]
  · exact lemma92CounterStackCode_stack_site code 8 (by change 8 < 9; decide) 0 (by change 0 < 1; decide)

end ExactPatternStream.CounterProof
end

/- Stage.CounterSlotBudget -/
section
namespace ExactPatternStream.CounterProof

theorem empty_slot_weight (k : ℕ) : slotWeight k 0=0 := by
  simp [slotWeight,decodeDigit,val]

private theorem lemma92CounterSlotBudget_digit_of_pair {k N : ℕ} {z : ℕ×ℕ} (legal : IsCounter k z) (bound : val z ≤ N) :
    cellDigit (pack k N z)=1+(z.1+2^(k+1)*z.2) := by
  have eqn := unpack_pack (N:=N) legal bound
  change (↑(pack k N z).1,↑(pack k N z).2)=z at eqn
  exact congrArg (fun a : ℕ×ℕ => 1+(a.1+2^(k+1)*a.2)) eqn

theorem merge_digit_layout (k N left right : ℕ) (bound : slotWeight k left+slotWeight k right ≤ N) :
    let z := roundK k (slotWeight k left+slotWeight k right)
    mergeDigit k N left right=1+(z.1+2^(k+1)*z.2) := by
  let x := slotWeight k left+slotWeight k right
  exact lemma92CounterSlotBudget_digit_of_pair (round_spec k x).1 ((round_spec k x).2.1.trans bound)

theorem merge_digit_valid (k N left right : ℕ) (bound : slotWeight k left+slotWeight k right ≤ N) :
    0 < mergeDigit k N left right ∧ mergeDigit k N left right < 2^slotBits k N ∧
      IsCounter k (decodeDigit k (mergeDigit k N left right)) ∧
      slotWeight k (mergeDigit k N left right) ≤ slotWeight k left+slotWeight k right := by
  let x := slotWeight k left+slotWeight k right
  let z := roundK k x
  have rounded := round_spec k x
  have decoded : decodeDigit k (mergeDigit k N left right)=z :=
    (decode_cell (pack k N z)).trans (unpack_pack rounded.1 (rounded.2.1.trans bound))
  refine ⟨by simp [mergeDigit,cellDigit],digit_bounded _,?_,?_⟩
  · rw [decoded]
    exact rounded.1
  · unfold slotWeight
    exact (congrArg val decoded).le.trans rounded.2.1

theorem slot_carry_budget (k N left carry : ℕ) (rest : List ℕ) (R : ℕ)
    (budget : slotMass k (left::rest)+R+slotWeight k carry ≤ N) :
    let next := mergeDigit k N left carry
    slotWeight k left+slotWeight k carry ≤ N ∧
      slotMass k rest+R+slotWeight k next ≤ N ∧
      0 < next ∧ next < 2^slotBits k N := by
  simp only [slotMass,List.map_cons,List.sum_cons] at budget
  have sum : slotWeight k left+slotWeight k carry ≤ N := by omega
  have next := merge_digit_valid k N left carry sum
  exact ⟨sum,by unfold slotMass; omega,next.1,next.2.1⟩

theorem push_slots_budget (k N : ℕ) (xs : List ℕ) (root carry : ℕ)
    (budget : slotMass k xs+slotWeight k root+slotWeight k carry ≤ N) :
    let out := pushSlots k N xs root carry
    out.1.length=xs.length ∧ slotMass k out.1+slotWeight k out.2≤
      slotMass k xs+slotWeight k root+slotWeight k carry := by
  induction xs generalizing carry with
  | nil => simp [pushSlots,slotMass]
  | cons left rest ih =>
    by_cases vacant : left=0
    · subst left
      simp [pushSlots,slotMass,empty_slot_weight] <;> omega
    · have h := slot_carry_budget k N left carry rest (slotWeight k root) budget
      let next := mergeDigit k N left carry
      obtain ⟨length,weight⟩ := ih next h.2.1
      have shrinks : slotWeight k next ≤ slotWeight k left+slotWeight k carry :=
        (merge_digit_valid k N left carry h.1).2.2.2
      simp only [pushSlots,if_neg vacant,List.length_cons]
      refine ⟨congrArg (·+1) length,?_⟩
      dsimp only [next] at weight shrinks
      simp only [slotMass,List.map_cons,List.sum_cons,empty_slot_weight,zero_add] at weight ⊢
      omega

end ExactPatternStream.CounterProof
end

/- Stage.StackPushPrologue -/
section
namespace ExactPatternStream.CounterProof
open DynBrooks MachineProof PackedRAM

theorem stack_push_prologue {Q : Program} {w k base off width remain carry incoming origin depth : ℕ}
    (ω : ℕ → BitVec w) (c : Config w)
    (code : ∀ j < 7, Q[c.pc+j]?=(stackPushOps incoming origin depth)[j]?.map Assignment.instr)
    (arg0 : 30 ≤ incoming) (arg1 : 30 ≤ origin) (arg2 : 30 ≤ depth) (safe : 30 ≤ base)
    (value : (c.mem incoming).toNat=carry) (start : (c.mem origin).toNat=off)
    (count : (c.mem depth).toNat=remain) (radix : (c.mem 23).toNat=2^(k+1))
    (ww : (c.mem 25).toNat=w) (heap : (c.mem 26).toNat=base)
    (bits : (c.mem 27).toNat=width) (prec : (c.mem 28).toNat=k) :
    let d := run Q ω c 7
    d.pc=c.pc+7 ∧ StackRegs w k base off width remain carry d ∧
    d.input=c.input ∧ d.output=c.output ∧ d.coinPos=c.coinPos ∧
    (∀ j, readBit d.mem base j=readBit c.mem base j) ∧
    (∀ i, 30 ≤ i → d.mem i=c.mem i) ∧
    d.written = c.written ∪ {21,24,29,1,2,3,4} := by
  let ops := stackPushOps incoming origin depth
  obtain ⟨pc,mem,inp,out,coin,writes⟩ := reg_circuit Q ω ops c code
  let d := run Q ω c 7
  change d.mem=regEval ops c.mem at mem
  have orig_ne : origin ≠ 21 := by omega
  have depth_ne_21 : depth ≠ 21 := by omega
  have depth_ne_24 : depth ≠ 24 := by omega
  have permanent (i : ℕ) (lo : 30 ≤ i) : d.mem i=c.mem i := by
    rw [mem]
    simp [ops,stackPushOps,regEval,Assignment.apply,Function.update_of_ne,show i≠1 by omega,
      show i≠2 by omega,show i≠3 by omega,show i≠4 by omega,show i≠21 by omega,
      show i≠24 by omega,show i≠29 by omega]
  have regs : StackRegs w k base off width remain carry d := by
    constructor <;> rw [mem] <;>
      simp [ops,stackPushOps,regEval,Assignment.apply,RegOp.eval,orig_ne,
        depth_ne_21,depth_ne_24,value,start,count,radix,ww,heap,bits,prec]
  refine ⟨pc,regs,inp,out,coin,?_,permanent,?_⟩
  · intro j
    unfold readBit
    exact congrArg (fun v : BitVec w => v.getLsbD (j%w)) (permanent _ (safe.trans (Nat.le_add_right _ _)))
  · exact writes.trans (congrArg (c.written ∪ ·) (show regCells ops={21,24,29,1,2,3,4} by
      change ([21,24,29,1,2,3,4] : List ℕ).toFinset=_
      decide))

end ExactPatternStream.CounterProof
end

/- Stage.StackPaddingControl -/
section
namespace ExactPatternStream.CounterProof
open DynBrooks MachineProof PackedRAM

theorem stack_pad_test {Q : Program} {w entry done n : ℕ}
    (code : ∀ j < 4,Q[entry+j]?=(stackPadTest done)[j]?)
    (ω : ℕ → BitVec w) (c : Config w) (pc : c.pc=entry) (hw : 0 < w)
    (num : (c.mem 34).toNat=n) (bound : 2*n < 2^w) :
    let d := run Q ω c (if n=0 then 3 else 4)
    d.pc=(if n=0 then done else entry+4) ∧
    (d.mem 32).toNat=1 ∧ (d.mem 34).toNat=n-1 ∧
    d.input=c.input ∧ d.output=c.output ∧ d.coinPos=c.coinPos ∧
    (∀ i∉({32,34,35}:Finset ℕ),d.mem i=c.mem i) ∧
    d.written ⊆ c.written∪{32,34,35} := by
  let a := c.assign 32 1
  let b := a.assign 35 (c.mem 34-1)
  have e0 : step Q ω c=a := by
    have h : Q[entry]?=some (.one 32) := code 0 (by decide)
    rw [step,pc,h]
  have pcA : a.pc=entry+1 := by simp [a,Config.assign,pc]
  have e1 : step Q ω a=b := by
    have h : Q[entry+1]?=some (.sub 35 34 32) := code 1 (by decide)
    rw [step,pcA,h]
    rfl
  have pcB : b.pc=entry+2 := by simp [b,Config.assign,pcA]
  have guard : (b.mem 35).msb=decide (n=0) := by
    have h := header_zero_test hw (c.mem 34) (by rwa [num])
    simpa only [b,Config.assign,Function.update_self,num] using h
  have run2 : run Q ω c 2=b := by
    change run Q ω c (0+1+1)=b
    rw [run_succ,run_succ,run_zero,e0,e1]
  have test := code 2 (by decide)
  change Q[entry+2]?=some (.bltz 35 done) at test
  have finish (d : Config w) (mem : ∀ i∉({32,34,35}:Finset ℕ), d.mem i=c.mem i)
      (writes : d.written ⊆ c.written∪{32,34,35}) :
      (∀ i∉({32,34,35}:Finset ℕ), d.mem i=c.mem i) ∧ d.written⊆c.written∪{32,34,35} :=
    ⟨mem,writes⟩
  by_cases zero : n=0
  · have ran : run Q ω c 3={b with pc:=done} := by
      change run Q ω c (2+1)=_
      rw [run_succ,run2,step,pcB,test]
      simp [guard,zero]
    simp only [if_pos zero,ran]
    refine ⟨by trivial,BitVec.toNat_one hw,?_,rfl,rfl,rfl,?_⟩
    · change (c.mem 34).toNat=n-1
      simpa only [zero,Nat.zero_sub] using num
    apply finish
    · intro i hi
      simp only [Finset.mem_insert,Finset.mem_singleton,not_or] at hi
      simp [a,b,Config.assign,Function.update_of_ne,hi.1,hi.2.2]
    · change insert 35 (insert 32 c.written) ⊆ _
      simp [Finset.insert_subset_iff]
      exact (Finset.subset_insert ..).trans ((Finset.subset_insert ..).trans (Finset.subset_insert ..))
  · let u : Config w := {b with pc:=entry+3}
    have ran : run Q ω c 3=u := by
      change run Q ω c (2+1)=_
      rw [run_succ,run2,step,pcB,test]
      simp [guard,zero,u,pcB]
    have one : (1:BitVec w).toNat=1 := BitVec.toNat_one hw
    have sub : (c.mem 34-1).toNat=n-1 := by
      have le : (1:BitVec w) ≤ c.mem 34 := by
        rw [BitVec.le_def,one,num]
        omega
      rw [BitVec.toNat_sub_of_le le,one,num]
    have e3 : step Q ω u=u.assign 34 (c.mem 34-1) := by
      have h : Q[entry+3]?=some (.bor 34 35 35) := code 3 (by decide)
      rw [step,show u.pc=entry+3 from rfl,h]
      simp [u,b,Config.assign]
    have final : run Q ω c 4=u.assign 34 (c.mem 34-1) := by
      change run Q ω c (3+1)=_
      rw [run_succ,ran,e3]
    simp only [if_neg zero,final]
    refine ⟨rfl,BitVec.toNat_one hw,sub,rfl,rfl,rfl,?_⟩
    apply finish
    · intro i hi
      simp only [Finset.mem_insert,Finset.mem_singleton,not_or] at hi
      simp [u,b,a,Config.assign,Function.update_of_ne,hi.1,hi.2.1,hi.2.2]
    · change insert 34 (insert 35 (insert 32 c.written)) ⊆ _
      simp [Finset.insert_subset_iff]
      exact (Finset.subset_insert ..).trans ((Finset.subset_insert ..).trans (Finset.subset_insert ..))

end ExactPatternStream.CounterProof
end

/- Stage.WriteFootprintFrame -/
section
namespace ExactPatternStream.PackedRAM
open DynBrooks MachineProof

private theorem lemma92WriteFootprintFrame_step_prior {w : ℕ} (Q : Program) (ω : ℕ → BitVec w)
    (cells : Finset ℕ) (c : Config w) :
    step Q ω (withPriorWrites cells c) = withPriorWrites cells (step Q ω c) := by
  cases f : Q[c.pc]? with
  | none => simp [withPriorWrites,step,f]
  | some i =>
    cases i with
    | bltz i l =>
      by_cases test : (c.mem i).msb=true <;> simp [step,withPriorWrites,f,test]
    | read i =>
      cases h : c.input <;> simp [step,withPriorWrites,f,h,Config.assign,Finset.insert_union]
    | _ => simp [withPriorWrites,step,f,Config.assign,Finset.insert_union]

theorem run_prior {w : ℕ} (Q : Program) (ω : ℕ → BitVec w)
    (cells : Finset ℕ) (c : Config w) (t : ℕ) :
    run Q ω (withPriorWrites cells c) t = withPriorWrites cells (run Q ω c t) := by
  induction t with
  | zero => rfl
  | succ t ih => rw [run_succ,run_succ,ih,lemma92WriteFootprintFrame_step_prior]

private theorem lemma92WriteFootprintFrame_step_mem_of_unwritten {w : ℕ} (Q : Program) (ω : ℕ → BitVec w)
    (c : Config w) (i : ℕ) (away : i ∉ (step Q ω c).written) :
    (step Q ω c).mem i = c.mem i := by
  cases f : Q[c.pc]? with
  | none => simp [step,f]
  | some instr =>
    cases instr with
    | bltz k l => by_cases test : (c.mem k).msb=true <;> simp [step,f,test]
    | read k =>
      cases inp : c.input <;> simp [step,f,Config.assign,inp] at away ⊢
      exact Function.update_of_ne away.1 _ _
    | _ =>
      simp [step,f,Config.assign] at away ⊢
      all_goals exact Function.update_of_ne away.1 _ _

theorem run_mem_of_unwritten {w : ℕ} (Q : Program) (ω : ℕ → BitVec w)
    (c : Config w) (t i : ℕ) (away : i ∉ (run Q ω c t).written) :
    (run Q ω c t).mem i = c.mem i := by
  induction t with
  | zero => rfl
  | succ t ih =>
    rw [run_succ] at away ⊢
    exact (lemma92WriteFootprintFrame_step_mem_of_unwritten Q ω _ _ away).trans
      (ih (fun h => away (step_written_mono Q ω _ h)))

end ExactPatternStream.PackedRAM
end

/- Stage.StackLabelDecode -/
section
namespace ExactPatternStream.MachineProof
open SoundProof DynBrooks

theorem label_append_value (xs ys : List Bool) :
    (BitVec.ofBoolListBE (xs++ys)).toNat =
      (BitVec.ofBoolListBE xs).toNat * 2^ys.length + (BitVec.ofBoolListBE ys).toNat := by
  induction xs with
  | nil => simp [BitVec.ofBoolListBE]
  | cons x xs ih =>
    simp only [List.cons_append,BitVec.ofBoolListBE,BitVec.toNat_cons',Nat.shiftLeft_eq,
      List.length_append,Nat.pow_add,Nat.add_mul,ih,Nat.mul_assoc,Nat.add_assoc]

theorem positive_label_value {σ m : ℕ} (i : ℕ) (y : List Bool) (z : ℕ×ℕ) (a : Bool)
    (hm : z.1<2^(kCnt σ m+1)) (he : z.2<2^expBits σ m) :
    (BitVec.ofBoolListBE (codeLabel σ m (i+1) (.node y z a))).toNat =
      (((BitVec.ofBoolListBE y).toNat*2^(kCnt σ m+1)+z.1)*2^expBits σ m+z.2)*2+a.toNat := by
  have mv : (BitVec.ofBoolListBE (natBits (kCnt σ m+1) z.1)).toNat=z.1 :=
    PackedRAM.decode_reversed_test_bits hm
  have ev : (BitVec.ofBoolListBE (natBits (expBits σ m) z.2)).toNat=z.2 :=
    PackedRAM.decode_reversed_test_bits he
  have spec : codeLabel σ m (i+1) (.node y z a) =
      false :: (((y++natBits (kCnt σ m+1) z.1)++natBits (expBits σ m) z.2)++[a]) := by
    simp [codeLabel,codeCnt,List.append_assoc]
  rw [spec]
  simp only [BitVec.ofBoolListBE,BitVec.toNat_cons',Bool.toNat_false,Nat.zero_shiftLeft,Nat.zero_add]
  rw [label_append_value,label_append_value,label_append_value,mv,ev]
  simp [natBits,BitVec.ofBoolListBE]

end ExactPatternStream.MachineProof
end

/- Stage.TriggerWeight -/
section
namespace ExactPatternStream.SoundProof
open ExactPatternStream CompletenessProof ResidualProof

theorem wt_add (L R : List Leaf) : wt (L++R)=wt L+wt R := by simp [wt]

theorem forest_append (S T : List ParseTree) : forestWeight (S++T)=forestWeight S+forestWeight T := by
  rw [forestWeight,leaves_append,wt_add]; rfl

end ExactPatternStream.SoundProof
end

/- Stage.CounterSpace -/
section
namespace ExactPatternStream.CounterProof
open ExactPatternStream

private theorem lemma92CounterSpace_clog_cost {r : ℕ} (hr : 2≤ r) :
    (Nat.clog 2 r+1:ℕ) ≤ 3 * Real.logb 2 r := by
  have h2 : (1:ℝ)<2 := by norm_num
  have h1 : 1≤ Real.logb 2 r := by
    simpa [Real.logb_self_eq_one h2] using
      Real.logb_le_logb_of_le h2 (by norm_num : (0:ℝ)<2) (show (2:ℝ)≤ r by exact_mod_cast hr)
  have hn : Nat.clog 2 r≤ Nat.log 2 r+1 :=
    Nat.clog_le_of_le_pow (Nat.lt_pow_succ_log_self (by decide) r).le
  have hc : (Nat.clog 2 r:ℝ)≤(Nat.log 2 r:ℝ)+1 := by exact_mod_cast hn
  have hl : (Nat.log 2 r:ℝ)≤ Real.logb 2 r := by simpa using Real.natLog_le_logb r 2
  push_cast
  linarith

theorem bit_bound {k r N : ℕ} (hk : 1≤ k) (hr : 2≤ r) (hN : 4≤ N) :
    (((Nat.clog 2 r+1)*slotBits k N:ℕ):ℝ) ≤
      12*((k:ℝ)+Real.logb 2 (Real.logb 2 N))*Real.logb 2 r := by
  have h2 : (1:ℝ)<2 := by norm_num
  have hlogN : 2≤ Nat.log 2 N := Nat.le_log_of_pow_le (by decide) (by simpa using hN)
  have hc : Nat.clog 2 (Nat.log 2 N+1)≤ Nat.log 2 (Nat.log 2 N)+1 :=
    Nat.clog_le_of_le_pow (Nat.lt_pow_succ_log_self (by decide) (Nat.log 2 N))
  have hcast : (Nat.clog 2 (Nat.log 2 N+1):ℝ)≤(Nat.log 2 (Nat.log 2 N):ℝ)+1 := by exact_mod_cast hc
  have hinner : (Nat.log 2 N:ℝ)≤ Real.logb 2 N := by simpa using Real.natLog_le_logb N 2
  have houter : (Nat.log 2 (Nat.log 2 N):ℝ)≤ Real.logb 2 (Real.logb 2 N) := by
    calc
      _ ≤ Real.logb 2 (Nat.log 2 N:ℝ) := by simpa using Real.natLog_le_logb (Nat.log 2 N) 2
      _ ≤ _ := Real.logb_le_logb_of_le h2 (by exact_mod_cast (show 0< Nat.log 2 N by omega)) hinner
  have houter0 : 0≤ Real.logb 2 (Real.logb 2 N) :=
    (show 0≤(Nat.log 2 (Nat.log 2 N):ℝ) by positivity).trans houter
  have hk' : (1:ℝ)≤ k := by exact_mod_cast hk
  have hs : (slotBits k N:ℝ)≤4*((k:ℝ)+Real.logb 2 (Real.logb 2 N)) := by
    unfold slotBits
    push_cast
    linarith
  have ht := lemma92CounterSpace_clog_cost hr
  rw [Nat.cast_mul]
  calc
    _ ≤ (3*Real.logb 2 r)*(4*((k:ℝ)+Real.logb 2 (Real.logb 2 N))) :=
      mul_le_mul ht hs (by positivity) (by linarith [show (0:ℝ)≤(Nat.clog 2 r+1:ℕ) by positivity])
    _ = _ := by ring

theorem counters : ∃ K : ℝ, ∀ k : ℕ, 1 ≤ k →
    (∀ zs : List (ℕ × ℕ), 2 ≤ zs.length → (∀ z ∈ zs, IsCounter k z) →
      IsCounter k (sumK k zs) ∧
      val (sumK k zs) ≤ (zs.map val).sum ∧
      ((zs.map val).sum : ℝ) ≤
        Real.exp ((Nat.clog 2 zs.length : ℝ) * (2 : ℝ)⁻¹ ^ k) * (val (sumK k zs) : ℝ) ∧
      ∀ (xs : List ℝ) (θ : ℝ),
        List.Forall₂ (fun z x => (val z : ℝ) ≤ x ∧ x ≤ Real.exp θ * (val z : ℝ)) zs xs →
        (val (sumK k zs) : ℝ) ≤ xs.sum ∧
          xs.sum ≤ Real.exp (θ + (Nat.clog 2 zs.length : ℝ) * (2 : ℝ)⁻¹ ^ k) *
            (val (sumK k zs) : ℝ)) ∧
    ∀ r N : ℕ, 2 ≤ r → 4 ≤ N →
      ∃ ev : Evaluator Unit (ℕ × ℕ) (ℕ × ℕ),
        (ev.bits : ℝ) ≤ K * ((k : ℝ) + Real.logb 2 (Real.logb 2 N)) * Real.logb 2 r ∧
        ∀ zs : List (ℕ × ℕ), zs.length = r → (∀ z ∈ zs, IsCounter k z) →
          (zs.map val).sum ≤ N → ev.run () zs = sumK k zs := by
  refine ⟨12,?_⟩
  intro k hk
  constructor
  · intro zs _ hv
    obtain ⟨h1,h2,h3⟩ := sum_spec k zs hv
    exact ⟨h1,h2,h3,sum_propagation k zs hv⟩
  · intro r N hr hN
    obtain ⟨ev,hbits,hrun⟩ := counter_reader k r N
    exact ⟨ev,hbits ▸ bit_bound hk hr hN,hrun⟩

end ExactPatternStream.CounterProof
end

/- Stage.WeightInvariant -/
section
namespace ExactPatternStream.WeightProof
open ExactPatternStream

private theorem lemma92WeightInvariant_padding_ok (σ m d i w : ℕ) : Accurate σ m d (.padding i w) := by
  simp [Accurate,ParseTree.label,ParseTree.leaves,cntOf,roundK,IsCounter,wt,val]

private theorem lemma92WeightInvariant_base_ok (σ m : ℕ) (l : Leaf) (a : Bool) : Accurate σ m 0 (.base l a) := by
  cases l <;> simp [Accurate,ParseTree.label,ParseTree.leaves,cntOf,roundK,IsCounter,wt,val,
     Nat.one_lt_two_pow_iff]

private theorem lemma92WeightInvariant_expanded_ok {σ m d : ℕ} (S : List ParseTree) (ρ : ℕ → ℕ) (i w : ℕ)
    (h : ∀ z∈S, Accurate σ m d z) : ∀ z∈expand S ρ (.padding i w), Accurate σ m d z := by
  intro z hz
  obtain ⟨j,_,rfl⟩ := List.mem_map.mp hz
  split
  · rename_i a he
    have ha := List.mem_of_find?_eq_some he
    simp only [List.mem_range] at ha
    simpa [List.getD_eq_getElem?_getD,List.getElem?_eq_getElem ha] using h _ (List.getElem_mem ha)
  · exact lemma92WeightInvariant_padding_ok ..

private theorem lemma92WeightInvariant_wt_append (x y : List Leaf) : wt (x++y)=wt x+wt y := by simp [wt]

private theorem lemma92WeightInvariant_wt_children (zs : List (Bool×ParseTree)) :
    wt (ParseTree.leavesChildren zs)=(zs.map (fun z => wt z.2.leaves)).sum := by
  induction zs with
  | nil => rfl
  | cons z zs ih =>
    cases z
    simp [ParseTree.leavesChildren,lemma92WeightInvariant_wt_append,ih]

private theorem lemma92WeightInvariant_parent_ok {σ m : ℕ} (ω : Seeds σ m) (hk : 1≤ kCnt σ m) (d i c : ℕ)
    (u v : Label) (G : List (Bool×ParseTree)) (hlen : G.length=c+2)
    (h : ∀ z∈G, Accurate σ m d z.2) :
    Accurate σ m (d+Nat.clog 2 (c+2)) (parentNode (seededF ω) i u v c G) := by
  let k := kCnt σ m
  let zs := G.map fun z => cntOf σ m z.2.label
  let xs := G.map fun z => (wt z.2.leaves:ℝ)
  have hz : zs.length=c+2 := by simpa [zs] using hlen
  have hcnt : ∀ z∈zs, IsCounter k z := by
    intro z hmem
    rcases List.mem_map.mp hmem with ⟨a,ha,rfl⟩
    exact (h a ha).1
  have hre : List.Forall₂ (fun z x => (val z:ℝ)≤ x ∧ x≤ Real.exp ((d:ℝ)*(2:ℝ)⁻¹^k)*(val z:ℝ)) zs xs := by
    dsimp [zs,xs]
    rw [List.forall₂_map_left_iff,List.forall₂_map_right_iff,List.forall₂_same]
    exact fun a ha => (h a ha).2
  obtain ⟨_,h7⟩ := ExactPatternStream.CounterProof.counters
  obtain ⟨hnorm,_,_,hp⟩ := (h7 k hk).1 zs (by omega) hcnt
  have hs := hp xs ((d:ℝ)*(2:ℝ)⁻¹^k) hre
  have hwt : (wt (parentNode (seededF ω) i u v c G).leaves:ℝ)=xs.sum := by
    change (wt (ParseTree.leavesChildren G):ℝ)=_
    rw [lemma92WeightInvariant_wt_children]
    simp [xs,Function.comp_def]
  have hc : cntOf σ m (parentNode (seededF ω) i u v c G).label = sumK k zs := by
    simp [parentNode,seededF,ParseTree.label,cntOf,zs,k,List.map_map,Function.comp_def]
  unfold Accurate
  dsimp only
  rw [hc,hwt]
  refine ⟨hnorm,hs.1,?_⟩
  simpa only [hz,Nat.cast_add,add_mul] using hs.2

theorem parents_ok {σ m : ℕ} (ω : Seeds σ m) (hk : 1≤ kCnt σ m) (d i w : ℕ) (u : Label)
    (c : ℕ) (v : Label) (S : List ParseTree) (A : List Bool) (h : ∀ z∈S, Accurate σ m d z) :
    ∀ z∈(padGroup (seededF ω) i w u c v S A).2.2.2.2.1, Accurate σ m (d+Nat.clog 2 (c+2)) z := by
  let ls := labels S
  let H := expand S (padRho ls A u c v) (.padding i w)
  let Z := (pad ls A u c v (.marker i)).2.zip H
  let g := c+2
  intro z hz
  change z∈(List.range (Z.length/g)).map (fun j =>
    parentNode (seededF ω) i u v c (slice Z (j*g) ((j+1)*g))) at hz
  obtain ⟨j,hj,rfl⟩ := List.mem_map.mp hz
  simp only [List.mem_range] at hj
  have hspan : (j+1)*g≤ Z.length :=
    (Nat.mul_le_mul_right g hj).trans (Nat.div_mul_le_self _ _)
  apply lemma92WeightInvariant_parent_ok ω hk
  · simp only [slice,List.length_take,List.length_drop]
    dsimp [g] at *
    rw [Nat.add_mul,one_mul] at *
    omega
  · intro y hy
    have hz := List.mem_of_mem_drop (List.mem_of_mem_take hy)
    have hh : y.2∈H := by
      exact (List.of_mem_zip hz).2
    exact lemma92WeightInvariant_expanded_ok S _ i w h _ hh

theorem levels_accurate {σ m : ℕ} (ω : Seeds σ m) (hk : 1≤ kCnt σ m) (fuel i w d : ℕ)
    (P : List ParseTree) (AP : List Bool) (T : List ParseTree) (AT : List Bool) (RP RT sP sT : List ParseTree)
    (hp : ∀ z∈P, Accurate σ m d z) (ht : ∀ z∈T, Accurate σ m d z) :
    let B := buildFrom (seededF ω) fuel i w P AP T AT RP RT sP sT
    ∀ j< B.length, (∀ z∈(lvl B j).P, Accurate σ m (d+cost B j) z) ∧
      ∀ z∈(lvl B j).T, Accurate σ m (d+cost B j) z := by
  dsimp only
  induction fuel generalizing i w d P AP T AT RP RT sP sT with
  | zero =>
    intro j hj
    have hj' : j=0 := by simpa [buildFrom] using hj
    subst j
    simpa [buildFrom,lvl,lastLevel,cost_zero] using And.intro hp ht
  | succ f ih =>
    rw [buildFrom]
    dsimp only
    split_ifs with h1 h2
    · intro j hj
      have hj' : j=0 := by simpa using hj
      subst j
      simpa [lvl,lastLevel,cost_zero] using And.intro hp ht
    · intro j hj
      have hj' : j=0 := by simpa using hj
      subst j
      simpa [lvl,lastLevel,cost_zero] using And.intro hp ht
    · intro j hj
      cases j with
      | zero => simpa [cost_zero,lvl,List.getD] using And.intro hp ht
      | succ j =>
        simp only [List.length_cons,Nat.add_lt_add_iff_right] at hj
        have hh := ih _ _ _ _ _ _ _ _ _ _ _ (parents_ok ω hk d i w _ _ _ P AP hp)
          (parents_ok ω hk d i w _ _ _ T AT ht) j hj
        simpa only [cost_tail,← Nat.add_assoc,lvl,List.getD,List.getElem?_cons_succ] using hh

theorem initial_ok (σ m : ℕ) (P T : List ℕ) :
    (∀ z∈(.base Leaf.guard false :: P.map (fun a => ParseTree.base (.sym a) true)), Accurate σ m 0 z) ∧
    ∀ z∈T.map (fun a => ParseTree.base (.sym a) true), Accurate σ m 0 z := by
  have h (S : List ℕ) : ∀ z∈S.map (fun a => ParseTree.base (.sym a) true), Accurate σ m 0 z := by
    intro z hz
    obtain ⟨a,_,rfl⟩ := List.mem_map.mp hz
    exact lemma92WeightInvariant_base_ok ..
  refine ⟨?_,h T⟩
  intro z hz
  rcases List.mem_cons.mp hz with rfl|hz
  · exact lemma92WeightInvariant_base_ok ..
  · exact h P z hz

end ExactPatternStream.WeightProof
end

/- Stage.ReverseGeometry -/
section
namespace ExactPatternStream.SoundProof
open ExactPatternStream CompletenessProof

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

end ExactPatternStream.SoundProof
end

/- Stage.FirstAndErasure -/
section
namespace ExactPatternStream.SoundProof
open ExactPatternStream CompletenessProof ResidualProof

theorem erase_group (F : GroupHash) (S RP : List ParseTree) (C : List Bool) (i w c : ℕ) (u v : Label)
    (hne : u≠v) :
    let G:=padGroup F i w u c v S C
    erase (leavesOf (G.2.2.2.2.1 ++ (G.2.2.2.2.2.2++RP))) .hash=erase (leavesOf (S++RP)) .hash := by
  let Z:=payload S C i w u c v
  let r:=padRho (labels S) C u c v
  let H:=paddedNodes S C i w u c v
  have hz:= (payload_spec S C i w u c v hne).2.2
  change Z.map Prod.snd=H at hz
  have h0 : r 0=0 := by unfold r padRho; cases trigOcc (labels S) C u c v <;> simp [padShift]
  have he:=erased_prefix S r (rho_strict ..) h0 i w S.length le_rfl
  have hh : (expand S r (.padding i w)).length=r S.length := by simp [expand]
  rw [←hh,List.take_length,List.take_length] at he
  have hc:=covered_leaves F i u v c Z
  rw [hz] at hc
  dsimp only
  rw [leaves_append,leaves_append,←List.append_assoc]
  change erase ((leavesOf (chunks _ Z _)++leavesOf (tailNodes Z _))++leavesOf RP) .hash=_
  change leavesOf (chunks (parentNode F i u v c) Z (c+2))++leavesOf (tailNodes Z (c+2))=leavesOf H at hc
  rw [hc,leaves_append]
  change erase ((leavesOf (expand S r (.padding i w)))++leavesOf RP) .hash=_
  simpa only [erase,List.filter_append] using congrArg (· ++ erase (leavesOf RP) .hash) he

private theorem lemma92FirstAndErasure_fixed_before (r : ℕ→ℕ) (hr : StrictMono r) {k g : ℕ} (hf : r g=g) (hk : k≤ g) :
    r k=k := by
  have h:=hr.add_le_nat (g-k) k
  rw [Nat.sub_add_cancel hk,hf] at h
  have hlow : k≤ r k := hr.le_apply
  omega

theorem first_payload (F : GroupHash) (S : List ParseTree) (C : List Bool) (i w c : ℕ) (u v : Label)
    (hne : u≠v) (hg : c+2≤ S.length) (hf : padRho (labels S) C u c v (c+2)=c+2) :
    let G:=padGroup F i w u c v S C
    G.2.2.2.2.1.head?.map ParseTree.leaves=some (leavesOf (S.take (c+2))) := by
  let g:=c+2
  let Z:=payload S C i w u c v
  let H:=paddedNodes S C i w u c v
  let r:=padRho (labels S) C u c v
  change g≤ S.length at hg
  have hr : StrictMono r := rho_strict ..
  have hH : H.length=r S.length := by simp [H,paddedNodes,expand,r]
  have hz:= (payload_spec S C i w u c v hne).2.2
  change Z.map Prod.snd=H at hz
  change r g=g at hf
  have hmax := hr.monotone hg
  rw [hf,←hH] at hmax
  have hzg : g≤ Z.length := by simpa [←hz] using hmax
  have qpos : 0< Z.length/g := (Nat.le_div_iff_mul_le (show 0< g by dsimp [g]; omega)).mpr (by simpa using hzg)
  have inherit : H.take g=S.take g := by
    apply List.ext_getElem (by simp [Nat.min_eq_left hmax,Nat.min_eq_left hg])
    intro k hk _
    have hkg : k< g := (List.length_take_le ..).trans_lt' hk
    have hks : k< S.length := hkg.trans_le hg
    have hkh : k< H.length := hkg.trans_le hmax
    have e:=expand_eq S r (.padding i w) hr hks
    rw [lemma92FirstAndErasure_fixed_before r hr hf hkg.le] at e
    change H.getD k (.padding i w)=S.getD k (.padding i w) at e
    simpa [List.getD_eq_getElem?_getD,List.getElem?_eq_getElem hks,List.getElem?_eq_getElem hkh] using e
  have hmap : (Z.take g).map Prod.snd=S.take g := by rw [List.map_take,hz,inherit]
  change ((chunks (parentNode F i u v c) Z g).head?.map ParseTree.leaves)=_
  rw [List.head?_eq_getElem?,List.getElem?_eq_getElem (by simpa [chunks] using qpos),Option.map_some]
  simp only [chunks,List.getElem_map,List.getElem_range,Nat.zero_mul,Nat.zero_add,Nat.one_mul,
    slice,List.drop_zero,Nat.sub_zero,parent_leaves,hmap]
  rfl

private theorem lemma92FirstAndErasure_prior_cons (L : Level) (B : List Level) (j : ℕ) :
    priorTriggers (L::B) (j+1)=L.V'++priorTriggers B j := by
  simp [priorTriggers,List.range_succ_eq_map,List.flatMap_map,Function.comp_def,lvl,List.getD]

private theorem lemma92FirstAndErasure_now {S V RP RT : List ParseTree} {A : List Bool} (L : Level) (B : List Level)
    (hp : L.P=S) (ht : L.T=V) (ha : L.AP=A) (hrp : L.stackP=RP) (hrt : L.stackT=RT)
    {guard : List Leaf} (hguard : S.head?.map ParseTree.leaves=some guard) (hactive : A.getD 1 false=true) :
    History (L::B) 0 guard (erase (leavesOf (S++RP)) .hash) (erase (leavesOf (V++RT)) .hash) := by
  constructor
  · simpa [priorTriggers,lvl,List.getD,hp] using hguard
  · change erase (leavesOf (L.P++L.stackP)) .hash=_; rw [hp,hrp]
  · change erase (leavesOf (L.T++L.stackT)) .hash=_; rw [ht,hrt]
  · exact ha ▸ hactive

private theorem lemma92FirstAndErasure_all_history (F : GroupHash) (fuel i w : ℕ) (P T : List ParseTree) (A C : List Bool)
    (RP RT sP sT : List ParseTree) (guard : List Leaf) (hguard : P.head?.map ParseTree.leaves=some guard)
    (h0 : A.getD 0 false=false) (h1 : A.getD 1 false=true) :
    let B:=buildFrom F fuel i w P A T C RP RT sP sT
    ∀ j< B.length, History B j guard (erase (leavesOf (P++sP)) .hash) (erase (leavesOf (T++sT)) .hash) := by
  dsimp only
  induction fuel generalizing i w P T A C RP RT sP sT guard with
  | zero =>
    intro j hj; have : j=0 := by simpa [buildFrom] using hj
    subst j; exact lemma92FirstAndErasure_now _ _ rfl rfl rfl rfl rfl hguard h1
  | succ fuel ih =>
    rw [buildFrom]; dsimp only
    split_ifs with hl hs
    · intro j hj; have : j=0 := by simpa using hj
      subst j; exact lemma92FirstAndErasure_now _ _ rfl rfl rfl rfl rfl hguard h1
    · intro j hj; have : j=0 := by simpa using hj
      subst j; exact lemma92FirstAndErasure_now _ _ rfl rfl rfl rfl rfl hguard h1
    · obtain ⟨hne,hg,hfirst,hzero,hone⟩:=pattern_boundary F i w P A h0 h1 hl hs
      intro j hj; cases j with
      | zero => exact lemma92FirstAndErasure_now _ _ rfl rfl rfl rfl rfl hguard h1
      | succ j =>
        let u:=(labels P).getD 1 default
        let c:=runLength (labels P) u
        let v:=(labels P).getD (c+1) default
        let g:=c+2
        have e:=first_payload F P A i w c u v hne hg hfirst
        have head : leavesOf (P.take g)=guard++leavesOf (slice P 1 g) := by
          rw [prefix_split P 1 g (by dsimp [g]; omega),leaves_append]
          congr 1
          cases P with
          | nil => simp at hguard
          | cons p ps => simpa [leavesOf] using hguard
        rw [head] at e
        obtain ⟨hb,hp,ht,ha⟩:=ih _ _ _ _ _ _ _ _ _ _ _ e hzero hone j (Nat.lt_of_succ_lt_succ hj)
        refine ⟨?_,?_,?_,ha⟩
        · rw [lemma92FirstAndErasure_prior_cons,←List.append_assoc]; exact hb
        · exact hp.trans (erase_group F P sP A i w c u v hne)
        · exact ht.trans (erase_group F T sT C i w c u v hne)

theorem hierarchy_structure (F : GroupHash) (P T : List ℕ) (_hm : 1≤ P.length)
    (_hmn : P.length≤ T.length) (_hn : T.length≤2*P.length) :
    let B := build F P T
    ∀ i≤ topIndex B,
      let L := lvl B i
      L.P.head?.map ParseTree.leaves = some (Leaf.guard :: (List.range i).flatMap fun j => (lvl B j).V') ∧
        (erase L.Pbar Leaf.hash = (lvl B 0).Pbar ∧ erase L.Tbar Leaf.hash = (lvl B 0).Tbar) ∧
        (1< L.P.length → L.AP.getD 1 false=true) ∧
        ((∀ t∈L.P.drop 1, ∃ a, t.leaves.head?=some (Leaf.sym a)) ∧
          ∀ t∈L.T, ∃ a, t.leaves.head?=some (Leaf.sym a)) ∧
        (leavesOf L.stackP).length< L.w ∧ (leavesOf L.stackT).length< L.w := by
  dsimp only
  intro j hj
  let B:=build F P T
  let L:=lvl B j
  have hn : B≠[] := by apply buildFrom_ne_nil
  have hj' : j< B.length := by change j≤ B.length-1 at hj; have := List.length_pos_iff.mpr hn; omega
  have baseTxt (S : List ℕ) : leavesOf (S.map (fun a => ParseTree.base (.sym a) true))=S.map Leaf.sym := by
    induction S with
    | nil => rfl
    | cons x xs ih => simpa [leavesOf,ParseTree.leaves] using ih
  have clear (S : List ℕ) : erase (S.map Leaf.sym) .hash=S.map Leaf.sym := by
    induction S with
    | nil => rfl
    | cons x xs ih => simpa [erase] using ih
  have hbase : (lvl B 0).Pbar=Leaf.guard :: P.map Leaf.sym ∧ (lvl B 0).Tbar=T.map Leaf.sym := by
    unfold B build; rw [buildFrom]; dsimp only
    split_ifs <;> constructor <;>
      change leavesOf (_++[])=_ <;> simp only [List.append_nil] <;>
      first | apply baseTxt | exact congrArg (Leaf.guard :: ·) (baseTxt P)
  have hs:=lemma92FirstAndErasure_all_history F (P.length+2) 0 1 _ _ _ _ [] [] [] [] [Leaf.guard] rfl rfl (by simp [List.getD]) j hj'
  obtain ⟨hp,hpe,hte,ha⟩:=hs
  obtain ⟨headsP,headsT,_⟩:=reachable_heads F P T j hj
  obtain ⟨widthP,widthT⟩:=reachable_shape F P T j hj
  refine ⟨hp,⟨?_,?_⟩,(fun _ => ha),⟨?_,?_⟩,widthP.remainder,widthT.remainder⟩
  · refine hpe.trans (Eq.trans ?_ hbase.1.symm)
    simp only [List.append_nil]
    change erase (Leaf.guard::leavesOf (P.map (fun a => ParseTree.base (.sym a) true))) .hash=Leaf.guard :: P.map Leaf.sym
    rw [baseTxt]; simp [erase,show (P.map Leaf.sym).filter (·≠Leaf.hash)=P.map Leaf.sym from clear P]
  · refine hte.trans (Eq.trans ?_ hbase.2.symm)
    simp only [List.append_nil,baseTxt,clear]
  · intro t ht
    obtain ⟨k,hk,eqn⟩:=List.getElem_of_mem ht
    simp only [List.getElem_drop] at eqn
    exact eqn ▸ headsP (1+k) (by simp only [List.length_drop] at hk; omega) (by omega)
  · intro t ht
    obtain ⟨k,hk,eqn⟩:=List.getElem_of_mem ht
    exact eqn ▸ headsT k hk (Nat.zero_le _)

end ExactPatternStream.SoundProof
end

/- Stage.HeavyCover -/
section
namespace ExactPatternStream.SoundProof
open ExactPatternStream CompletenessProof

theorem raw_text_weight (F : GroupHash) (P T : List ℕ) (hm : 1≤ P.length) (hmn : P.length≤ T.length)
    (hn : T.length≤2*P.length) (j : ℕ) (hj : j≤ topIndex (build F P T)) :
    wt (lvl (build F P T) j).Tbar=T.length := by
  let B:=build F P T
  obtain ⟨_,⟨_,ht⟩,_,_,_,_⟩:=hierarchy_structure F P T hm hmn hn j hj
  have eqw (s : List Leaf) : wt (erase s .hash)=wt s := by
    induction s with
    | nil => rfl
    | cons a xs ih => cases a <;> simpa [erase,wt] using ih
  have h:=congrArg wt ht
  rw [eqw] at h
  apply h.trans
  have raw (S : List ℕ) : wt (leavesOf (S.map fun a => ParseTree.base (.sym a) true))=S.length := by
    induction S with
    | nil => rfl
    | cons x xs ih => simpa [leavesOf,wt,ParseTree.leaves] using ih
  unfold build; rw [buildFrom]; dsimp only
  split_ifs <;> change wt (leavesOf (List.map _ T++[]))=_ <;> rw [List.append_nil] <;> exact raw T

end ExactPatternStream.SoundProof
end

/- Stage.LevelDimensions -/
section
namespace ExactPatternStream.SoundProof
open ExactPatternStream CompletenessProof ResidualProof

private theorem lemma92LevelDimensions_positions (F : GroupHash) (fuel i w : ℕ) (P : List ParseTree) (AP : List Bool)
    (T : List ParseTree) (AT : List Bool) (RP RT sP sT : List ParseTree) :
    let B:=buildFrom F fuel i w P AP T AT RP RT sP sT
    ∀ j< B.length, (lvl B j).i=i+j ∧ j≤ fuel ∧ (lvl B j).P.length≤ P.length := by
  dsimp only
  induction fuel generalizing i w P AP T AT RP RT sP sT with
  | zero => intro j hj; have he : j=0 := by simpa [buildFrom] using hj
            subst j; exact ⟨rfl,le_rfl,le_rfl⟩
  | succ fuel ih =>
    rw [buildFrom]; dsimp only
    split_ifs with hl hs
    · intro j hj; have he : j=0 := by simpa using hj
      subst j; exact ⟨rfl,Nat.zero_le _,le_rfl⟩
    · intro j hj; have he : j=0 := by simpa using hj
      subst j; exact ⟨rfl,Nat.zero_le _,le_rfl⟩
    · intro j hj; cases j with
      | zero => exact ⟨rfl,Nat.zero_le _,le_rfl⟩
      | succ j =>
        obtain ⟨idn,lim,sz⟩:=ih _ _ _ _ _ _ _ _ _ _ j (Nat.lt_of_succ_lt_succ hj)
        have step:=parent_length F i w _ (runLength (labels P) ((labels P).getD 1 default)) _ P AP (trigger_parameters (labels P) hl hs).2.2
        exact ⟨idn.trans (by omega),by omega,sz.trans (by nlinarith)⟩

theorem dimensions (F : GroupHash) (P T : List ℕ) (i : ℕ) (hi : i≤ topIndex (build F P T)) :
    let B:=build F P T
    (lvl B i).i=i ∧ topIndex B≤ P.length+2 ∧ (lvl B i).P.length≤ P.length+1 := by
  let B:=build F P T
  have hn : B≠[] := by apply buildFrom_ne_nil
  have hh : topIndex B< B.length := by have:=List.length_pos_iff.mpr hn; unfold topIndex; omega
  have all:=lemma92LevelDimensions_positions F (P.length+2) 0 1 (.base Leaf.guard false :: P.map (fun a => ParseTree.base (.sym a) true))
    (false :: List.replicate (P.length+1) true) (T.map (fun a => ParseTree.base (.sym a) true))
    (List.replicate (T.length+1) true) [] [] [] []
  have now:=all i (hi.trans_lt hh)
  exact ⟨by simpa [build] using now.1,(all _ hh).2.1,by simpa [build] using now.2.2⟩

theorem level_width_bound {σ : ℕ} (P T : List (Fin σ)) (ω : Seeds σ P.length) (hm : 1≤ P.length)
    (j : ℕ) (hj : j≤ topIndex (seededBuild P T ω)) :
    (lvl (seededBuild P T ω) j).w≤2^bigL σ P.length := by
  let B:=seededBuild P T ω
  have bound (r : ℕ) (hr : r≤ topIndex B) : (lvl B r).w≤2^WeightProof.cost B r := by
    induction r with
    | zero =>
      rw [WeightProof.cost_zero,pow_zero]
      dsimp [B,seededBuild,build]; rw [buildFrom]; dsimp only
      split_ifs <;> exact le_rfl
    | succ r ih =>
      have adj:=adjacent (seededF ω) (rawStr P) (rawStr T) r (show r< topIndex B by omega)
      have wnext : (lvl B (r+1)).w=(lvl B r).w*(lvl B r).g :=(parent_facts _ _ _ adj).width
      rw [wnext,WeightProof.cost,Finset.sum_range_succ,pow_add]
      exact Nat.mul_le_mul (ih (by omega)) (Nat.le_pow_clog (by decide) _)
  exact (bound j hj).trans (Nat.pow_le_pow_right (by decide) (WeightProof.cost_bound P T ω hm hj))

end ExactPatternStream.SoundProof
end

/- Stage.PackedBudgetGroups -/
section
namespace ExactPatternStream.ImplementationProof
open ExactPatternStream SoundProof CompletenessProof ResidualProof WeightProof

private theorem lemma92PackedBudgetGroups_erase_weight (S : List Leaf) : wt (erase S .hash)=wt S := by
  induction S with
  | nil => rfl
  | cons a s ih => cases a <;> simpa [wt,erase,List.filter_cons] using ih

private theorem lemma92PackedBudgetGroups_forest_sum (S : List ParseTree) :
    (S.map (fun t => wt t.leaves)).sum = forestWeight S := by
  induction S with
  | nil => rfl
  | cons t ts ih =>
    change wt t.leaves + _ = wt (t.leaves ++ leavesOf ts)
    rw [wt_add]
    exact congrArg (wt t.leaves + ·) ih

private theorem lemma92PackedBudgetGroups_expanded_counter {σ m d : ℕ} (S : List ParseTree) (r : ℕ→ℕ) (i w : ℕ)
    (ha : ∀ t∈S, Accurate σ m d t) {t : ParseTree} (ht : t∈expand S r (.padding i w)) :
    IsCounter (kCnt σ m) (cntOf σ m t.label) ∧ val (cntOf σ m t.label) ≤ wt t.leaves := by
  obtain ⟨j,_,rfl⟩ := List.mem_map.mp ht
  split
  · rename_i a he
    have hl := List.mem_of_find?_eq_some he
    simp only [List.mem_range] at hl
    simp only [List.getD_eq_getElem?_getD,List.getElem?_eq_getElem hl,Option.getD_some]
    exact ⟨(ha _ (List.getElem_mem hl)).1,by exact_mod_cast (ha _ (List.getElem_mem hl)).2.1⟩
  · simp [ParseTree.label,ParseTree.leaves,cntOf,roundK,IsCounter,wt,val]

theorem payload_counter_domain {σ m d : ℕ} (S : List ParseTree) (A : List Bool)
    (i w c : ℕ) (u v : Label) (hne : u≠v) (ha : ∀ t∈S, Accurate σ m d t) (q : ℕ) :
    let Z := payload S A i w u c v
    let g := c+2
    let G := slice Z (q*g) ((q+1)*g)
    let zs := G.map (fun a => cntOf σ m a.2.label)
    (∀ z∈zs, IsCounter (kCnt σ m) z) ∧ (zs.map val).sum ≤ forestWeight S := by
  let Z := payload S A i w u c v
  let g := c+2
  let G := slice Z (q*g) ((q+1)*g)
  let H := paddedNodes S A i w u c v
  let r := padRho (labels S) A u c v
  have hmem {a : Bool×ParseTree} (ha' : a∈G) : a.2∈H :=
    (List.of_mem_zip (List.mem_of_mem_drop (List.mem_of_mem_take ha') : a∈Z)).2
  have hgood {a : Bool×ParseTree} (ha' : a∈G) := lemma92PackedBudgetGroups_expanded_counter S r i w ha (hmem ha')
  constructor
  · intro z hz
    obtain ⟨a,ha',rfl⟩ := List.mem_map.mp hz
    exact (hgood ha').1
  · have hh : H.length=r S.length := by simp [H,paddedNodes,expand,r]
    have h0 : r 0=0 := by unfold r padRho; cases trigOcc (labels S) A u c v <;> simp [padShift]
    have he := erased_prefix S r (rho_strict ..) h0 i w S.length le_rfl
    have hmass : forestWeight H=forestWeight S := by
      have e := congrArg wt he
      change wt (erase (leavesOf (H.take (r S.length))) .hash) =
        wt (erase (leavesOf (S.take S.length)) .hash) at e
      simpa [← hh,forestWeight,lemma92PackedBudgetGroups_erase_weight] using e
    have hz : Z.map Prod.snd=H := (payload_spec S A i w u c v hne).2.2
    have hslice : G.map Prod.snd= slice H (q*g) ((q+1)*g) := by
      simp [G,slice,← hz]
    have hle : forestWeight (G.map Prod.snd) ≤ forestWeight H := by
      rw [hslice,slice]
      let U := H.drop (q*g)
      have hsplit (X : List ParseTree) (b : ℕ) :
          forestWeight (X.take b)+forestWeight (X.drop b)=forestWeight X := by
        rw [←forest_append,List.take_append_drop]
      have h1 := hsplit H (q*g)
      have h2 := hsplit U ((q+1)*g-q*g)
      dsimp [U] at h2
      omega
    have compare (X : List (Bool×ParseTree))
        (bound : ∀ a∈X, val (cntOf σ m a.2.label) ≤ wt a.2.leaves) :
        (X.map (fun a => val (cntOf σ m a.2.label))).sum ≤
          (X.map (fun a => wt a.2.leaves)).sum := by
      induction X with
      | nil => rfl
      | cons a xs ih =>
        exact Nat.add_le_add (bound a (by simp)) (ih fun z hz => bound z (by simp [hz]))
    calc
      _ = (G.map (fun a => val (cntOf σ m a.2.label))).sum := by simp only [List.map_map,Function.comp_def] <;> rfl
      _ ≤ (G.map (fun a => wt a.2.leaves)).sum := compare G fun _ ha' => (hgood ha').2
      _ = forestWeight (G.map Prod.snd) := by simpa [List.map_map,Function.comp_def] using lemma92PackedBudgetGroups_forest_sum (G.map Prod.snd)
      _ ≤ _ := hle.trans hmass.le

end ExactPatternStream.ImplementationProof
end

/- Stage.PackedBudgetReachable -/
section
namespace ExactPatternStream.ImplementationProof
open ExactPatternStream SoundProof CompletenessProof ResidualProof WeightProof

private theorem lemma92PackedBudgetReachable_pattern_weight (F : GroupHash) (P T : List ℕ) (hm : 1≤ P.length)
    (hmn : P.length≤ T.length) (hn : T.length≤2*P.length) (j : ℕ) (hj : j≤ topIndex (build F P T)) :
    wt (lvl (build F P T) j).Pbar=P.length := by
  obtain ⟨_,⟨hp,_⟩,_,_,_,_⟩ := hierarchy_structure F P T hm hmn hn j hj
  have eqw (s : List Leaf) : wt (erase s .hash)=wt s := by
    induction s with
    | nil => rfl
    | cons a xs ih => cases a <;> simpa [erase,wt] using ih
  have h := congrArg wt hp
  rw [eqw] at h
  apply h.trans
  have raw (S : List ℕ) : wt (leavesOf (S.map fun a => ParseTree.base (.sym a) true))=S.length := by
    induction S with
    | nil => rfl
    | cons x xs ih => simpa [leavesOf,wt,ParseTree.leaves] using ih
  unfold build; rw [buildFrom]; dsimp only
  split_ifs <;> change wt (leavesOf ((ParseTree.base .guard false :: _)++[]))=_ <;>
    rw [List.append_nil] <;> simpa [leavesOf,ParseTree.leaves,wt] using raw P

theorem reachable_payload_domain {σ : ℕ} (P T : List (Fin σ)) (ω : Seeds σ P.length)
    (hm : 1≤ P.length) (hmn : P.length≤ T.length) (hn : T.length≤2*P.length)
    (j : ℕ) (hj : j< topIndex (seededBuild P T ω)) (q : ℕ) :
    let L := lvl (seededBuild P T ω) j
    ∀ (S : List ParseTree) (A : List Bool), (S=L.P ∧ A=L.AP) ∨ (S=L.T ∧ A=L.AT) →
      let zs := payloadCounterInputs σ P.length L S A q
      (∀ z∈zs, IsCounter (kCnt σ P.length) z) ∧ (zs.map val).sum≤ T.length := by
  let m := P.length
  let n := T.length
  let B := seededBuild P T ω
  have hσ : 1≤ σ := lt_of_le_of_lt (Nat.zero_le _) (P[0]'hm).isLt
  have hc : 0< Nat.clog 2 (m+σ) := Nat.clog_pos (by decide) (by dsimp [m]; omega)
  have hk : 1≤ kCnt σ m := Nat.clog_pos (by decide) (by dsimp [bigL]; omega)
  let L := lvl B j
  have hB : B≠[] := by apply buildFrom_ne_nil
  have hlast : topIndex B< B.length := by have := List.length_pos_iff.mpr hB; unfold topIndex; omega
  obtain ⟨hp,ht⟩ := initial_ok σ m (rawStr P) (rawStr T)
  have ha := levels_accurate ω hk ((rawStr P).length+2) 0 1 0 _
    (false :: List.replicate ((rawStr P).length+1) true) _
    (List.replicate ((rawStr T).length+1) true) [] [] [] [] hp ht j (hj.trans hlast)
  have hne : L.u≠L.v := (adjacent (seededF ω) (rawStr P) (rawStr T) j hj).distinct
  have hmn' : (rawStr P).length≤(rawStr T).length := by simpa [rawStr] using hmn
  have hm' : 1≤(rawStr P).length := by simpa [rawStr] using hm
  have hn' : (rawStr T).length≤2*(rawStr P).length := by simpa [rawStr] using hn
  have hmassP : forestWeight (L.P++L.stackP)=m := by
    simpa [L,B,m,seededBuild,rawStr,forestWeight,Level.Pbar] using
      lemma92PackedBudgetReachable_pattern_weight (seededF ω) (rawStr P) (rawStr T) hm' hmn' hn' j hj.le
  have hmassT : forestWeight (L.T++L.stackT)=n := by
    simpa [L,B,n,seededBuild,rawStr,forestWeight,Level.Tbar] using
      raw_text_weight (seededF ω) (rawStr P) (rawStr T) hm' hmn' hn' j hj.le
  rw [forest_append] at hmassP hmassT
  dsimp only
  intro S A hSA
  rcases hSA with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
  · obtain ⟨hz,hw⟩ := payload_counter_domain L.P L.AP L.i L.w L.c L.u L.v hne ha.1 q
    refine ⟨hz,hw.trans ?_⟩
    dsimp [m] at hmassP; omega
  · obtain ⟨hz,hw⟩ := payload_counter_domain L.T L.AT L.i L.w L.c L.u L.v hne ha.2 q
    refine ⟨hz,hw.trans ?_⟩
    change _ ≤ n; omega

end ExactPatternStream.ImplementationProof
end

/- Stage.ReachableCodes -/
section
namespace ExactPatternStream.SoundProof
open ExactPatternStream CompletenessProof ResidualProof

theorem expand_coded (σ m i w : ℕ) (S : List ParseTree) (ρ : ℕ→ℕ) (h : ∀ z∈S,Coded σ m i z.label) :
    ∀ z∈expand S ρ (.padding i w),Coded σ m i z.label := by
  intro z hz
  obtain ⟨j,_,rfl⟩:=List.mem_map.mp hz
  split
  · rename_i a he
    have ha:=List.mem_of_find?_eq_some he; simp only [List.mem_range] at ha
    simpa [List.getD_eq_getElem?_getD,List.getElem?_eq_getElem ha] using h _ (List.getElem_mem ha)
  · exact .marker i

private theorem lemma92ReachableCodes_parents_coded {σ m : ℕ} (ω : Seeds σ m) (i w c : ℕ) (u v : Label) (S : List ParseTree)
    (A : List Bool) (h : ∀ z∈S,Coded σ m i z.label) (d : ℕ)
    (sized : ∀ z∈(padGroup (seededF ω) i w u c v S A).2.2.2.2.1,
      WeightProof.Accurate σ m d z ∧ wt z.leaves≤2^bigL σ m) :
    ∀ z∈(padGroup (seededF ω) i w u c v S A).2.2.2.2.1,Coded σ m (i+1) z.label := by
  let H:=paddedNodes S A i w u c v
  let Z:=payload S A i w u c v
  let g:=c+2
  intro z hz
  obtain ⟨acc,small⟩:=sized z hz
  change z∈(List.range (Z.length/g)).map (fun j => parentNode (seededF ω) i u v c (slice Z (j*g) ((j+1)*g))) at hz
  obtain ⟨j,hj,rfl⟩:=List.mem_map.mp hz
  have span : (j+1)*g≤ Z.length := (Nat.mul_le_mul_right g (List.mem_range.mp hj)).trans (Nat.div_mul_le_self _ _)
  let G:=slice Z (j*g) ((j+1)*g)
  let X:=G.map (fun a => a.2.label)
  have len : X.length=g := by simp [X,G,slice,Nat.add_mul] at span ⊢; omega
  have legal : ∀ l∈X,Coded σ m i l := by
    intro l hl; obtain ⟨a,ha,rfl⟩:=List.mem_map.mp hl
    have ha' : a∈Z:=List.mem_of_mem_drop (List.mem_of_mem_take ha)
    exact expand_coded σ m i w S _ h _ (List.of_mem_zip ha').2
  have keylen : (keyOf σ m i X).length=g*levelBits σ m i := (key_width X legal).trans (by rw [len])
  let z:=sumK (kCnt σ m) (X.map (cntOf σ m))
  have hlower : val z≤ wt (parentNode (seededF ω) i u v c G).leaves := by exact_mod_cast acc.2.1
  have hf:=counter_fields (show IsCounter (kCnt σ m) z from acc.1) (hlower.trans small)
  exact Coded.node (HashProof.hash_width _ _ _ _ keylen) hf.1 hf.2

set_option maxHeartbeats 600000 in
theorem levels_coded {σ : ℕ} (P T : List (Fin σ)) (ω : Seeds σ P.length) (hm : 1≤ P.length)
    (j : ℕ) (hj : j≤ topIndex (seededBuild P T ω)) :
    let L:=lvl (seededBuild P T ω) j
    (∀ z∈L.P,Coded σ P.length j z.label) ∧ ∀ z∈L.T,Coded σ P.length j z.label := by
  let m:=P.length
  let B:=seededBuild P T ω
  have hs : 1≤ σ := lt_of_le_of_lt (Nat.zero_le _) (P[0]'hm).isLt
  have hc : 0< Nat.clog 2 (m+σ) := Nat.clog_pos (by decide) (by dsimp [m]; omega)
  have hk : 1≤ kCnt σ m := Nat.clog_pos (by decide) (by dsimp [bigL]; omega)
  have hB : B≠[] := by apply buildFrom_ne_nil
  have hlast : topIndex B< B.length := by have:=List.length_pos_iff.mpr hB; unfold topIndex; omega
  obtain ⟨hp,ht⟩:=WeightProof.initial_ok σ m (rawStr P) (rawStr T)
  have ha:=WeightProof.levels_accurate ω hk ((rawStr P).length+2) 0 1 0 _ (false :: List.replicate ((rawStr P).length+1) true)
    _ (List.replicate ((rawStr T).length+1) true) [] [] [] [] hp ht
  have accur (r : ℕ) (hr : r≤ topIndex B) :=
    ha r (hr.trans_lt hlast)
  have start (S : List (Fin σ)) : ∀ z∈(rawStr S).map (fun a => ParseTree.base (.sym a) true),Coded σ m 0 z.label := by
    intro z hz; obtain ⟨a,ha,rfl⟩:=List.mem_map.mp hz
    obtain ⟨b,_,rfl⟩:=List.mem_map.mp ha; exact .raw b.isLt
  induction j with
  | zero =>
    have hP : ∀ z∈ParseTree.base .guard false :: (rawStr P).map (fun a => ParseTree.base (.sym a) true),Coded σ m 0 z.label := by
      intro z hz; rcases List.mem_cons.mp hz with rfl|hz
      · exact .guard
      · exact start P _ hz
    unfold seededBuild build; rw [buildFrom]; dsimp only; split_ifs <;> exact ⟨hP,start T⟩
  | succ j ih =>
    let L:=lvl B j
    let D:=lvl B (j+1)
    have adj:=adjacent (seededF ω) (rawStr P) (rawStr T) j (show j< topIndex B from hj)
    have ind : L.i=j := (dimensions (seededF ω) (rawStr P) (rawStr T) j (Nat.le_of_lt hj)).1
    obtain ⟨pc,tc⟩:=ih (Nat.le_of_lt hj)
    have shape:=reachable_shape (seededF ω) (rawStr P) (rawStr T) (j+1) hj
    have width:=level_width_bound P T ω hm (j+1) hj
    have small (z : ParseTree) (hz : z.leaves.length=D.w) : wt z.leaves≤2^bigL σ m :=
      (List.length_filter_le _ _).trans (hz.le.trans width)
    have raw:=accur (j+1) hj
    change Adjacent (seededF ω) L D at adj
    change (∀ z∈L.P,Coded σ m j z.label) at pc
    change (∀ z∈L.T,Coded σ m j z.label) at tc
    have pnext:=adj.next.pat
    have tnext:=adj.next.txt
    change D.P=_ at pnext; change D.T=_ at tnext
    change (∀ z∈D.P,Coded σ m (j+1) z.label) ∧ ∀ z∈D.T,Coded σ m (j+1) z.label
    rw [←ind] at pc tc ⊢
    constructor
    · rw [pnext]; apply lemma92ReachableCodes_parents_coded ω L.i L.w L.c L.u L.v L.P L.AP pc (0+WeightProof.cost B (j+1))
      intro z hz; rw [←pnext] at hz; exact ⟨raw.1 z hz,small z (shape.1.width z hz)⟩
    · rw [tnext]; apply lemma92ReachableCodes_parents_coded ω L.i L.w L.c L.u L.v L.T L.AT tc (0+WeightProof.cost B (j+1))
      intro z hz; rw [←tnext] at hz; exact ⟨raw.2 z hz,small z (shape.2.width z hz)⟩

end ExactPatternStream.SoundProof
end

/- Stage.CallerRegisterBank -/
section
namespace ExactPatternStream.MachineProof
open DynBrooks

@[simp] theorem copyBank_length (src dst n : ℕ) : (copyBank src dst n).length=n := by
  induction n with
  | zero => rfl
  | succ n ih => simp [copyBank,ih]

end ExactPatternStream.MachineProof
end

/- Stage.CounterSlotWidth -/
section
namespace ExactPatternStream.CounterProof

theorem counter_slot_width_fit (k n m σ : ℕ) (hmn : m ≤ n) (hσ : σ ≤ n^k) :
    let w := (2*(64*(k+1)+33))*ell n
    slotBits (kCnt σ m) n + 1 ≤ w ∧ 2*n < 2^w := by
  let e := ell n
  let w := (2*(64*(k+1)+33))*e
  have ePos : 1 ≤ e := le_max_left _ _
  have nFit : n+1 ≤ 2^e :=
    (Nat.le_pow_clog (by decide : 1<2) _).trans
      (Nat.pow_le_pow_right (by decide) (le_max_right _ _))
  let b := (k+1)*e
  have nBound : n ≤ 2^b := by
    exact (Nat.le_of_succ_le nFit).trans
      (Nat.pow_le_pow_right (by decide) (Nat.le_mul_of_pos_left _ (Nat.succ_pos _)))
  have sBound : σ ≤ 2^b := by
    calc
      σ ≤ n^k := hσ
      _ ≤ (2^e)^k := Nat.pow_le_pow_left (Nat.le_of_succ_le nFit) _
      _ ≤ 2^b := by
        rw [←pow_mul,Nat.mul_comm e k]
        exact Nat.pow_le_pow_right (by decide) (Nat.mul_le_mul_right _ (Nat.le_succ _))
  have total : m+σ ≤ 2^(b+1) := by rw [pow_succ]; omega
  have big : bigL σ m ≤ 8*(b+1) := by
    unfold bigL
    exact Nat.mul_le_mul_left _ (Nat.clog_le_of_le_pow total)
  have prec : kCnt σ m ≤ 4*bigL σ m :=
    Nat.clog_le_of_le_pow (Nat.lt_pow_self (by decide : 1<2)).le
  have exponent : Nat.clog 2 (Nat.log 2 n+1) ≤ e :=
    Nat.clog_le_of_le_pow ((Nat.add_le_add_right (Nat.log_le_self 2 n) 1).trans nFit)
  have wf : w=128*b+66*e := by dsimp [w,b]; ring
  have extra : e+1 ≤ w := by omega
  change slotBits (kCnt σ m) n + 1 ≤ w ∧ 2*n < 2^w
  constructor
  · unfold slotBits
    omega
  · have nBelow : n < 2^e := nFit
    calc
      2*n < 2*2^e := Nat.mul_lt_mul_of_pos_left nBelow (by decide)
      _ = 2^(e+1) := by rw [pow_succ,Nat.mul_comm]
      _ ≤ 2^w := Nat.pow_le_pow_right (by decide) extra

end ExactPatternStream.CounterProof
end

/- Stage.StackRunImage -/
section
namespace ExactPatternStream.CounterProof
open DynBrooks MachineProof PackedRAM

theorem stepCells_subset_span {w base off last : ℕ} (order : off ≤ last) :
    stackStepCells base off w ⊆ stackSpan w base off last := by
  have h : off/w ≤ last/w := Nat.div_le_div_right order
  intro i hi
  simp only [stackStepCells,Finset.mem_union,Finset.mem_insert,Finset.mem_singleton] at hi
  simp only [stackSpan,Finset.mem_union,Finset.mem_Icc]
  rcases hi with lo | eq | eq
  · exact Or.inl lo
  · right; omega
  · right; omega

theorem stackSpan_suffix {w base off next last : ℕ} (order : off ≤ next) :
    stackSpan w base next last ⊆ stackSpan w base off last := by
  have h : off/w ≤ next/w := Nat.div_le_div_right order
  intro i hi
  simp only [stackSpan,Finset.mem_union,Finset.mem_Icc] at hi ⊢
  exact hi.imp_right fun h' => ⟨by omega,h'.2⟩

theorem same_stack_parameters {w k base off next width n m a b : ℕ} {c d : Config w}
    (x : StackRegs w k base off width n a c) (y : StackRegs w k base next width m b d) :
    ∀ i ∈ ({23,25,26,27,28} : Finset ℕ), d.mem i = c.mem i := by
  intro i hi
  simp only [Finset.mem_insert,Finset.mem_singleton] at hi
  rcases hi with rfl|rfl|rfl|rfl|rfl <;> apply BitVec.eq_of_toNat_eq
  · exact y.radix.trans x.radix.symm
  · exact y.wordSaved.trans x.wordSaved.symm
  · exact y.baseSaved.trans x.baseSaved.symm
  · exact y.widthSaved.trans x.widthSaved.symm
  · exact y.precision.trans x.precision.symm

theorem prepend_cleared_slot {w ret base off width last : ℕ} {c a d : Config w}
    {digits : List ℕ} (order : off + width ≤ last)
    (inp : a.input = c.input) (out : a.output = c.output) (coin : a.coinPos = c.coinPos)
    (bits : ∀ j, readBit a.mem base j =
      if off ≤ j ∧ j < off+width then false else readBit c.mem base j)
    (writes : a.written ⊆ c.written ∪ stackStepCells base off w)
    (same : ∀ i ∈ ({23,25,26,27,28} : Finset ℕ), a.mem i = c.mem i)
    (tail : StackRunImage a d ret base (off+width) width last digits) :
    StackRunImage c d ret base off width last (0::digits) := by
  refine ⟨tail.pc,tail.input.trans inp,tail.output.trans out,tail.coin.trans coin,
    ⟨?_,tail.image⟩,?_,?_,fun i h => (tail.saved i h).trans (same i h)⟩
  · intro j hj
    rw [tail.outside _ (Or.inl (by omega)),bits,if_pos (by omega)]
    simp
  · intro j hj
    rw [tail.outside j (by omega), bits,if_neg (by omega)]
  · apply tail.writes.trans
    apply Finset.union_subset
    · exact writes.trans (Finset.union_subset_union_right (stepCells_subset_span (by omega)))
    · exact (stackSpan_suffix (Nat.le_add_right _ _)).trans Finset.subset_union_right

end ExactPatternStream.CounterProof
end

/- Stage.StackNonrootPrefix -/
section
namespace ExactPatternStream.CounterProof
open DynBrooks MachineProof PackedRAM

theorem stackPrefixCells_subset : stackPrefixCells ⊆ Finset.range 21 := by decide

theorem counter_stack_nonroot_prefix {Q : Program} {w entry ret remain base off width digit : ℕ}
    (code : CounterStackAt Q entry ret) (ω : ℕ → BitVec w) (c : Config w)
    (loc : c.pc = entry) (hw : 0 < w)
    (left : (c.mem 29).toNat = remain) (bound : 2 * remain < 2 ^ w) (nonroot : remain ≠ 0)
    (rest : List ℕ) (image : SlotsAt c.mem base off width (digit :: rest))
    (fit : digit < 2 ^ width) (sign : width + 1 ≤ w)
    (offsetAt : (c.mem 1).toNat = off) (wordAt : (c.mem 2).toNat = w)
    (baseAt : (c.mem 3).toNat = base) (widthAt : (c.mem 4).toNat = width)
    (safe : 28 ≤ base) (cap : base + off / w + 1 < 2 ^ w) :
    let d := run Q ω c 24
    d.pc = (if digit = 0 then entry + 85 else entry + 24) ∧
    d.input = c.input ∧ d.output = c.output ∧ d.coinPos = c.coinPos ∧
    (d.mem 20).toNat = digit ∧ d.mem 5 = c.mem 28 ∧ d.mem 8 = 1 ∧
    (∀ i ∉ stackPrefixCells, d.mem i = c.mem i) ∧
    (∀ j, readBit d.mem base j = readBit c.mem base j) ∧
    d.written ⊆ c.written ∪ stackPrefixCells := by
  have sites := counter_stack_sites code
  let a := run Q ω c 3
  obtain ⟨pcA,inA,outA,coinA,keepA,writesA⟩ := inline_slot_root sites.root ω c loc hw left bound
  have aLoc : a.pc = entry + 3 := by simpa [a,nonroot] using pcA
  have heapA (j : ℕ) : readBit a.mem base j = readBit c.mem base j := by
    have ge : 28 ≤ base+j/w := safe.trans (Nat.le_add_right _ _)
    unfold readBit
    rw [show a.mem (base+j/w)=c.mem (base+j/w) from keepA _ (by
      simp only [Finset.mem_insert,Finset.mem_singleton,not_or]
      exact ⟨((by decide : 8 < 28).trans_le ge).ne.symm, ((by decide : 14 < 28).trans_le ge).ne.symm⟩)]
  obtain ⟨pcB,inB,outB,coinB,digitB,precB,oneB,keepB,writesB⟩ :=
    inline_load_counter_slot sites.load sites.dispatch ω a aLoc rest
      (slots_same _ image (fun j _ => heapA j)) fit sign
      (by rw [show a.mem 1 = c.mem 1 from keepA 1 (by decide)]; exact offsetAt)
      (by rw [show a.mem 2 = c.mem 2 from keepA 2 (by decide)]; exact wordAt)
      (by rw [show a.mem 3 = c.mem 3 from keepA 3 (by decide)]; exact baseAt)
      (by rw [show a.mem 4 = c.mem 4 from keepA 4 (by decide)]; exact widthAt) safe cap
  have keeps (i : ℕ) (outside : i ∉ stackPrefixCells) : (run Q ω a 21).mem i = c.mem i :=
    (keepB i (fun h => outside (Finset.mem_union_right _ h))).trans
      (keepA i (fun h => outside (Finset.mem_union_left _ h)))
  change _ ∧ _
  rw [show 24=3+21 by decide,run_add]
  refine ⟨pcB,inB.trans inA,outB.trans outA,coinB.trans coinA,digitB,
    precB.trans (keepA 28 (by decide)),oneB,keeps,?_,?_⟩
  · intro j
    unfold readBit
    exact congrArg (fun v : BitVec w => v.getLsbD (j%w)) (keeps _ (by
      intro h
      exact (Nat.not_lt_of_ge ((by decide : 21 ≤ 28).trans (safe.trans (Nat.le_add_right _ _))))
        (Finset.mem_range.mp (stackPrefixCells_subset h))))
  · exact (writesB 21 le_rfl).trans (by
      simpa [stackPrefixCells, Finset.union_assoc] using
        Finset.union_subset_union (writesA 3 le_rfl) (Finset.Subset.refl loadSlotCells))

end ExactPatternStream.CounterProof
end

/- Stage.StackOccupiedBranch -/
section
namespace ExactPatternStream.CounterProof
open DynBrooks MachineProof PackedRAM HashProof

private theorem lemma92StackOccupiedBranch_occupied_cells_small {base off w : ℕ} :
    occupiedSlotCells base off w ⊆ Finset.range 23 ∪ {base+off/w,base+off/w+1} := by
  apply Finset.union_subset
  · exact (show counterCarryCells ∪ regCells clearCarryOps ⊆ Finset.range 23 by decide).trans
      Finset.subset_union_left
  · apply Finset.union_subset_union
    · decide
    · exact Finset.Subset.refl _

theorem stack_occupied_branch {Q : Program} {w entry ret k N base off width remain left carry : ℕ}
    (code : CounterStackAt Q entry ret) (ω : ℕ → BitVec w) (c : Config w)
    (pc : c.pc=entry) (regs : StackRegs w k base off width (remain+1) carry c)
    (rest : List ℕ) (image : SlotsAt c.mem base off width (left::rest))
    (hl : 0 < left) (hr : 0 < carry) (digitFit : left < 2^width)
    (slotWidth : slotBits k N ≤ width) (sign : width+1 ≤ w) (safe : 30 ≤ base)
    (bound : 2*(remain+1) < 2^w) (cap : base+off/w+1 < 2^w)
    (nextFit : off+width < 2^w) (kFit : k+1 < 2^w) (nFit : N < 2^w)
    (sum : slotWeight k left+slotWeight k carry ≤ N) :
    ∃ t, let d := run Q ω c t
      d.pc=entry ∧ StackRegs w k base (off+width) width remain (mergeDigit k N left carry) d ∧
      d.input=c.input ∧ d.output=c.output ∧ d.coinPos=c.coinPos ∧
      (∀ j,readBit d.mem base j=if off ≤ j ∧ j < off+width then false else readBit c.mem base j) ∧
      d.written ⊆ c.written ∪ stackStepCells base off w := by
  have sites := counter_stack_sites code
  have hw : 0 < w := by omega
  obtain ⟨ap,ai,ao,ac,al,ak,au,akeep,abits,aw⟩ :=
    counter_stack_nonroot_prefix code ω c pc hw regs.remaining bound (by omega)
      rest image digitFit sign regs.offsetAt regs.wordAt regs.baseAt regs.widthAt (by omega) cap
  let a := run Q ω c 24
  have locA : a.pc=entry+24 := by simpa [a,hl.ne'] using ap
  have sameA {i : ℕ} (hi : 21 ≤ i) : (a.mem i).toNat=(c.mem i).toNat := by
    apply congrArg BitVec.toNat (akeep i _)
    exact fun h => (Nat.not_lt_of_ge hi) (Finset.mem_range.mp (stackPrefixCells_subset h))
  have layout := merge_digit_layout k N left carry sum
  have mergedFit : mergeDigit k N left carry < 2^w :=
    (merge_digit_valid k N left carry sum).2.1.trans_le
      (Nat.pow_le_pow_right (by decide) (by omega))
  have fit : let z := roundK k (val (decodeDigit k left)+val (decodeDigit k carry))
      1+(z.1+2^(k+1)*z.2) < 2^w := by
    rw [layout] at mergedFit
    exact mergedFit
  obtain ⟨t,bp,bval,bi,bo,bc,bbits,bkeep,bw⟩ := inline_occupied_counter_slot
    sites.carry sites.clear sites.store ω a locA k N left carry base off width hl hr
    al ((sameA (by decide)).trans regs.carryAt) ((sameA (by decide)).trans regs.radix)
    ((congrArg BitVec.toNat au).trans (BitVec.toNat_one hw))
    ((congrArg BitVec.toNat ak).trans regs.precision)
    kFit nFit sum fit hw (by omega)
    ((sameA (by decide)).trans regs.cursor) ((sameA (by decide)).trans regs.wordSaved)
    ((sameA (by decide)).trans regs.baseSaved) ((sameA (by decide)).trans regs.widthSaved)
    (by omega) cap
  let b := run Q ω a t
  have sameB {i : ℕ} (lo : 23 ≤ i) (hi : i < 30) : (b.mem i).toNat=(c.mem i).toNat := by
    apply Eq.trans _ (sameA (by omega))
    apply congrArg BitVec.toNat (bkeep i _)
    intro h
    have v := lemma92StackOccupiedBranch_occupied_cells_small h
    simp only [Finset.mem_union,Finset.mem_range,Finset.mem_insert,Finset.mem_singleton] at v
    have above : i < base+off/w := hi.trans_le (safe.trans (Nat.le_add_right _ _))
    exact v.elim (Nat.not_lt_of_ge lo) (fun e => e.elim above.ne (above.trans (Nat.lt_succ_self _)).ne)
  obtain ⟨dp,di,dout,dc,dpos,drem,d1,d2,d3,d4,dkeep,dw⟩ :=
    inline_slot_advance sites.advance ω b bp hw ((sameB (by decide) (by decide)).trans regs.cursor)
      ((sameB (by decide) (by decide)).trans regs.widthSaved)
      ((sameB (by decide) (by decide)).trans regs.remaining) nextFit
  let d := run Q ω b 8
  have after {i : ℕ} (keep : i ∉ regCells slotAdvanceOps) : (d.mem i).toNat=(b.mem i).toNat :=
    congrArg BitVec.toNat (dkeep i keep)
  have reg : StackRegs w k base (off+width) width remain (mergeDigit k N left carry) d := by
    refine ⟨(congrArg BitVec.toNat d1).trans dpos,?_,?_,?_,?_,?_,dpos,?_,?_,?_,?_,drem⟩
    · exact (congrArg BitVec.toNat d2).trans ((sameB (by decide) (by decide)).trans regs.wordSaved)
    · exact (congrArg BitVec.toNat d3).trans ((sameB (by decide) (by decide)).trans regs.baseSaved)
    · exact (congrArg BitVec.toNat d4).trans ((sameB (by decide) (by decide)).trans regs.widthSaved)
    · exact (after (by decide)).trans (bval.trans layout.symm)
    · exact (after (by decide)).trans ((sameB (by decide) (by decide)).trans regs.radix)
    · exact (after (by decide)).trans ((sameB (by decide) (by decide)).trans regs.wordSaved)
    · exact (after (by decide)).trans ((sameB (by decide) (by decide)).trans regs.baseSaved)
    · exact (after (by decide)).trans ((sameB (by decide) (by decide)).trans regs.widthSaved)
    · exact (after (by decide)).trans ((sameB (by decide) (by decide)).trans regs.precision)
  have joined : run Q ω c (24+t+8)=d := by rw [run_add,run_add]
  refine ⟨24+t+8,?_⟩
  dsimp only
  rw [joined]
  refine ⟨dp,reg,di.trans (bi.trans ai),dout.trans (bo.trans ao),dc.trans (bc.trans ac),?_,?_⟩
  · intro j
    have address : base+j/w ∉ regCells slotAdvanceOps := by
      have below : regCells slotAdvanceOps ⊆ Finset.range 30 := by decide
      intro h
      exact Nat.not_lt_of_ge (safe.trans (Nat.le_add_right _ _)) (Finset.mem_range.mp (below h))
    have eqn : readBit d.mem base j=readBit b.mem base j := by
      unfold readBit
      rw [dkeep _ address]
    rw [eqn,bbits,abits]
  · have allA : stackPrefixCells ⊆ stackStepCells base off w :=
      (by decide : stackPrefixCells ⊆ Finset.range 30).trans Finset.subset_union_left
    have allB : occupiedSlotCells base off w ⊆ stackStepCells base off w :=
      lemma92StackOccupiedBranch_occupied_cells_small.trans (Finset.union_subset_union (by decide) (Finset.Subset.refl _))
    have allD : regCells slotAdvanceOps ⊆ stackStepCells base off w :=
      (by decide : regCells slotAdvanceOps ⊆ Finset.range 30).trans Finset.subset_union_left
    have usedA := aw.trans (Finset.union_subset_union (Finset.Subset.refl _) allA)
    have usedB := (bw t le_rfl).trans (Finset.union_subset usedA (allB.trans Finset.subset_union_right))
    exact (dw 8 le_rfl).trans (Finset.union_subset usedB (allD.trans Finset.subset_union_right))

end ExactPatternStream.CounterProof
end

/- Stage.StackReturnBranch -/
section
namespace ExactPatternStream.CounterProof
open DynBrooks MachineProof PackedRAM HashProof

theorem stackReturnCells_subset_range (base off w : ℕ) :
    stackReturnCells base off w ⊆ Finset.range 30 ∪ {base+off/w,base+off/w+1} := by
  have regs : stackPrefixCells ⊆ Finset.range 30 := by decide
  exact Finset.union_subset (regs.trans Finset.subset_union_left)
    (Finset.union_subset_union (Finset.range_mono (by decide : 16≤30)) (Finset.Subset.refl _))

private theorem lemma92StackReturnBranch_finish_return {Q : Program} {w entry ret s base off width : ℕ}
    (sites : CounterStackSites Q entry ret) (ω : ℕ → BitVec w) (c : Config w)
    (hw : 0 < w) (hq : width ≤ w) (safe : 28 ≤ base) (cap : base+off/w+1 < 2^w)
    (index : (c.mem 1).toNat=off) (word : (c.mem 2).toNat=w)
    (area : (c.mem 3).toNat=base) (field : (c.mem 4).toNat=width)
    (prefixRun : let a := run Q ω c s
      a.pc=entry+85 ∧ a.input=c.input ∧ a.output=c.output ∧ a.coinPos=c.coinPos ∧
      (∀ i∉stackPrefixCells,a.mem i=c.mem i) ∧ a.written⊆c.written∪stackPrefixCells) :
    StackReturnFacts c (run Q ω c (s+28)) ret base off width := by
  let a := run Q ω c s
  obtain ⟨loc,inp,out,coin,keep,used⟩ := prefixRun
  obtain ⟨locB,inpB,outB,coinB,bitsB,keepB,usedB⟩ :=
    inline_vacant_counter_slot sites.vacant sites.vacantStore ω a loc hw hq
      (by rw [show a.mem 1 = c.mem 1 from keep 1 (by decide)]; exact index)
      (by rw [show a.mem 2 = c.mem 2 from keep 2 (by decide)]; exact word)
      (by rw [show a.mem 3 = c.mem 3 from keep 3 (by decide)]; exact area)
      (by rw [show a.mem 4 = c.mem 4 from keep 4 (by decide)]; exact field) safe cap
  let b := run Q ω a 27
  have locB' : b.pc=entry+112 := locB
  have jump : step Q ω b = {b with pc := ret} := by rw [step,locB',sites.leave]
  have final : run Q ω c (s+28)={b with pc:=ret} := by
    rw [run_add]
    change run Q ω a (27+1)=_
    rw [run_succ]
    exact jump
  rw [final]
  refine ⟨rfl,inpB.trans inp,outB.trans out,coinB.trans coin,?_,?_,?_⟩
  · intro j
    have below : stackPrefixCells ⊆ Finset.range 28 := by decide
    have away : base+j/w ∉ stackPrefixCells := by
      intro h
      exact (Nat.not_lt_of_ge (safe.trans (Nat.le_add_right _ _))) (Finset.mem_range.mp (below h))
    have heap : readBit a.mem base j=readBit c.mem base j := by
      unfold readBit
      rw [show a.mem (base+j/w)=c.mem (base+j/w) from keep _ away]
    change readBit b.mem base j=_
    rw [bitsB,heap,show a.mem 21 = c.mem 21 from keep 21 (by decide)] <;> rfl
  · intro i hi
    exact (keepB i (fun h=> hi (Finset.mem_union_right _ h))).trans
      (keep i (fun h=> hi (Finset.mem_union_left _ h)))
  · have h := (usedB 27 le_rfl).trans (Finset.union_subset_union used (Finset.Subset.refl _))
    simpa only [stackReturnCells,←Finset.union_assoc] using h

theorem stack_root_return {Q : Program} {w entry ret base off width : ℕ}
    (code : CounterStackAt Q entry ret) (ω : ℕ → BitVec w) (c : Config w) (pc : c.pc=entry)
    (root : (c.mem 29).toNat=0) (hw : 0 < w) (hq : width ≤ w)
    (safe : 28 ≤ base) (cap : base+off/w+1 < 2^w)
    (index : (c.mem 1).toNat=off) (word : (c.mem 2).toNat=w)
    (area : (c.mem 3).toNat=base) (field : (c.mem 4).toNat=width) :
    StackReturnFacts c (run Q ω c 31) ret base off width := by
  have sites := counter_stack_sites code
  apply lemma92StackReturnBranch_finish_return (s:=3) sites ω c hw hq safe cap index word area field
  obtain ⟨loc,inp,out,coin,keep,used⟩ :=
    inline_slot_root sites.root ω c pc hw root (by simpa using Nat.two_pow_pos w)
  exact ⟨by simpa using loc,inp,out,coin,
    fun i hi=> keep i (fun h=> hi (Finset.mem_union_left _ h)),
    (used 3 le_rfl).trans (Finset.union_subset_union_right Finset.subset_union_left)⟩

theorem stack_vacant_return {Q : Program} {w entry ret base off width remain : ℕ}
    (code : CounterStackAt Q entry ret) (ω : ℕ → BitVec w) (c : Config w) (pc : c.pc=entry)
    (left : (c.mem 29).toNat=remain+1) (bound : 2*(remain+1) < 2^w)
    (rest : List ℕ) (image : SlotsAt c.mem base off width (0::rest))
    (sign : width+1 ≤ w) (safe : 28 ≤ base) (cap : base+off/w+1 < 2^w)
    (index : (c.mem 1).toNat=off) (word : (c.mem 2).toNat=w)
    (area : (c.mem 3).toNat=base) (field : (c.mem 4).toNat=width) :
    StackReturnFacts c (run Q ω c 52) ret base off width := by
  have sites := counter_stack_sites code
  have hw : 0 < w := by omega
  apply lemma92StackReturnBranch_finish_return (s:=24) sites ω c hw (by omega) safe cap index word area field
  obtain ⟨loc,inp,out,coin,_,_,_,keep,_,used⟩ :=
    counter_stack_nonroot_prefix code ω c pc hw left bound (Nat.succ_ne_zero _) rest image
      (Nat.two_pow_pos _) sign index word area field safe cap
  exact ⟨by simpa using loc,inp,out,coin,keep,used⟩

end ExactPatternStream.CounterProof
end

/- Stage.ConcreteCounterStack -/
section
namespace ExactPatternStream.CounterProof
open DynBrooks MachineProof PackedRAM HashProof

private theorem lemma92ConcreteCounterStack_finish_slot_image {w ret base off width last old carry : ℕ}
    {c d : Config w} (tail : List ℕ) (order : off ≤ last) (safe : 30 ≤ base)
    (carryAt : (c.mem 21).toNat = carry)
    (image : SlotsAt c.mem base off width (old::tail))
    (h : StackReturnFacts c d ret base off width) :
    StackRunImage c d ret base off width last (carry::tail) := by
  have bits := h.bits
  rw [carryAt] at bits
  refine ⟨h.pc,h.input,h.output,h.coin,slots_head_write tail image bits,?_,?_,?_⟩
  · intro j hj
    rw [bits,if_neg (by omega)]
  · apply h.writes.trans
    apply Finset.union_subset_union_right
    apply Finset.Subset.trans _ (stepCells_subset_span order)
    exact stackReturnCells_subset_range ..
  · intro i hi
    apply h.frame
    have low : stackPrefixCells ⊆ Finset.range 21 := by decide
    have below : i < base+off/w := by
      have h₁ : i < 30 := Finset.mem_range.mp
        ((by decide : ({23,25,26,27,28} : Finset ℕ) ⊆ Finset.range 30) hi)
      exact h₁.trans_le (safe.trans (Nat.le_add_right _ _))
    have above : 21 ≤ i := by
      simp only [Finset.mem_insert,Finset.mem_singleton] at hi
      omega
    intro used
    simp only [stackReturnCells,putFieldCells,Finset.mem_union,Finset.mem_range,
      Finset.mem_insert,Finset.mem_singleton] at used
    rcases used with p | small | eq | eq
    · exact (Nat.not_lt_of_ge above) (Finset.mem_range.mp (low p))
    all_goals omega

theorem concrete_stack_push {Q : Program} {w entry ret k N base width : ℕ}
    (code : CounterStackAt Q entry ret) (ω : ℕ → BitVec w)
    (slotWidth : slotBits k N ≤ width) (sign : width+1 ≤ w) (safe : 30 ≤ base)
    (kFit : k+1 < 2^w) (nFit : N < 2^w)
    (xs : List ℕ) (root carry off : ℕ) (c : Config w)
    (pc : c.pc=entry) (regs : StackRegs w k base off width xs.length carry c)
    (image : SlotsAt c.mem base off width (xs++[root]))
    (digitsFit : ∀ x ∈ xs, x < 2^width) (carryPos : 0 < carry)
    (budget : slotMass k xs + slotWeight k root + slotWeight k carry ≤ N)
    (countFit : 2*xs.length < 2^w)
    (cursorFit : off+xs.length*width < 2^w)
    (heapFit : base+(off+xs.length*width)/w+1 < 2^w) :
    ∃ t, let d := run Q ω c t
      let result := pushSlots k N xs root carry
      StackRunImage c d ret base off width (off+xs.length*width) (result.1++[result.2]) ∧
        ∀ s ≤ t, (run Q ω c s).written ⊆ c.written ∪ stackSpan w base off (off+xs.length*width) := by
  suffices ex : ∃ t, let result := pushSlots k N xs root carry
      StackRunImage c (run Q ω c t) ret base off width (off+xs.length*width)
        (result.1++[result.2]) by
    obtain ⟨t,h⟩ := ex
    exact ⟨t,h,fun _ hs => (run_written_mono Q ω c hs).trans h.writes⟩
  induction xs generalizing off carry c with
  | nil =>
    simp only [List.length_nil,zero_mul,Nat.add_zero] at heapFit ⊢
    have h := stack_root_return code ω c pc regs.remaining (by omega) (by omega)
      (by omega) heapFit regs.offsetAt regs.wordAt regs.baseAt regs.widthAt
    exact ⟨31,lemma92ConcreteCounterStack_finish_slot_image [] le_rfl safe regs.carryAt image h⟩
  | cons left tail ih =>
    let last := off + (left::tail).length * width
    have eqLast : last = (off+width)+tail.length*width := by
      simp [last,Nat.succ_mul,Nat.add_assoc,Nat.add_comm,Nat.add_left_comm]
    have order : off+width ≤ last := by rw [eqLast]; omega
    have cap : base+off/w+1 < 2^w := by
      have h : off/w ≤ last/w := Nat.div_le_div_right (by omega)
      change base+last/w+1 < 2^w at heapFit
      omega
    by_cases zero : left=0
    · subst left
      have h := stack_vacant_return code ω c pc regs.remaining countFit (tail++[root])
        image sign (by omega) cap regs.offsetAt regs.wordAt regs.baseAt regs.widthAt
      refine ⟨52,?_⟩
      simpa [pushSlots,last] using
        (lemma92ConcreteCounterStack_finish_slot_image (tail++[root]) (show off ≤ last by omega) safe regs.carryAt image h)
    · obtain ⟨localBudget,tailBudget,pos,_⟩ :=
        slot_carry_budget k N left carry tail (slotWeight k root) budget
      change last < 2^w at cursorFit
      obtain ⟨t,loc,regs',inp,out,coin,bits,writes⟩ :=
        stack_occupied_branch code ω c pc regs (tail++[root]) image (Nat.pos_of_ne_zero zero)
          carryPos (digitsFit left List.mem_cons_self) slotWidth sign safe countFit cap
          (by omega) kFit nFit localBudget
      let a := run Q ω c t
      have cleared : SlotsAt a.mem base off width (0::(tail++[root])) := by
        apply slots_head_write (tail++[root]) (old:=left) image
        simpa using bits
      have cursor' : off+width+tail.length*width < 2^w := eqLast ▸ cursorFit
      change base+last/w+1 < 2^w at heapFit
      obtain ⟨s,done⟩ := ih (mergeDigit k N left carry) (off+width) a loc regs'
        cleared.2 (fun x hx=> digitsFit x (List.mem_cons_of_mem _ hx)) pos tailBudget
        (by simp only [List.length_cons] at countFit; omega) cursor' (eqLast ▸ heapFit)
      refine ⟨t+s,?_⟩
      rw [run_add]
      simp only [pushSlots,if_neg zero,List.cons_append]
      apply prepend_cleared_slot order inp out coin bits writes (same_stack_parameters regs regs')
      rwa [eqLast]

end ExactPatternStream.CounterProof
end

/- Stage.CounterStackCallerFrame -/
section
namespace ExactPatternStream.CounterProof
open DynBrooks MachineProof PackedRAM

theorem concrete_stack_push_framed {Q : Program} {w entry ret k N base width : ℕ}
    (code : CounterStackAt Q entry ret) (ω : ℕ → BitVec w)
    (slotWidth : slotBits k N ≤ width) (sign : width+1 ≤ w) (safe : 30 ≤ base)
    (kFit : k+1 < 2^w) (nFit : N < 2^w)
    (xs : List ℕ) (root carry off : ℕ) (c : Config w)
    (pc : c.pc=entry) (regs : StackRegs w k base off width xs.length carry c)
    (image : SlotsAt c.mem base off width (xs++[root]))
    (digitsFit : ∀ x ∈ xs, x < 2^width) (carryPos : 0 < carry)
    (budget : slotMass k xs + slotWeight k root + slotWeight k carry ≤ N)
    (countFit : 2*xs.length < 2^w)
    (cursorFit : off+xs.length*width < 2^w)
    (heapFit : base+(off+xs.length*width)/w+1 < 2^w) :
    ∃ t, let last := off+xs.length*width
      let result := pushSlots k N xs root carry
      StackRunImage c (run Q ω c t) ret base off width last (result.1++[result.2]) ∧
      ∀ s ≤ t, let d := run Q ω c s
        d.written ⊆ c.written ∪ stackSpan w base off last ∧
        ∀ i ∉ stackSpan w base off last, d.mem i = c.mem i := by
  let z : Config w := {c with written := ∅}
  have zg : StackRegs w k base off width xs.length carry z := by
    obtain ⟨h1,h2,h3,h4,h5,h6,h7,h8,h9,h10,h11,h12⟩ := regs
    exact ⟨h1,h2,h3,h4,h5,h6,h7,h8,h9,h10,h11,h12⟩
  obtain ⟨t,res,charge⟩ := concrete_stack_push code ω slotWidth sign safe kFit nFit
    xs root carry off z pc zg image digitsFit carryPos budget countFit cursorFit heapFit
  let arena := stackSpan w base off (off+xs.length*width)
  have clean (s : ℕ) (hs : s ≤ t) : (run Q ω z s).written ⊆ arena := by
    simpa [z,arena] using charge s hs
  have eqStart : withPriorWrites c.written z = c := by simp [withPriorWrites,z]
  have same (s : ℕ) : run Q ω c s = withPriorWrites c.written (run Q ω z s) := by
    simpa only [eqStart] using run_prior Q ω c.written z s
  have allTimes (s : ℕ) (hs : s ≤ t) :
      (run Q ω c s).written ⊆ c.written ∪ arena ∧
      ∀ i ∉ arena, (run Q ω c s).mem i = c.mem i := by
    rw [same]
    constructor
    · exact Finset.union_subset ((clean s hs).trans Finset.subset_union_right)
        Finset.subset_union_left
    · intro i hi
      exact run_mem_of_unwritten Q ω z s i (fun h => hi (clean s hs h))
  refine ⟨t,?_,allTimes⟩
  have used := (allTimes t le_rfl).1
  rw [same] at used ⊢
  exact ⟨res.pc,res.input,res.output,res.coin,res.image,res.outside,used,res.saved⟩

end ExactPatternStream.CounterProof
end

/- Stage.StackPreparedPush -/
section
namespace ExactPatternStream.CounterProof
open DynBrooks MachineProof PackedRAM

theorem concrete_prepared_push {Q : Program} {w ret k N base width incoming origin depth : ℕ}
    (ω : ℕ → BitVec w) (xs : List ℕ) (root carry off : ℕ) (c : Config w)
    (setup : ∀ j < 7, Q[c.pc+j]?=(stackPushOps incoming origin depth)[j]?.map Assignment.instr)
    (code : CounterStackAt Q (c.pc+7) ret)
    (arg0 : 30 ≤ incoming) (arg1 : 30 ≤ origin) (arg2 : 30 ≤ depth)
    (value : (c.mem incoming).toNat=carry) (start : (c.mem origin).toNat=off)
    (count : (c.mem depth).toNat=xs.length) (radix : (c.mem 23).toNat=2^(k+1))
    (ww : (c.mem 25).toNat=w) (heap : (c.mem 26).toNat=base)
    (field : (c.mem 27).toNat=width) (prec : (c.mem 28).toNat=k)
    (slotWidth : slotBits k N ≤ width) (sign : width+1 ≤ w) (safe : 30 ≤ base)
    (nFit : N < 2^w) (image : SlotsAt c.mem base off width (xs++[root]))
    (digitsFit : ∀ x ∈ xs, x < 2^width) (carryPos : 0 < carry)
    (budget : slotMass k xs + slotWeight k root + slotWeight k carry ≤ N)
    (countFit : 2*xs.length < 2^w) (cursorFit : off+xs.length*width < 2^w)
    (heapFit : base+(off+xs.length*width)/w+1 < 2^w) :
    ∃ t, let d := run Q ω c t
      let last := off+xs.length*width
      let result := pushSlots k N xs root carry
      StackRunImage c d ret base off width last (result.1++[result.2]) ∧
      (∀ i ∉ stackSpan w base off last, d.mem i = c.mem i) ∧
      ∀ s ≤ t, (run Q ω c s).written ⊆ c.written ∪ stackSpan w base off last := by
  let a := run Q ω c 7
  obtain ⟨pc,regs,inp,out,coin,bits,mem,writes⟩ :=
    stack_push_prologue ω c setup arg0 arg1 arg2 safe value start count radix ww heap field prec
  have kFit : k+1 < 2^w := (Nat.lt_pow_self (by decide : 1<2)).trans
    (radix ▸ (c.mem 23).isLt)
  have im := slots_same (xs++[root]) image (fun j _ => bits j)
  obtain ⟨t,result,clock⟩ := concrete_stack_push_framed code ω slotWidth sign safe kFit nFit
    xs root carry off a pc regs im digitsFit carryPos budget countFit cursorFit heapFit
  let last := off+xs.length*width
  let arena := stackSpan w base off last
  have regsSmall : ({21,24,29,1,2,3,4} : Finset ℕ) ⊆ arena :=
    (by decide : ({21,24,29,1,2,3,4} : Finset ℕ) ⊆ Finset.range 30).trans Finset.subset_union_left
  have usedA : a.written ⊆ c.written ∪ arena := by
    change a.written = c.written ∪ {21,24,29,1,2,3,4} at writes
    rw [writes]
    exact Finset.union_subset_union_right regsSmall
  have used : (run Q ω a t).written ⊆ c.written ∪ arena := by
    have bound := result.writes
    exact bound.trans (Finset.union_subset
      usedA Finset.subset_union_right)
  have saved (i : ℕ) (h : i ∈ ({23,25,26,27,28} : Finset ℕ)) : a.mem i=c.mem i := by
    simp only [Finset.mem_insert,Finset.mem_singleton] at h
    rcases h with rfl|rfl|rfl|rfl|rfl <;> apply BitVec.eq_of_toNat_eq
    · exact regs.radix.trans radix.symm
    · exact regs.wordSaved.trans ww.symm
    · exact regs.baseSaved.trans heap.symm
    · exact regs.widthSaved.trans field.symm
    · exact regs.precision.trans prec.symm
  refine ⟨7+t,?_⟩
  dsimp only
  rw [run_add]
  refine ⟨⟨result.pc,result.input.trans inp,result.output.trans out,result.coin.trans coin,
    result.image,fun j h => (result.outside j h).trans (bits j),used,
    fun i h => (result.saved i h).trans (saved i h)⟩,?_,?_⟩
  · intro i hi
    have atLeast : 30 ≤ i := by
      by_contra! small
      exact hi (Finset.mem_union_left _ (Finset.mem_range.mpr small))
    exact ((clock t le_rfl).2 i hi).trans (mem i atLeast)
  · intro s hs
    exact (run_written_mono Q ω c hs).trans (by rw [run_add]; exact used)

end ExactPatternStream.CounterProof
end

/- Stage.CounterStackGroupTrace -/
section
namespace ExactPatternStream.CounterProof

theorem slots_layout {k N : ℕ} (t : ℕ) (s : Pipe (Cell k N) t) :
    (slotsOf t s).1.length = t ∧
      (∀ d ∈ (slotsOf t s).1, d < 2 ^ slotBits k N) ∧
      (slotsOf t s).2 < 2 ^ slotBits k N := by
  induction t with
  | zero => exact ⟨rfl, by simp [slotsOf], digit_bounded _⟩
  | succ t ih =>
    obtain ⟨x,s⟩ := s
    obtain ⟨len,fields,root⟩ := ih s
    refine ⟨congrArg Nat.succ len, ?_, root⟩
    intro d hd
    rcases List.mem_cons.mp hd with head | tail
    · subst d
      cases x with
      | none => exact pow_pos (by decide) _
      | some a => exact digit_bounded a
    · exact fields d tail

private theorem lemma92CounterStackGroupTrace_packed_weight {k N : ℕ} {z : ℕ × ℕ}
    (good : IsCounter k z) (cap : val z ≤ N) :
    slotWeight k (cellDigit (pack k N z)) = val z := by
  rw [slotWeight,decode_cell,unpack_pack good cap]

private theorem lemma92CounterStackGroupTrace_running_mass (k N : ℕ) (xs : List (ℕ × ℕ)) (q : SlotStack)
    (good : ∀ z ∈ xs, IsCounter k z)
    (cap : slotMass k q.1 + slotWeight k q.2 + (xs.map val).sum ≤ N) :
    let out := xs.foldl (slotsRead k N) q
    slotMass k out.1 + slotWeight k out.2 ≤
      slotMass k q.1 + slotWeight k q.2 + (xs.map val).sum := by
  induction xs generalizing q with
  | nil => simp
  | cons z xs ih =>
    simp only [List.map_cons,List.sum_cons] at cap ⊢
    let carry := cellDigit (pack k N z)
    have hw : slotWeight k carry = val z := lemma92CounterStackGroupTrace_packed_weight (good z (by simp)) (by omega)
    have h := (push_slots_budget k N q.1 q.2 carry (by omega)).2
    change slotMass k (slotsRead k N q z).1 + slotWeight k (slotsRead k N q z).2 ≤
      slotMass k q.1 + slotWeight k q.2 + slotWeight k carry at h
    have next := ih (slotsRead k N q z) (fun a ha => good a (List.mem_cons_of_mem _ ha)) (by omega)
    change slotMass k (xs.foldl (slotsRead k N) (slotsRead k N q z)).1 +
      slotWeight k (xs.foldl (slotsRead k N) (slotsRead k N q z)).2 ≤ _
    omega

private theorem lemma92CounterStackGroupTrace_empty_mass (k N t : ℕ) :
    slotMass k (emptySlotStack k N t).1 + slotWeight k (emptySlotStack k N t).2 = 0 := by
  have z : slotWeight k (cellDigit (pack k N (0,0))) = 0 :=
    lemma92CounterStackGroupTrace_packed_weight (by simp [IsCounter]) (by simp [val])
  simp [emptySlotStack,slotMass,empty_slot_weight,z]

theorem group_slot_trace (k N : ℕ) (xs : List (ℕ × ℕ))
    (good : ∀ z ∈ xs, IsCounter k z) (cap : (xs.map val).sum ≤ N) :
    GroupSlotTrace k N xs := by
  let t := Nat.clog 2 xs.length
  let padded := xs ++ List.replicate (2^t-xs.length) (0,0)
  have safe : ∀ z∈padded, IsCounter k z := by
    intro z hz
    rcases List.mem_append.mp hz with h | h
    · exact good _ h
    · rw [(List.mem_replicate.mp h).2]
      simp [IsCounter]
  have total : (padded.map val).sum ≤ N := by simpa [padded,val] using cap
  refine ⟨?_,slots_sumK k N xs good cap⟩
  intro pre z post split
  change padded = pre ++ z :: post at split
  rw [split] at safe total
  simp only [List.map_append,List.sum_append,List.map_cons,List.sum_cons] at total
  let start := emptySlotStack k N t
  let q := pre.foldl (slotsRead k N) start
  have startEq : start = slotsOf t (pipeInit (pack k N (0,0)) t) := (slots_init _ _).symm
  have layout := slots_layout t ((pre.map (pack k N)).foldl (pipeStep (cellMerge k N) t)
    (pipeInit (pack k N (0,0)) t))
  rw [← slots_fold,← startEq] at layout
  have initMass : slotMass k start.1 + slotWeight k start.2 = 0 := lemma92CounterStackGroupTrace_empty_mass _ _ _
  have prefixSafe : ∀ a ∈ pre, IsCounter k a := fun a ha =>
    safe _ (List.mem_append_left _ ha)
  have prefixMass := lemma92CounterStackGroupTrace_running_mass k N pre start prefixSafe (by omega)
  change slotMass k q.1 + slotWeight k q.2 ≤ _ at prefixMass
  have hz := lemma92CounterStackGroupTrace_packed_weight (safe z (by simp)) (by omega : val z ≤ N)
  change SlotPushDomain k N t q _
  exact ⟨layout.1,layout.2.1,layout.2.2, by simp [cellDigit],digit_bounded _, by omega⟩

end ExactPatternStream.CounterProof
end

/- Stage.StackPaddingLoop -/
section
namespace ExactPatternStream.CounterProof
open DynBrooks MachineProof PackedRAM

theorem stack_padding_append (pre post : Program) (done : ℕ) :
    PadLoopAt (pre++stackPaddingCode pre.length done++post) pre.length done := by
  let guard := stackPadTest done
  let args := (stackPushOps 32 30 31).map Assignment.instr
  let call := counterStackCode (pre.length+11) pre.length
  have gl : guard.length = 4 := rfl
  have al : args.length = 7 := rfl
  constructor
  · intro j hj
    have h := inline_append pre guard (args++call++post) j (show j < guard.length from hj)
    simpa only [stackPaddingCode,guard,args,call,List.append_assoc] using h
  · intro j hj
    have h := inline_append (pre++guard) args (call++post) j (show j < args.length from hj)
    rw [List.length_append,gl] at h
    simpa only [stackPaddingCode,guard,args,call,List.append_assoc,List.getElem?_map] using h
  · intro j hj
    have h := inline_append (pre++guard++args) call post j hj
    rw [List.length_append,List.length_append,gl,al] at h
    simpa only [stackPaddingCode,guard,args,call,List.append_assoc] using h

private theorem lemma92StackPaddingLoop_pad_params_transfer {w k base off width depth : ℕ} {c d : Config w}
    (s : PadParameters w k base off width depth c)
    (h : ∀ i ∈ ({30,31,23,25,26,27,28}:Finset ℕ),d.mem i=c.mem i) :
    PadParameters w k base off width depth d :=
  ⟨(congrArg BitVec.toNat (h 30 (by decide))).trans s.start,
   (congrArg BitVec.toNat (h 31 (by decide))).trans s.height,
   (congrArg BitVec.toNat (h 23 (by decide))).trans s.radix,
   (congrArg BitVec.toNat (h 25 (by decide))).trans s.ww,
   (congrArg BitVec.toNat (h 26 (by decide))).trans s.area,
   (congrArg BitVec.toNat (h 27 (by decide))).trans s.field,
   (congrArg BitVec.toNat (h 28 (by decide))).trans s.precision⟩

theorem pad_zero_digit (k N : ℕ) : cellDigit (pack k N (0,0))=1 := by
  simp [cellDigit,pack]

theorem padding_count_le (r : ℕ) : 2^Nat.clog 2 r-r ≤ max 1 r := by
  cases h : Nat.clog 2 r with
  | zero => simp
  | succ t =>
    have lower := Nat.pow_lt_of_lt_clog (b:=2) (x:=r) (y:=t) (by omega)
    have upper := Nat.le_pow_clog (by decide : 1<2) r
    rw [h,pow_succ] at upper
    rw [pow_succ]
    omega

theorem pad_domain_after_children (k N : ℕ) (xs : List (ℕ×ℕ)) (trace : GroupSlotTrace k N xs) :
    let depth := Nat.clog 2 xs.length
    padDomain k N depth (2^depth-xs.length) (xs.foldl (slotsRead k N) (emptySlotStack k N depth)) := by
  let depth := Nat.clog 2 xs.length
  let padded := xs ++ List.replicate (2^depth-xs.length) (0,0)
  let start := emptySlotStack k N depth
  have all (n : ℕ) (pre : List (ℕ×ℕ)) (split : padded=pre++List.replicate n (0,0)) :
      padDomain k N depth n (pre.foldl (slotsRead k N) start) := by
    induction n generalizing pre with
    | zero => trivial
    | succ n ih =>
      have eq := split
      rw [List.replicate_succ] at eq
      constructor
      · simpa only [pad_zero_digit] using trace.1 pre (0,0) (List.replicate n (0,0)) eq
      · have suffix := ih (pre++[(0,0)]) (by simpa [List.append_assoc] using eq)
        simpa [List.foldl_append] using suffix
  exact all _ xs rfl

theorem concrete_padding_loop {Q : Program} {w k N entry done base off depth : ℕ}
    (code : PadLoopAt Q entry done) (ω : ℕ → BitVec w)
    (sign : slotBits k N+1 ≤ w) (safe : 36 ≤ base) (nFit : N < 2^w)
    (countFit : 2*depth < 2^w) (posFit : off+depth*slotBits k N < 2^w)
    (cap : base+(off+depth*slotBits k N)/w+1 < 2^w)
    (n : ℕ) (q : SlotStack) (c : Config w) (pc : c.pc=entry)
    (params : PadParameters w k base off (slotBits k N) depth c)
    (count : (c.mem 34).toNat=n) (signCount : 2*n < 2^w)
    (image : SlotsAt c.mem base off (slotBits k N) (q.1++[q.2]))
    (domain : padDomain k N depth n q) :
    ∃ t, let d := run Q ω c t
      let out := (List.replicate n (0,0)).foldl (slotsRead k N) q
      let last := off+depth*slotBits k N
      let arena := stackSpan w base off last ∪ {32,34,35}
      d.pc=done ∧ SlotsAt d.mem base off (slotBits k N) (out.1++[out.2]) ∧
      d.input=c.input ∧ d.output=c.output ∧ d.coinPos=c.coinPos ∧
      PadParameters w k base off (slotBits k N) depth d ∧
      (∀ j,j < off ∨ last+slotBits k N ≤ j → readBit d.mem base j=readBit c.mem base j) ∧
      ∀ s ≤ t,(run Q ω c s).written ⊆ c.written∪arena := by
  let width := slotBits k N
  let last := off+depth*width
  let span := stackSpan w base off last
  let ctrl : Finset ℕ := {32,34,35}
  let arena := span ∪ ctrl
  have hw : 0 < w := by omega
  induction n generalizing q c with
  | zero =>
    obtain ⟨p,_,_,i,o,h,keep,wr⟩ := stack_pad_test code.test ω c pc hw count signCount
    simp only [if_true] at p i o h keep wr
    have bits (j : ℕ) : readBit (run Q ω c 3).mem base j=readBit c.mem base j := by
      unfold readBit
      rw [keep]
      have ge := safe.trans (Nat.le_add_right base (j/w))
      simp only [Finset.mem_insert,Finset.mem_singleton,not_or]; omega
    have next := lemma92StackPaddingLoop_pad_params_transfer params (d:=run Q ω c 3) (fun j hj => keep _ (by
      simp only [Finset.mem_insert,Finset.mem_singleton,not_or] at hj ⊢; omega))
    exact ⟨3,p,slots_same _ image (fun j _ => bits j),i,o,h,next,fun j _=> bits j,
      fun s hs => (run_written_mono Q ω c hs).trans (wr.trans
        (Finset.union_subset_union_right (show ctrl ⊆ arena from Finset.subset_union_right)))⟩
  | succ n ih =>
    obtain ⟨p,one,rem,i,o,h,keep,wr⟩ := stack_pad_test code.test ω c pc hw count signCount
    simp only [Nat.succ_ne_zero,if_false,Nat.add_sub_cancel] at p one rem i o h keep wr
    let a := run Q ω c 4
    have paramsA := lemma92StackPaddingLoop_pad_params_transfer params (d:=a) (fun j hj => keep _ (by
      simp only [Finset.mem_insert,Finset.mem_singleton,not_or] at hj ⊢; omega))
    have bitsA (j : ℕ) : readBit a.mem base j=readBit c.mem base j := by
      unfold readBit
      rw [keep]
      have ge := safe.trans (Nat.le_add_right base (j/w))
      simp only [Finset.mem_insert,Finset.mem_singleton,not_or]; omega
    have stepDomain := domain.1
    have site : CounterStackAt Q (a.pc+7) entry := by rw [show a.pc=entry+4 from p]; exact code.push
    obtain ⟨s,result,frame,writes⟩ := concrete_prepared_push ω q.1 q.2 1 off a
      (by rw [show a.pc=entry+4 from p]; exact code.setup) site
      (by decide : 30≤32) (by decide : 30≤30) (by decide : 30≤31)
      one paramsA.start (paramsA.height.trans stepDomain.depth_eq.symm) paramsA.radix
      paramsA.ww paramsA.area paramsA.field paramsA.precision le_rfl sign (by omega) nFit
      (slots_same _ image (fun j _ => bitsA j)) stepDomain.fields (by decide) stepDomain.weight
      (stepDomain.depth_eq ▸ countFit) (stepDomain.depth_eq ▸ posFit) (stepDomain.depth_eq ▸ cap)
    let b := run Q ω a s
    rw [stepDomain.depth_eq] at result frame writes
    have away {j : ℕ} (lo : 30 ≤ j) (hi : j < 36) : j∉span := by
      have lt : j < base+off/w := hi.trans_le (safe.trans (Nat.le_add_right _ _))
      simp only [span,stackSpan,Finset.mem_union,Finset.mem_range,Finset.mem_Icc,not_or]; omega
    have paramsB := lemma92StackPaddingLoop_pad_params_transfer paramsA (d:=b) (by
      intro j hj
      by_cases lo : 30 ≤ j
      · apply frame _ (away lo _)
        simp only [Finset.mem_insert,Finset.mem_singleton] at hj; omega
      · apply result.saved
        simp only [Finset.mem_insert,Finset.mem_singleton] at hj ⊢; omega)
    have remB : (b.mem 34).toNat=n := (congrArg BitVec.toNat (frame _ (away (by decide) (by decide)))).trans rem
    let next := slotsRead k N q (0,0)
    have stepImage : SlotsAt b.mem base off width (next.1++[next.2]) := by
      simpa only [next,slotsRead,pad_zero_digit] using result.image
    obtain ⟨t,dp,im,di,dout,dc,dparams,dbits,dwr⟩ :=
      ih next b result.pc paramsB remB (by omega) stepImage domain.2
    have full : run Q ω c (4+s+t)=run Q ω b t := by rw [run_add,run_add]
    refine ⟨4+s+t,?_⟩
    dsimp only
    rw [full]
    refine ⟨dp,?_,di.trans (result.input.trans i),dout.trans (result.output.trans o),
      dc.trans (result.coin.trans h),dparams,?_,?_⟩
    · simpa only [List.replicate_succ,List.foldl_cons,next] using im
    · intro j hj
      exact (dbits j hj).trans ((result.outside j hj).trans (bitsA j))
    · have ua : a.written⊆c.written∪arena :=
        wr.trans (Finset.union_subset_union_right Finset.subset_union_right)
      have ub : b.written⊆c.written∪arena := (writes s le_rfl).trans
        (Finset.union_subset ua (Finset.subset_union_left.trans Finset.subset_union_right))
      intro j hj
      apply (run_written_mono Q ω c hj).trans
      rw [full]
      exact (dwr t le_rfl).trans (Finset.union_subset ub Finset.subset_union_right)

end ExactPatternStream.CounterProof
end

/- Stage.ParentLabelEmit -/
section
namespace ExactPatternStream.MachineProof
open SoundProof CounterProof DynBrooks

theorem publish_parent_word {Q : Program} {w σ m i : ℕ}
    (ω : ℕ→BitVec w) (c : Config w) (y : List Bool) (z : ℕ×ℕ) (flag : Bool)
    (code : ∀ j<10,Q[c.pc+j]?=parentPublishOps[j]?.map Assignment.instr)
    (legal : Coded σ m (i+1) (.node y z flag)) (fit : levelBits σ m (i+1)≤ w)
    (occupied : 0<(c.mem 7).toNat) (decoded : decodeDigit (kCnt σ m) (c.mem 7).toNat=z)
    (radix : (c.mem 23).toNat=2^(kCnt σ m+1)) (width : (c.mem 38).toNat=expBits σ m)
    (hash : (c.mem 41).toNat=(BitVec.ofBoolListBE y).toNat) (bit : (c.mem 44).toNat=flag.toNat) :
    let d := run Q ω c 10
    d.pc=c.pc+10 ∧ d.mem 37=packedLabelWord w σ m (i+1) (.node y z flag) ∧
    d.input=c.input ∧ d.output=c.output ∧ d.coinPos=c.coinPos ∧
    (∀ j∉({10,11,14,16,37}:Finset ℕ),d.mem j=c.mem j) ∧
    d.written=c.written∪{10,11,14,16,37} := by
  have size : (codeLabel σ m (i+1) (.node y z flag)).length≤ w := (code_width legal).trans_le fit
  obtain ⟨hm,he⟩ : z.1<2^(kCnt σ m+1) ∧ z.2<2^expBits σ m := by cases legal; constructor <;> assumption
  let Y := (BitVec.ofBoolListBE y).toNat
  let M := 2^(kCnt σ m+1)
  let E := 2^expBits σ m
  let hashMant := Y*M+z.1
  let body := hashMant*E+z.2
  have value : (packedLabelWord w σ m (i+1) (.node y z flag)).toNat=body*2+flag.toNat := by
    rw [packedLabelWord,BitVec.toNat_setWidth_of_le size]
    exact positive_label_value i y z flag hm he
  have limit : body*2+flag.toNat<2^w := value ▸ (packedLabelWord w σ m (i+1) (.node y z flag)).isLt
  have ebig : hashMant≤ hashMant*E := Nat.le_mul_of_pos_right _ (Nat.two_pow_pos _)
  have above : hashMant*E≤ body := Nat.le_add_right ..
  have below : Y*M≤ hashMant := Nat.le_add_right ..
  have hw : 0< w := by simp [bCnt,levelBits] at fit; omega
  have one : (1:BitVec w).toNat=1 := BitVec.toNat_one hw
  have sub : (c.mem 7-1).toNat=(c.mem 7).toNat-1 := by
    rw [BitVec.toNat_sub_of_le (by rw [BitVec.le_def,one]; exact occupied),one]
  let mWord := (c.mem 7-1)%c.mem 23
  let eWord := (c.mem 7-1)/c.mem 23
  have mant : mWord.toNat=z.1 := by
    change ((c.mem 7-1)%c.mem 23).toNat=z.1
    rw [BitVec.toNat_umod,sub,radix]
    exact congrArg Prod.fst decoded
  have expo : eWord.toNat=z.2 := by
    change ((c.mem 7-1)/c.mem 23).toNat=z.2
    rw [BitVec.toNat_udiv,sub,radix]
    exact congrArg Prod.snd decoded
  let p := c.mem 41*c.mem 23+mWord
  let b := (p <<< (c.mem 38).toNat)+eWord
  have hashVal : (c.mem 41*c.mem 23).toNat=Y*M := by
    rw [BitVec.toNat_mul,hash,radix]
    exact Nat.mod_eq_of_lt (by change Y*M<2^w; omega)
  have pVal : p.toNat=hashMant := by
    change (c.mem 41*c.mem 23+mWord).toNat=hashMant
    rw [BitVec.toNat_add,hashVal,mant]
    exact Nat.mod_eq_of_lt (show hashMant<2^w by omega)
  have shift : (p <<< (c.mem 38).toNat).toNat=hashMant*E := by
    rw [BitVec.toNat_shiftLeft,pVal,width,Nat.shiftLeft_eq]
    exact Nat.mod_eq_of_lt (show hashMant*E<2^w by omega)
  have bVal : b.toNat=body := by
    change ((p <<< (c.mem 38).toNat)+eWord).toNat=body
    rw [BitVec.toNat_add,shift,expo]
    exact Nat.mod_eq_of_lt (show body<2^w by omega)
  have whole : b+b+c.mem 44=packedLabelWord w σ m (i+1) (.node y z flag) := by
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_add,BitVec.toNat_add,bVal,bit,value,Nat.mod_eq_of_lt (show body+body < 2^w by omega)]
    rw [show body+body=body*2 by omega,Nat.mod_eq_of_lt limit]
  obtain ⟨pc,mem,inp,out,coin,writes⟩ := reg_circuit Q ω parentPublishOps c code
  let d := run Q ω c 10
  change d.mem=regEval parentPublishOps c.mem at mem
  refine ⟨pc,?_,inp,out,coin,?_,?_⟩
  · change d.mem 37=_
    rw [mem]
    simpa [parentPublishOps,regEval,Assignment.apply,RegOp.eval,b,p,mWord,eWord] using whole
  · intro j hj
    change d.mem j=_
    rw [mem]
    simp only [Finset.mem_insert,Finset.mem_singleton,not_or] at hj
    simp [parentPublishOps,regEval,Assignment.apply,Function.update_of_ne,hj]
  · apply writes.trans
    apply congrArg (c.written ∪ ·)
    decide

end ExactPatternStream.MachineProof
end

/- Stage.EmittedCounterGroup -/
section
namespace ExactPatternStream.ImplementationProof
open SoundProof CompletenessProof

private theorem lemma92EmittedCounterGroup_aligned_slice_size {α : Type*} (Z : List α) (g q : ℕ) (hg : 0< g) :
    (slice Z (q*g) ((q+1)*g)).length =
      if q< Z.length/g then g else if q=Z.length/g then Z.length%g else 0 := by
  simp only [slice,List.length_take,List.length_drop,Nat.succ_mul,Nat.add_sub_cancel_left]
  split_ifs with full last
  · have inside := (Nat.le_div_iff_mul_le hg).mp (Nat.succ_le_of_lt full)
    rw [Nat.succ_mul] at inside
    omega
  · subst q
    have eqn := Nat.div_add_mod Z.length g
    rw [Nat.mul_comm g] at eqn
    have rest := Nat.mod_lt Z.length hg
    omega
  · have past : Z.length< q*g := (Nat.div_lt_iff_lt_mul hg).mp (by omega)
    omega

theorem emitted_counter_group_length {F : GroupHash} {L D : Level}
    (h : Adjacent F L D) (σ m q : ℕ) (S : List ParseTree) (A : List Bool)
    (parents : List ParseTree)
    (side : (S=L.P ∧ A=L.AP ∧ parents=D.P) ∨ (S=L.T ∧ A=L.AT ∧ parents=D.T)) :
    let Z := payload S A L.i L.w L.u L.c L.v
    let xs := payloadCounterInputs σ m L S A q
    xs.length=(if q< parents.length then L.c+2 else if q=parents.length then Z.length%(L.c+2) else 0) ∧
      (xs.length=L.c+2 ↔ q< parents.length) := by
  intro Z xs
  have plen : parents.length=Z.length/(L.c+2) := by
    rcases side with ⟨rfl,rfl,rfl⟩|⟨rfl,rfl,rfl⟩
    · have p := h.next.pat
      change D.P=chunks _ Z (L.c+2) at p
      simp only [p,chunks,List.length_map,List.length_range]
    · have t := h.next.txt
      change D.T=chunks _ Z (L.c+2) at t
      simp only [t,chunks,List.length_map,List.length_range]
  have hlen : xs.length=(if q< Z.length/(L.c+2) then L.c+2
      else if q=Z.length/(L.c+2) then Z.length%(L.c+2) else 0) := by
    change ((slice Z (q*(L.c+2)) ((q+1)*(L.c+2))).map
      (fun a=> cntOf σ m a.2.label)).length=_
    rw [List.length_map]
    exact lemma92EmittedCounterGroup_aligned_slice_size Z (L.c+2) q (by omega)
  simp only [←plen] at hlen
  refine ⟨hlen,?_⟩
  by_cases yes : q< parents.length
  · exact ⟨fun _=> yes,fun _=> by simpa only [if_pos yes] using hlen⟩
  · have short : xs.length< L.c+2 := by
      by_cases last : q=parents.length
      · have eqn : xs.length=Z.length%(L.c+2) := by
          simpa only [if_neg yes,if_pos last] using hlen
        exact eqn ▸ Nat.mod_lt _ (by omega)
      · have eqn : xs.length=0 := by simpa only [if_neg yes,if_neg last] using hlen
        omega
    exact ⟨fun eqn=> False.elim ((Nat.ne_of_lt short) eqn),fun hq=> False.elim (yes hq)⟩

theorem reachable_emitted_counter_domain {σ : ℕ} (P T : List (Fin σ))
    (ω : Seeds σ P.length) (hm : 1≤ P.length) (hmn : P.length≤ T.length)
    (hn : T.length≤2*P.length) (j : ℕ) (hj : j< topIndex (seededBuild P T ω)) (q : ℕ) :
    let B := seededBuild P T ω
    let L := lvl B j
    let D := lvl B (j+1)
    ∀ (S : List ParseTree) (A : List Bool) (parents : List ParseTree),
      (S=L.P ∧ A=L.AP ∧ parents=D.P) ∨ (S=L.T ∧ A=L.AT ∧ parents=D.T) →
      q< parents.length →
      let xs := payloadCounterInputs σ P.length L S A q
      xs.length=L.c+2 ∧ (∀ z∈xs,IsCounter (kCnt σ P.length) z) ∧ (xs.map val).sum≤ T.length := by
  intro B L D S A parents side emitted xs
  have adj : Adjacent (seededF ω) L D := adjacent (seededF ω) (rawStr P) (rawStr T) j hj
  refine ⟨(emitted_counter_group_length adj σ P.length q S A parents side).2.mpr emitted,?_⟩
  exact reachable_payload_domain P T ω hm hmn hn j hj q S A
    (side.imp (fun s=>⟨s.1,s.2.1⟩) (fun s=>⟨s.1,s.2.1⟩))

end ExactPatternStream.ImplementationProof
end

/- Stage.EmittedParentWord -/
section
namespace ExactPatternStream.ImplementationProof
open CounterProof MachineProof SoundProof CompletenessProof DynBrooks

theorem emitted_label_fields {σ m : ℕ} (seed : Seeds σ m) {L D : Level}
    (adj : Adjacent (seededF seed) L D) (S : List ParseTree) (A : List Bool)
    (parents : List ParseTree)
    (side : (S=L.P ∧ A=L.AP ∧ parents=D.P) ∨ (S=L.T ∧ A=L.AT ∧ parents=D.T))
    (q : ℕ) (hit : q< parents.length) :
    let Z := payload S A L.i L.w L.u L.c L.v
    let group := (slice Z (q*(L.c+2)) ((q+1)*(L.c+2))).map (fun pair=> pair.2.label)
    let result := seededF seed L.i L.u L.v L.c group
    (parents[q]).label=.node result.1 result.2.1 result.2.2 := by
  let Z := payload S A L.i L.w L.u L.c L.v
  have eqn : parents=chunks (parentNode (seededF seed) L.i L.u L.v L.c) Z (L.c+2) := by
    rcases side with ⟨rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl⟩
    · exact adj.next.pat
    · exact adj.next.txt
  subst parents
  simp only [chunks,List.getElem_map,List.getElem_range,parentNode,ParseTree.label,Z]

end ExactPatternStream.ImplementationProof
end

/- Stage.CounterRecordAlphaField -/
section
namespace ExactPatternStream.MachineProof
open DynBrooks GroupReader

theorem counter_alpha_complete (i : ℕ) (u v : Label) (c : ℕ) (xs : List Label)
    (len : xs.length=c+2) (done spare : Bool) :
    counterAlphaFlags (xs.foldl (alphaRead i u v) none) done spare 2 = alphaGroup i u v c xs :=
  alpha_stream i u v c xs len

end ExactPatternStream.MachineProof
end

/- Stage.CounterPackedArrival -/
section
namespace ExactPatternStream.ImplementationProof
open CounterProof CompletenessProof SoundProof DynBrooks MachineProof PackedRAM

theorem arriving_label_coded {σ : ℕ} (P T : List (Fin σ)) (seed : Seeds σ P.length)
    (hm : 1≤ P.length) (j : ℕ) (hj : j< topIndex (seededBuild P T seed)) :
    let L := lvl (seededBuild P T seed) j
    ∀ (S : List ParseTree) (A : List Bool), (S=L.P ∧ A=L.AP) ∨ (S=L.T ∧ A=L.AT) →
      let Z := payload S A L.i L.w L.u L.c L.v
      ∀ r, (hr : r< Z.length) → Coded σ P.length L.i (Z[r]'hr).2.label := by
  intro L S A side Z r hr
  have ind : L.i=j := (dimensions (seededF seed) (rawStr P) (rawStr T) j hj.le).1
  have coded := levels_coded P T seed hm j hj.le
  change (∀ t∈L.P, Coded σ P.length j t.label) ∧ (∀ t∈L.T, Coded σ P.length j t.label) at coded
  rw [←ind] at coded
  have legal : ∀ t∈S, Coded σ P.length L.i t.label := by
    rcases side with ⟨rfl,_⟩ | ⟨rfl,_⟩
    · exact coded.1
    · exact coded.2
  have hz : Z[r]∈Z := List.getElem_mem hr
  exact expand_coded σ P.length L.i L.w S _ legal _ (List.of_mem_zip hz).2

end ExactPatternStream.ImplementationProof
end

/- Stage.LongChildRecordImage -/
section
namespace ExactPatternStream.ImplementationProof
open DynBrooks PackedRAM SoundProof HashProof CounterProof

theorem long_child_record_prefix {w base start σ m i c : ℕ} (a z : Config w) :
    let h:=countHashBits σ m i c
    let b:=levelBits σ m i
    ∀ (s old : Fin h→Bool) (u v : Fin b→Bool) (q : TriggerState c) (res rem : Fin (c+2)),
    let front:=counterRecordPrefix h b c s old u v q res rem
    let work:=fun x : Fin h=> readBit z.mem base (start+h+x.val)
    HeaderImage a base start front → childProjectionEnd σ m i c start≤ start+2*h →
    (∀ bit, (bit< childProjectionFrames σ m i c start ∨ childProjectionEnd σ m i c start≤ bit) →
        bit< start+front.length → readBit z.mem base bit=readBit a.mem base bit) →
    HeaderImage z base start (counterRecordPrefix h b c s work u v q res rem) := by
  intro h b s old u v q res rem front work image fits frame
  let tail:=List.ofFn u ++ List.ofFn v ++ counterField (Nat.clog 2 (2*(c+2))) (2*q.1.val+q.2.toNat) ++
    counterField (Nat.clog 2 (c+2)) res.val ++ counterField (Nat.clog 2 (c+2)) rem.val
  have flat (f : Fin h→Bool) : counterRecordPrefix h b c s f u v q res rem=
      List.ofFn s++(List.ofFn f++tail) := by simp only [counterRecordPrefix,tail,List.append_assoc]
  rw [flat]
  rw [show front=List.ofFn s++(List.ofFn old++tail) from flat old] at image
  have length : front.length=2*h+tail.length := by simp only [front,flat,List.length_append,List.length_ofFn];omega
  obtain ⟨seed,rest⟩:=(header_image_append_iff a _ _).mp image
  obtain ⟨_,extra⟩:=(header_image_append_iff a _ _).mp rest
  simp only [List.length_ofFn] at extra
  apply (header_image_append_iff z _ _).mpr
  rw [List.length_ofFn]
  refine ⟨?_,(header_image_append_iff z _ _).mpr ⟨?_,?_⟩⟩
  · intro l hl
    have inside : l< h := by simpa only [List.length_ofFn] using hl
    apply (frame _ (.inl (by change start+l< start+h;omega)) (by rw [length];omega)).trans (seed l hl)
  · intro l hl
    have inside : l< h := by simpa only [List.length_ofFn] using hl
    simp [List.getElem?_ofFn,inside,work]
  · simp only [List.length_ofFn]
    intro l hl
    exact (frame _ (.inr (by omega)) (by rw [length];omega)).trans (extra l hl)

theorem long_child_record_image {w base start σ m i c width : ℕ} (a z : Config w) :
    let h:=countHashBits σ m i c
    let b:=levelBits σ m i
    ∀ (s old : Fin h→Bool) (u v : Fin b→Bool) (q : TriggerState c) (res rem : Fin (c+2))
      (before after : List ℕ) (tail : List Bool),
    let front:=counterRecordPrefix h b c s old u v q res rem
    let stack:=start+front.length
    let work:=fun x : Fin h=> readBit z.mem base (start+h+x.val)
    after.length=before.length →
    HeaderImage a base start (front++(counterFields width before++tail)) →
    SlotsAt z.mem base stack width after → childProjectionEnd σ m i c start≤ start+2*h →
    (∀ bit, (bit< childProjectionFrames σ m i c start ∨ childProjectionEnd σ m i c start≤ bit) →
      (bit< stack ∨ stack+before.length*width≤ bit) → readBit z.mem base bit=readBit a.mem base bit) →
    HeaderImage z base start (counterRecordPrefix h b c s work u v q res rem++(counterFields width after++tail)) := by
  intro h b s old u v q res rem before after tail front stack work size image slots fit frame
  have fixed : (counterRecordPrefix h b c s work u v q res rem).length=front.length := by
    simp only [front,counter_record_prefix_length]
  have large : start+2*h≤ stack := by
    dsimp only [stack,front]
    rw [counter_record_prefix_length]
    omega
  obtain ⟨head,body⟩:=(header_image_append_iff a _ _).mp image
  obtain ⟨_,flags⟩:=(header_image_append_iff a _ _).mp body
  apply (header_image_append_iff z _ _).mpr
  refine ⟨long_child_record_prefix a z s old u v q res rem head fit (fun bit out ht=> frame bit out (.inl ht)),?_⟩
  rw [fixed]
  apply (header_image_append_iff z _ _).mpr
  refine ⟨(counter_fields_image z _).mpr slots,?_⟩
  rw [counter_fields_length,size]
  rw [counter_fields_length] at flags
  intro l hl
  have ge : stack+before.length*width≤ start+front.length+before.length*width+l := Nat.le_add_right .. 
  exact (frame _ (.inr (fit.trans (large.trans (by omega)))) (.inr ge)).trans (flags l hl)

end ExactPatternStream.ImplementationProof
end

/- Stage.StackRootResult -/
section
namespace ExactPatternStream.CounterProof
open DynBrooks MachineProof HashProof PackedRAM

theorem slots_suffix {w base off width : ℕ} {mem : ℕ → BitVec w}
    (xs ys : List ℕ) (image : SlotsAt mem base off width (xs++ys)) :
    SlotsAt mem base (off+xs.length*width) width ys := by
  induction xs generalizing off with
  | nil => simpa using image
  | cons x xs ih =>
    have tail := ih (off:=off+width) image.2
    simpa [Nat.succ_mul,Nat.add_assoc,Nat.add_left_comm,Nat.add_comm] using tail

theorem stack_read_result {Q : Program} {w base off width root origin depth : ℕ}
    (ω : ℕ → BitVec w) (c : Config w) (xs : List ℕ)
    (setup : ∀ j < 5,Q[c.pc+j]?=(stackRootReadOps origin depth)[j]?.map Assignment.instr)
    (load : ∀ j < 16,Q[c.pc+5+j]?=getFieldCode[j]?)
    (src : 30 ≤ origin) (safe : 30 ≤ base) (image : SlotsAt c.mem base off width (xs++[root]))
    (digitFit : root < 2^width) (hw : 0 < w) (field : width ≤ w)
    (hpos : (c.mem origin).toNat=off) (hdep : (c.mem depth).toNat=xs.length)
    (ww : (c.mem 25).toNat=w) (heap : (c.mem 26).toNat=base) (sz : (c.mem 27).toNat=width)
    (offsetFit : off+xs.length*width < 2^w) (cap : base+(off+xs.length*width)/w+1 < 2^w) :
    let d := run Q ω c 21
    d.pc=c.pc+21 ∧ (d.mem 7).toNat=root ∧ d.input=c.input ∧ d.output=c.output ∧
    d.coinPos=c.coinPos ∧ (∀ i, 11 ≤ i → d.mem i=c.mem i) ∧
    d.written ⊆ c.written ∪ Finset.range 11 := by
  let ops := stackRootReadOps origin depth
  obtain ⟨pcA,mem,inp,out,coin,writes⟩ := reg_circuit Q ω ops c setup
  let a := run Q ω c 5
  change a.mem=regEval ops c.mem at mem
  have same (i : ℕ) (lo : 5 ≤ i) : a.mem i=c.mem i := by
    rw [mem]
    simp [ops,stackRootReadOps,regEval,Assignment.apply,Function.update_of_ne,
      show i≠1 by omega,show i≠2 by omega,show i≠3 by omega,show i≠4 by omega]
  have word : (a.mem 2).toNat=w := by rw [mem]; simpa [ops,stackRootReadOps,regEval,Assignment.apply,RegOp.eval] using ww
  have area : (a.mem 3).toNat=base := by rw [mem]; simpa [ops,stackRootReadOps,regEval,Assignment.apply,RegOp.eval] using heap
  have size : (a.mem 4).toNat=width := by rw [mem]; simpa [ops,stackRootReadOps,regEval,Assignment.apply,RegOp.eval] using sz
  have offset : (a.mem 1).toNat=off+xs.length*width := by
    rw [mem]
    simp [ops,stackRootReadOps,regEval,Assignment.apply,RegOp.eval,show origin≠1 by omega,
      BitVec.toNat_add,BitVec.toNat_mul,hdep,sz,hpos,Nat.mod_eq_of_lt
        (show xs.length*width < 2^w from (Nat.le_add_left _ off).trans_lt offsetFit),
      Nat.add_comm (xs.length*width) off,Nat.mod_eq_of_lt offsetFit]
  have im := slots_suffix xs [root] image
  have imA := slots_same (b:=a.mem) [root] im (by
    intro j _
    unfold readBit
    rw [same _ ((by decide : 5 ≤ 30).trans (safe.trans (Nat.le_add_right _ _)))])
  obtain ⟨pcD,inD,outD,coinD,bits,keepD,wrD⟩ := inline_packed_field_read load ω a pcA hw field
    offset word area size (by omega) cap
  have digit := slot_read_exact [] imA digitFit _ bits
  have fits : root < 2^w := digitFit.trans_le (Nat.pow_le_pow_right (by decide) field)
  dsimp only
  rw [show 21=5+16 by rfl,run_add]
  refine ⟨pcD,by rw [digit,BitVec.toNat_ofNat,Nat.mod_eq_of_lt fits],inD.trans inp,
    outD.trans out,coinD.trans coin,?_,?_⟩
  · intro i lo
    have below : getFieldCells ⊆ Finset.range 11 := by decide
    exact (keepD i (fun h => (Nat.not_lt_of_ge lo) (Finset.mem_range.mp (below h)))).trans
      (same i (by omega))
  · apply (wrD 16 le_rfl).trans
    rw [show a.written=c.written∪regCells ops from writes]
    apply Finset.union_subset
    · apply Finset.union_subset_union
      · exact Finset.Subset.refl _
      · change ([1,1,2,3,4] : List ℕ).toFinset ⊆ Finset.range 11
        decide
    · exact (by decide : getFieldCells ⊆ Finset.range 11).trans Finset.subset_union_right

end ExactPatternStream.CounterProof
end

/- Stage.StackPaddingCount -/
section
namespace ExactPatternStream.CounterProof
open DynBrooks MachineProof PackedRAM

theorem stack_padding_count {Q : Program} {w r : ℕ} (ω : ℕ → BitVec w) (c : Config w)
    (site : ∀ j < 3,Q[c.pc+j]?=stackPadCountOps[j]?.map Assignment.instr)
    (height : (c.mem 31).toNat=Nat.clog 2 r) (count : (c.mem 33).toNat=r)
    (safe : 2*max 1 r < 2^w) :
    let p := 2^Nat.clog 2 r-r
    let d := run Q ω c 3
    d.pc=c.pc+3 ∧ (d.mem 34).toNat=p ∧ 2*p < 2^w ∧
    d.input=c.input ∧ d.output=c.output ∧ d.coinPos=c.coinPos ∧
    (∀ i, i≠34 → d.mem i=c.mem i) ∧ d.written=insert 34 c.written := by
  have le := Nat.le_pow_clog (by decide : 1<2) r
  have up := padding_count_le r
  have unit := le_max_left 1 r
  have big := le_max_right 1 r
  have fit : 2^Nat.clog 2 r < 2^w := by omega
  have hw : 0 < w := by
    by_contra! small
    simp [Nat.eq_zero_of_le_zero small] at safe
  obtain ⟨pc,mem,inp,out,coin,writes⟩ := reg_circuit Q ω stackPadCountOps c site
  let d := run Q ω c 3
  change d.mem=regEval stackPadCountOps c.mem at mem
  let top := (1 : BitVec w) <<< (c.mem 31).toNat
  have power : top.toNat=2^Nat.clog 2 r := by
    have one : (1:BitVec w).toNat=1 := BitVec.toNat_one hw
    rw [show top=(1 : BitVec w) <<< (c.mem 31).toNat from rfl,BitVec.toNat_shiftLeft,
      one,height,Nat.shiftLeft_eq,Nat.one_mul,Nat.mod_eq_of_lt fit]
  have after : d.mem 34=top-c.mem 33 := by
    rw [mem]
    simp [stackPadCountOps,regEval,Assignment.apply,RegOp.eval,top]
  refine ⟨pc,?_,by omega,inp,out,coin,?_,?_⟩
  · change (d.mem 34).toNat=_
    rw [after,BitVec.toNat_sub_of_le (by rw [BitVec.le_def,count,power]; exact le),power,count]
  · intro i hi
    change d.mem i=_
    rw [mem]
    simp [stackPadCountOps,regEval,Assignment.apply,Function.update_of_ne,hi]
  · exact writes.trans (by simp [stackPadCountOps,regCells])

end ExactPatternStream.CounterProof
end

/- Stage.CounterRecordPadding -/
section
namespace ExactPatternStream.CounterProof
open DynBrooks MachineProof PackedRAM HashProof

theorem record_padding_append (pre post : Program) :
    RecordPaddingAt (pre++recordPaddingCode pre.length++post) pre.length := by
  let count := stackPadCountOps.map Assignment.instr
  let body := stackPaddingCode (pre.length+3) (pre.length+127)
  have len : count.length=3 := rfl
  constructor
  · intro j hj
    have h := inline_append pre count (body++post) j (len ▸ hj)
    simpa only [recordPaddingCode,count,body,List.append_assoc,List.getElem?_map] using h
  · have h := stack_padding_append (pre++count) post (pre.length+127)
    rw [List.length_append,len] at h
    simpa only [recordPaddingCode,count,List.append_assoc] using h

theorem folded_slots_length (k N depth : ℕ) (xs : List (ℕ×ℕ)) :
    let q := xs.foldl (slotsRead k N) (emptySlotStack k N depth)
    (q.1++[q.2]).length=depth+1 := by
  intro q
  have eqn := slots_fold k N depth xs (pipeInit (pack k N (0,0)) depth)
  rw [slots_init] at eqn
  change q=_ at eqn
  simp only [List.length_append,List.length_cons,List.length_nil]
  rw [eqn,(slots_layout _ _).1]

theorem pad_counted_record {Q : Program} {w k N base start entry : ℕ}
    (code : RecordPaddingAt Q entry) (tape : ℕ→BitVec w) (xs : List (ℕ×ℕ))
    (good : ∀ z∈xs,IsCounter k z) (mass : (xs.map val).sum≤ N)
    (safe : 36≤ base) (sign : slotBits k N+1≤ w) (nFit : N<2^w)
    (head flags : List Bool) :
    let depth := Nat.clog 2 xs.length
    let width := slotBits k N
    let bank := start+head.length
    let last := bank+depth*width
    let stack := fun (zs : List (ℕ×ℕ))=> zs.foldl (slotsRead k N) (emptySlotStack k N depth)
    let fields := fun zs=> counterFields width ((stack zs).1++[(stack zs).2])
    let padded := xs++List.replicate (2^depth-xs.length) (0,0)
    let arena := stackSpan w base bank last∪{32,34,35}
    ∀ c : Config w, c.pc=entry → PadParameters w k base bank width depth c → (c.mem 33).toNat=xs.length →
      HeaderImage c base start (head++(fields xs++flags)) →
      2*max 1 xs.length<2^w → 2*depth<2^w → last<2^w → base+last/w+1<2^w →
      ∃ t,let d := run Q tape c t
        d.pc=entry+127 ∧ PadParameters w k base bank width depth d ∧
        HeaderImage d base start (head++(fields padded++flags)) ∧
        d.input=c.input ∧ d.output=c.output ∧ d.coinPos=c.coinPos ∧
        (∀ j,j< bank ∨ last+width≤ j → readBit d.mem base j=readBit c.mem base j) ∧
        (∀ j∉arena,d.mem j=c.mem j) ∧ ∀ s≤ t,(run Q tape c s).written⊆c.written∪arena := by
  intro depth width bank last stack fields padded arena c pc params count old arityFit depthFit cursorFit heapFit
  let z : Config w := {c with written:=∅}
  let a := run Q tape z 3
  obtain ⟨locA,num,countFit,inA,outA,hA,frameA,writesA⟩ := stack_padding_count (r:=xs.length) tape z
    (fun j hj=> by rw [show z.pc=entry from pc]; exact code.count j hj) params.height count arityFit
  have site : a.pc=entry+3 := locA.trans (congrArg (·+3) pc)
  have same (i : ℕ) (hi : i≠34) : (a.mem i).toNat=(c.mem i).toNat := congrArg BitVec.toNat (frameA i hi)
  have paramsA : PadParameters w k base bank width depth a :=
    ⟨(same 30 (by decide)).trans params.start,(same 31 (by decide)).trans params.height,
      (same 23 (by decide)).trans params.radix,(same 25 (by decide)).trans params.ww,
      (same 26 (by decide)).trans params.area,(same 27 (by decide)).trans params.field,
      (same 28 (by decide)).trans params.precision⟩
  have oldA : HeaderImage a base start (head++(fields xs++flags)) := by
    intro j hj
    apply Eq.trans _ (old j hj)
    unfold readBit
    apply congrArg (fun v : BitVec w=> v.getLsbD ((start+j)%w))
    apply frameA
    have ge := safe.trans (Nat.le_add_right base ((start+j)/w))
    omega
  have src : SlotsAt a.mem base bank width ((stack xs).1++[(stack xs).2]) :=
    (counter_fields_image a _).mp ((header_image_append_iff a _ _).mp
      ((header_image_append_iff a head _).mp oldA).2).1
  obtain ⟨t,pcD,next,inD,outD,hD,paramsD,exterior,wrD⟩ := concrete_padding_loop code.loop tape sign safe
    nFit depthFit cursorFit heapFit _ (stack xs) a site paramsA num countFit src
      (pad_domain_after_children k N xs (group_slot_trace k N xs good mass))
  let d := run Q tape a t
  have out : SlotsAt d.mem base bank width ((stack padded).1++[(stack padded).2]) := by
    simpa only [stack,padded,List.foldl_append] using next
  have finalImage : HeaderImage d base start (head++(fields padded++flags)) := by
    apply counter_record_slot_patch a d head flags _ _ ((folded_slots_length k N depth padded).trans
      (folded_slots_length k N depth xs).symm) oldA out
    intro j hj
    apply exterior j
    simpa only [folded_slots_length,Nat.succ_mul,Nat.add_assoc,bank] using hj
  have low : ({34}:Finset ℕ)⊆arena := Finset.singleton_subset_iff.mpr (Finset.mem_union_right _ (by decide))
  have initial : a.written⊆arena := writesA.le.trans (show insert 34 z.written⊆arena from low)
  have clean : (run Q tape z (3+t)).written⊆arena := by
    rw [run_add]
    exact (wrD t le_rfl).trans (Finset.union_subset initial (Finset.Subset.refl _))
  have zero : withPriorWrites c.written z=c := by simp [withPriorWrites,z]
  have sameRun (s : ℕ) : run Q tape c s=withPriorWrites c.written (run Q tape z s) := by
    simpa only [zero] using run_prior Q tape c.written z s
  refine ⟨3+t,?_⟩
  dsimp only
  rw [sameRun,run_add]
  obtain ⟨s0,s1,s2,s3,s4,s5,s6⟩ := paramsD
  refine ⟨pcD,⟨s0,s1,s2,s3,s4,s5,s6⟩,finalImage,inD.trans inA,outD.trans outA,hD.trans hA,?_,?_,?_⟩
  · intro j out
    apply (exterior j out).trans
    unfold readBit
    apply congrArg (fun v : BitVec w=> v.getLsbD (j%w))
    apply frameA
    have ge:=safe.trans (Nat.le_add_right base (j/w));omega
  · intro j hj
    change d.mem j=c.mem j
    have h := run_mem_of_unwritten Q tape z (3+t) j (fun hz=> hj (clean hz))
    rw [run_add] at h
    exact h
  · intro s hs
    rw [sameRun]
    exact Finset.union_subset (((run_written_mono Q tape z hs).trans clean).trans Finset.subset_union_right)
      Finset.subset_union_left

end ExactPatternStream.CounterProof
end

/- Stage.ShortRecordCallCode -/
section
namespace ExactPatternStream.ImplementationProof
open DynBrooks MachineProof HashProof CounterProof

theorem record_move {w : ℕ} {Q : Program} (tape : ℕ→BitVec w) (c : Config w) (dst src : ℕ)
    (site : Q[c.pc]?=some (.bor dst src src)) :
    let d := run Q tape c 1
    d.pc=c.pc+1 ∧ d.mem dst=c.mem src ∧ (∀ x,x≠dst→d.mem x=c.mem x) ∧
    d.input=c.input ∧ d.output=c.output ∧ d.coinPos=c.coinPos ∧ d.written=insert dst c.written := by
  dsimp only
  rw [run_succ,run_zero,step,site]
  simp [Config.assign]
  exact fun x hx=> Function.update_of_ne hx _ _

end ExactPatternStream.ImplementationProof
end

/- Stage.EmittedLastChild -/
section
namespace ExactPatternStream.ImplementationProof
open CounterProof SoundProof CompletenessProof

theorem emitted_child_word_bounds {σ w exponent : ℕ} (P T : List (Fin σ)) (seed : Seeds σ P.length)
    (hm : 1≤ P.length) (hmn : P.length≤ T.length) (short : T.length≤2*P.length) (hn : 3≤ T.length)
    (alphabet : σ≤ T.length^exponent) (word : 2*(64*(exponent+1)+33)*ell T.length≤ w)
    (j : ℕ) (live : j< topIndex (seededBuild P T seed)) :
    let L := lvl (seededBuild P T seed) j
    let g := L.c+2
    let n := T.length
    levelBits σ P.length L.i≤ w ∧ hashB σ P.length≤ w ∧ slotBits (kCnt σ P.length) n+1≤ w ∧
    n<2^w ∧ 4*P.length<2^w ∧ 2*Nat.clog 2 g<2^w := by
  intro L g n
  have nonempty : 1≤ σ := (Nat.zero_le _).trans_lt (P[0]'hm).isLt
  have f0 := (MachineProof.seeded_label_word_fits exponent n P.length σ L.i hmn hn short nonempty alphabet).trans word
  have f1 := (MachineProof.seeded_label_word_fits exponent n P.length σ (j+1) hmn hn short nonempty alphabet).trans word
  have hash : hashB σ P.length≤ w := by simp [levelBits] at f1; omega
  have slot := (counter_slot_width_fit exponent n P.length σ hmn alphabet).1.trans word
  have size : L.P.length≤ P.length+1 := by
    simpa [L,seededBuild,rawStr] using (dimensions (seededF seed) (rawStr P) (rawStr T) j live.le).2.2
  have ar : g≤ n+1 := (adjacent (seededF seed) (rawStr P) (rawStr T) j live).span.trans
    (size.trans (Nat.succ_le_succ hmn))
  have low : Nat.clog 2 g≤ g := Nat.clog_le_of_le_pow Nat.lt_two_pow_self.le
  have ep := MainProof.ell_pos n
  have four : 4*ell n≤ w := (Nat.mul_le_mul_right (ell n) (show 4≤2*(64*(exponent+1)+33) by omega)).trans word
  have cap : n+1≤2^ell n := MainProof.lt_pow_ell n
  have big : 4*(n+1)<2^w := by
    calc
      4*(n+1)≤4*2^ell n := Nat.mul_le_mul_left _ cap
      _ = 2^(ell n+2) := by rw [Nat.pow_add,Nat.mul_comm]
      _ < 2^w := Nat.pow_lt_pow_right (by decide) (by omega)
  exact ⟨f0,hash,slot,by omega,by omega,by omega⟩

end ExactPatternStream.ImplementationProof
end

/- Stage.ShortGroupReset -/
section
namespace ExactPatternStream.ImplementationProof
open DynBrooks MachineProof HashProof CounterProof PackedRAM

theorem reset_counter_alpha {P : Program} {w base bank width depth : ℕ} (ω : ℕ→BitVec w)
    (a : Config w) (placed : ∀ j<36,P[a.pc+j]?=shortResetTail[j]?) (safe : 48≤ base)
    (word : (a.mem 25).toNat=w) (heap : (a.mem 26).toNat=base) (size : (a.mem 27).toNat=width)
    (off : (a.mem 30).toNat=bank) (height : (a.mem 31).toNat=depth) (fits : width+3≤ w) :
    let root:=bank+depth*width
    let cells:=putFieldCells base root w∪{42}
    root<2^w → base+root/w+1<2^w →
    let d:=run P ω a 36
    d.pc=a.pc+36 ∧ d.mem 1=a.mem 1 ∧
      (∀ j,readBit d.mem base j=if root≤ j ∧ j< root+width+3 then decide (j=root) else readBit a.mem base j) ∧
      d.input=a.input ∧ d.output=a.output ∧ d.coinPos=a.coinPos ∧
      (∀ j,j∉cells→d.mem j=a.mem j) ∧ ∀ s≤36,(run P ω a s).written⊆a.written∪cells := by
  intro root cells room cap
  let b:=run P ω a 9
  have st (j : ℕ) (hj : j<9) : P[a.pc+j]?=shortResetArgs[j]?.map Assignment.instr := by
    rw [placed _ (by omega),shortResetTail,List.append_assoc,List.getElem?_append_left (by simpa [shortResetArgs] using hj),List.getElem?_map]
  obtain ⟨pcB,mem,inB,outB,coinB,wrB⟩:=reg_circuit P ω shortResetArgs a st
  change b.mem=regEval shortResetArgs a.mem at mem
  have low : regCells shortResetArgs⊆Finset.range 16∪{42} := by decide
  have far (j : ℕ) (ge : 16≤ j) (other : j≠42) : b.mem j=a.mem j := by
    rw [mem]
    exact regEval_preserves _ _ _ (fun h=> by simpa [Finset.mem_range,Nat.not_lt.mpr ge,other] using low h)
  have cast {u v : ℕ} (eqn : (a.mem u).toNat=v) : a.mem u=BitVec.ofNat w v := by rw [←eqn];simp
  have actual : (a.mem 31*a.mem 27+a.mem 30).toNat=root := by
    rw [cast height,cast size,cast off,←BitVec.ofNat_mul,←BitVec.ofNat_add,BitVec.toNat_ofNat,Nat.add_comm,
      Nat.mod_eq_of_lt room]
  have three : (a.mem 27+1+1+1).toNat=width+3 := by
    have lim := fits.trans_lt Nat.lt_two_pow_self
    rw [cast size,show (1:BitVec w)=BitVec.ofNat w 1 from rfl,←BitVec.ofNat_add,←BitVec.ofNat_add,←BitVec.ofNat_add,
      BitVec.toNat_ofNat,Nat.mod_eq_of_lt lim]
  have addr : (b.mem 1).toNat=root := by rw [mem]; simpa [shortResetArgs,regEval,Assignment.apply,RegOp.eval] using actual
  have ww : (b.mem 2).toNat=w := by rw [mem]; simpa [shortResetArgs,regEval,Assignment.apply,RegOp.eval] using word
  have hh : (b.mem 3).toNat=base := by rw [mem]; simpa [shortResetArgs,regEval,Assignment.apply,RegOp.eval] using heap
  have field : (b.mem 4).toNat=width+3 := by rw [mem]; simpa [shortResetArgs,regEval,Assignment.apply,RegOp.eval] using three
  have digit : b.mem 15=1 := by rw [mem]; simp [shortResetArgs,regEval,Assignment.apply,RegOp.eval]
  have saved : b.mem 42=a.mem 1 := by rw [mem]; simp [shortResetArgs,regEval,Assignment.apply,RegOp.eval]
  have body (j : ℕ) (hj : j<26) : P[a.pc+9+j]?=putFieldCode[j]? := by
    rw [Nat.add_assoc,placed (9+j) (by omega)]
    change (shortResetArgs.map Assignment.instr++(putFieldCode++[Instr.bor 1 42 42]))[9+j]?=_
    rw [List.getElem?_append_right (by change 9≤9+j; omega)]
    change (putFieldCode++[Instr.bor 1 42 42])[9+j-9]?=_
    rw [Nat.add_sub_cancel_left,List.getElem?_append_left (by exact hj)]
  let e:=run P ω b 26
  obtain ⟨pcE,inE,outE,coinE,bits,preserve,writes⟩:=
    inline_packed_field_store body ω b pcB (by omega) fits addr ww hh field (by omega) cap
  have restore : P[e.pc]?=some (.bor 1 42 42) := by rw [show e.pc=a.pc+35 from pcE,placed 35 (by decide)];rfl
  obtain ⟨pcD,restored,keepD,inD,outD,coinD,wD⟩:=record_move ω e 1 42 restore
  let d:=run P ω e 1
  have hi := safe.trans (Nat.le_add_right base (root/w))
  have no42 : 42∉putFieldCells base root w := by
    simp only [putFieldCells,Finset.mem_union,Finset.mem_range,Finset.mem_insert,Finset.mem_singleton,not_or];omega
  have core : Finset.range 16⊆cells := Finset.subset_union_left.trans Finset.subset_union_left
  have cover : regCells shortResetArgs⊆cells := low.trans (Finset.union_subset core Finset.subset_union_right)
  have writeB : b.written⊆a.written∪cells := wrB.le.trans (Finset.union_subset_union_right cover)
  have writeE : e.written⊆a.written∪cells := (writes 26 le_rfl).trans
    (Finset.union_subset writeB (Finset.subset_union_left.trans Finset.subset_union_right))
  have finalWrites : d.written⊆a.written∪cells := by
    change d.written=insert 1 e.written at wD
    rw [wD,Finset.insert_subset_iff]; exact ⟨Finset.mem_union_right _ (core (by decide)),writeE⟩
  have total : run P ω a 36=d := by change run P ω a (9+(26+1))=_;rw [run_add,run_add]
  dsimp only
  rw [total]
  refine ⟨pcD.trans (congrArg (·+1) pcE),restored.trans ((preserve _ no42).trans saved),?_,
    inD.trans (inE.trans inB),outD.trans (outE.trans outB),coinD.trans (coinE.trans coinB),?_,
    fun j hj=>(run_written_mono P ω a hj).trans (total ▸ finalWrites)⟩
  · intro j
    have ge:=safe.trans (Nat.le_add_right base (j/w))
    have x : readBit d.mem base j=readBit e.mem base j := by unfold readBit;rw [keepD _ (by omega)]
    have y : readBit b.mem base j=readBit a.mem base j := by unfold readBit;rw [far _ (by omega) (by omega)]
    rw [x,bits,y,digit]
    change (if root≤ j ∧ j< root+(width+3) then (1:BitVec w).getLsbD (j-root) else _) =
      (if root≤ j ∧ j< root+width+3 then decide (j=root) else _)
    rw [Nat.add_assoc root width 3]
    by_cases inside : root≤ j ∧ j< root+(width+3)
    · rw [if_pos inside,if_pos inside]
      change ((1:BitVec w).toNat).testBit (j-root)=_
      have one : (1:BitVec w).toNat=1 := BitVec.toNat_one (by omega : 0< w)
      rw [one]
      apply Bool.eq_iff_iff.mpr
      rw [Nat.testBit_one_eq_true_iff_self_eq_zero,decide_eq_true_eq]
      omega
    · rw [if_neg inside,if_neg inside]
  · intro j hj
    have split : j∉putFieldCells base root w ∧ j≠42 := by simpa only [cells,Finset.mem_union,not_or,Finset.mem_singleton] using hj
    have ge : 16≤ j := by by_contra! h; exact hj (core (Finset.mem_range.mpr h))
    exact (keepD _ (by omega)).trans ((preserve _ split.1).trans (far _ ge split.2))

end ExactPatternStream.ImplementationProof
end

/- Stage.ShortGroupResetImage -/
section
namespace ExactPatternStream.ImplementationProof
open DynBrooks MachineProof GroupReader HashProof CounterProof PackedRAM

theorem reset_record_tail_image {w start base width oldRoot : ℕ} (a d : Config w) (left : List Bool)
    (q : AlphaState) (done spare : Bool) (nonempty : 0< width)
    (image : HeaderImage a base start (left++(counterField width oldRoot++List.ofFn (counterAlphaFlags q done spare)))) :
    let root := start+left.length
    (∀ j,readBit d.mem base j=if root≤ j ∧ j< root+width+3 then decide (j=root) else readBit a.mem base j) →
    HeaderImage d base start (left++(counterField width 1++List.ofFn (counterAlphaFlags none done spare))) := by
  intro root writes
  obtain ⟨head,tail⟩ := (header_image_append_iff ..).mp image
  obtain ⟨_,flags⟩ := (header_image_append_iff ..).mp tail
  have len (digit : ℕ) : (counterField width digit).length=width := List.length_ofFn
  apply (header_image_append_iff ..).mpr
  refine ⟨?_,(header_image_append_iff ..).mpr ⟨?_,?_⟩⟩
  · intro j hj
    rw [writes,if_neg (by dsimp [root];omega)]
    exact head j hj
  · intro j hj
    rw [len] at hj
    change readBit d.mem base (root+j)=_
    rw [writes,if_pos (by omega)]
    have bit : (1:ℕ).testBit j=decide (j=0) := by
      apply Bool.eq_iff_iff.mpr
      simpa only [decide_eq_true_eq] using (Nat.testBit_one_eq_true_iff_self_eq_zero (i:=j))
    simp [counterField,List.getElem?_ofFn,hj,bit]
  · intro j hj
    simp only [List.length_ofFn] at hj
    rw [len]
    change readBit d.mem base (root+width+j)=_
    rw [writes]
    by_cases low : j<3
    · rw [if_pos (by omega),decide_eq_false (by omega)]
      interval_cases j <;> rfl
    · rw [if_neg (by omega)]
      have val := flags j (by simpa only [List.length_ofFn] using hj)
      rw [len] at val
      interval_cases j <;> first | contradiction | exact val | omega

end ExactPatternStream.ImplementationProof
end

/- Stage.CounterFixedDepth -/
section
namespace ExactPatternStream.CounterProof

theorem round_counter_val (k : ℕ) (z : ℕ × ℕ) (good : IsCounter k z) :
    roundK k (val z) = z := by
  obtain ⟨m,s⟩ := z
  obtain ⟨bound,low⟩ := good
  change m < 2^(k+1) at bound
  change (m < 2^k → s=0) at low
  by_cases zero : m=0
  · subst m
    rw [low (Nat.two_pow_pos k)]
    simp [roundK,val]
  by_cases sexp : s=0
  · subst s
    have logsmall := Nat.log_lt_of_lt_pow zero bound
    simp [roundK,val,zero,show Nat.log 2 m-k=0 by omega]
  have bottom : 2^k ≤ m := Nat.le_of_not_gt (fun h=> sexp (low h))
  have hp := Nat.two_pow_pos s
  have logeq : Nat.log 2 (m*2^s) = k+s := by
    apply Nat.log_eq_of_pow_le_of_lt_pow
    · rw [pow_add]
      exact Nat.mul_le_mul_right _ bottom
    · rw [show k+s+1=k+1+s by omega,pow_add]
      exact Nat.mul_lt_mul_of_pos_right bound hp
  have pos := Nat.mul_pos (Nat.pos_of_ne_zero zero) hp
  simp [roundK,val,pos.ne',logeq,Nat.add_sub_cancel_left,Nat.mul_div_cancel _ hp]

private theorem lemma92CounterFixedDepth_merge_append_even (k : ℕ) (xs ys : List (ℕ×ℕ)) (even : xs.length % 2=0) :
    mergePairs k (xs++ys) = mergePairs k xs ++ mergePairs k ys := by
  induction xs using List.twoStepInduction with
  | nil => rfl
  | singleton x => simp at even
  | cons_cons x y xs ih =>
    simp only [List.length_cons] at even
    simp [mergePairs,ih (by omega)]

private theorem lemma92CounterFixedDepth_merge_zero_pairs (k n : ℕ) :
    mergePairs k (List.replicate (n*2) (0,0)) = List.replicate n (0,0) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    simp [Nat.succ_mul,List.replicate_succ,mergePairs,val,roundK,ih]

private theorem lemma92CounterFixedDepth_collapse_trailing_zero_blocks (k t : ℕ) (xs : List (ℕ×ℕ)) (n : ℕ)
    (len : xs.length = 2^t) :
    (mergePairs k)^[t] (xs++List.replicate ((2^t)*n) (0,0)) =
      (mergePairs k)^[t] xs ++ List.replicate n (0,0) := by
  induction t generalizing xs with
  | zero => simp
  | succ t ih =>
    have two : xs.length = 2^t*2 := len.trans (pow_succ ..)
    have half : (mergePairs k xs).length = 2^t := by rw [merge_len,two]; omega
    simp only [Function.iterate_succ_apply]
    rw [lemma92CounterFixedDepth_merge_append_even _ _ _ (by omega),show 2^(t+1)*n=(2^t*n)*2 by rw [pow_succ]; ring,
      lemma92CounterFixedDepth_merge_zero_pairs,ih _ half]

private theorem lemma92CounterFixedDepth_collapse_to_one (k t : ℕ) (xs : List (ℕ×ℕ)) (len : xs.length=2^t) :
    ((mergePairs k)^[t] xs).length = 1 := by
  induction t generalizing xs with
  | zero => simpa using len
  | succ t ih =>
    rw [Function.iterate_succ_apply]
    apply ih
    rw [merge_len,len,pow_succ]
    omega

theorem fixed_depth_sum (k : ℕ) (xs : List (ℕ×ℕ)) (good : ∀ z∈xs, IsCounter k z)
    (t : ℕ) (deep : Nat.clog 2 xs.length ≤ t) :
    (mergePairs k)^[t] (xs ++ List.replicate (2^t-xs.length) (0,0)) = [sumK k xs] := by
  have legal := (sum_spec k xs good).1
  induction t, deep using Nat.le_induction with
  | base =>
    let d := Nat.clog 2 xs.length
    let ys := xs ++ List.replicate (2^d-xs.length) ((0,0) : ℕ×ℕ)
    have cap : xs.length ≤ 2^d := Nat.le_pow_clog (by decide) _
    have len : ys.length=2^d := by simp [ys]; omega
    obtain ⟨z,hz⟩ := List.length_eq_one_iff.mp (lemma92CounterFixedDepth_collapse_to_one k d ys len)
    change (mergePairs k)^[d] ys = [((mergePairs k)^[d] ys).headD (0,0)]
    rw [hz]; rfl
  | succ t deep ih =>
    let ys := xs ++ List.replicate (2^t-xs.length) ((0,0) : ℕ×ℕ)
    have cap := (Nat.le_pow_clog (by decide : 1<2) xs.length).trans
      (Nat.pow_le_pow_right (by decide) deep)
    have len : ys.length=2^t := by simp [ys]; omega
    have pad : xs ++ List.replicate (2^(t+1)-xs.length) (0,0) =
        ys ++ List.replicate (2^t) (0,0) := by
      dsimp only [ys]
      rw [show 2^(t+1)-xs.length=(2^t-xs.length)+2^t by rw [pow_succ]; omega,
        List.replicate_add,List.append_assoc]
    have zeros := lemma92CounterFixedDepth_collapse_trailing_zero_blocks k t ys 1 len
    simp only [Nat.mul_one] at zeros
    rw [pad,Function.iterate_succ_apply',zeros]
    change (mergePairs k)^[t] ys = [sumK k xs] at ih
    rw [ih]
    change [roundK k (val (sumK k xs) + 0)] = [sumK k xs]
    rw [Nat.add_zero,round_counter_val k _ legal]

theorem fixed_depth_slots_sumK (k N t : ℕ) (xs : List (ℕ×ℕ))
    (good : ∀ z∈xs,IsCounter k z) (cap : (xs.map val).sum≤ N)
    (deep : Nat.clog 2 xs.length ≤ t) :
    let padded:=xs++List.replicate (2^t-xs.length) (0,0)
    let q:=padded.foldl (slotsRead k N) (List.replicate t 0,cellDigit (pack k N (0,0)))
    decodeDigit k q.2=sumK k xs := by
  let padded:=xs++List.replicate (2^t-xs.length) ((0,0) : ℕ×ℕ)
  have bound := (Nat.le_pow_clog (by decide : 1<2) xs.length).trans
      (Nat.pow_le_pow_right (by decide) deep)
  have len : padded.length=2^t := by simp [padded]; omega
  have valid : ∀ z∈padded,IsCounter k z := by
    intro z hz
    rcases List.mem_append.mp hz with h|h
    · exact good z h
    · rw [(List.mem_replicate.mp h).2]; simp [IsCounter]
  have total : (padded.map val).sum≤ N := by simpa [padded,val] using cap
  dsimp only
  change decodeDigit k (padded.foldl (slotsRead k N) (List.replicate t 0,cellDigit (pack k N (0,0)))).2=_
  rw [←slots_init,slots_fold,slots_output,decode_cell,pipeline_reads k N t padded len valid total,
    fixed_depth_sum k xs good t deep]
  rfl

end ExactPatternStream.CounterProof
end

/- Stage.CounterRootDigit -/
section
namespace ExactPatternStream.CounterProof

private theorem lemma92CounterRootDigit_pack_unpack_cell {k N : ℕ} (x : Cell k N) : pack k N (unpack x)=x := by
  apply Prod.ext <;> apply Fin.ext
  · exact Nat.mod_eq_of_lt x.1.isLt
  · exact Nat.mod_eq_of_lt x.2.isLt

theorem fixed_depth_root_digit (k N t : ℕ) (xs : List (ℕ×ℕ))
    (valid : ∀ z∈xs, IsCounter k z) (mass : (xs.map val).sum≤ N)
    (deep : Nat.clog 2 xs.length≤ t) :
    let padded:=xs++List.replicate (2^t-xs.length) (0,0)
    let q:=padded.foldl (slotsRead k N) (List.replicate t 0,cellDigit (pack k N (0,0)))
    q.2=cellDigit (pack k N (sumK k xs)) := by
  intro padded q
  let s:=(padded.map (pack k N)).foldl (pipeStep (cellMerge k N) t)
    (pipeInit (pack k N (0,0)) t)
  have layout := slots_fold k N t padded (pipeInit (pack k N (0,0)) t)
  rw [slots_init] at layout
  change q=slotsOf t s at layout
  have out : q.2=cellDigit (pipeOut t s) := (congrArg Prod.snd layout).trans (slots_output t s)
  have h := fixed_depth_slots_sumK k N t xs valid mass deep
  change decodeDigit k q.2=sumK k xs at h
  rw [out,decode_cell] at h
  rw [out,←h,lemma92CounterRootDigit_pack_unpack_cell]

end ExactPatternStream.CounterProof
end

/- Stage.CounterRootHandoff -/
section
namespace ExactPatternStream.CounterProof
open DynBrooks MachineProof HashProof PackedRAM

theorem read_group_root_digit {Q : Program} {w k N off base origin depthReg : ℕ}
    (ω : ℕ → BitVec w) (xs : List (ℕ×ℕ)) (t : ℕ)
    (good : ∀ z∈xs, IsCounter k z) (mass : (xs.map val).sum≤ N) (deep : Nat.clog 2 xs.length≤ t) :
    let padded := xs++List.replicate (2^t-xs.length) (0,0)
    let q := padded.foldl (slotsRead k N) (emptySlotStack k N t)
    let width := slotBits k N
    let pos := off+t*width
    ∀ c : Config w,
      (∀ j<5, Q[c.pc+j]?=(stackRootReadOps origin depthReg)[j]?.map Assignment.instr) →
      (∀ j<16, Q[c.pc+5+j]?=getFieldCode[j]?) →
      30≤ origin → 30≤ base → SlotsAt c.mem base off width (q.1++[q.2]) →
      0< w → width≤ w → (c.mem origin).toNat=off → (c.mem depthReg).toNat=t →
      (c.mem 25).toNat=w → (c.mem 26).toNat=base → (c.mem 27).toNat=width →
      pos<2^w → base+pos/w+1<2^w →
      let d := run Q ω c 21
      d.pc=c.pc+21 ∧ (d.mem 7).toNat=cellDigit (pack k N (sumK k xs)) ∧
      d.input=c.input ∧ d.output=c.output ∧ d.coinPos=c.coinPos ∧
      (∀ i, 11 ≤ i → d.mem i=c.mem i) ∧
      ∀ s≤21,(run Q ω c s).written ⊆ c.written ∪ Finset.range 11 := by
  intro padded q width pos c setup fetch src safe image hw field offAt depthAt wordAt areaAt fieldAt fit cap
  let s := (padded.map (pack k N)).foldl (pipeStep (cellMerge k N) t)
    (pipeInit (pack k N (0,0)) t)
  have layout := slots_fold k N t padded (pipeInit (pack k N (0,0)) t)
  rw [slots_init] at layout
  change q=slotsOf t s at layout
  have len := (slots_layout t s).1
  rw [←layout] at len
  have root := fixed_depth_root_digit k N t xs good mass deep
  change q.2=cellDigit (pack k N (sumK k xs)) at root
  have bound : q.2<2^width := root ▸ digit_bounded _
  obtain ⟨pc,read,inp,out,coin,frame,writes⟩ := stack_read_result ω c q.1 setup fetch src safe image
    bound hw field offAt (depthAt.trans len.symm) wordAt areaAt fieldAt (by rwa [len]) (by rwa [len])
  exact ⟨pc,read.trans root,inp,out,coin,frame,fun _ h => (run_written_mono Q ω c h).trans writes⟩

end ExactPatternStream.CounterProof
end

/- Stage.StackPublishRoot -/
section
namespace ExactPatternStream.CounterProof
open DynBrooks MachineProof SoundProof PackedRAM HashProof

theorem read_publish_root {Q : Program} {w σ m i N base off origin depthReg : ℕ}
    (ω : ℕ→BitVec w) (xs : List (ℕ×ℕ)) (t : ℕ) (y : List Bool) (flag : Bool)
    (good : ∀ z∈xs,IsCounter (kCnt σ m) z) (mass : (xs.map val).sum≤ N)
    (deep : Nat.clog 2 xs.length≤ t)
    (legal : Coded σ m (i+1) (.node y (sumK (kCnt σ m) xs) flag))
    (room : levelBits σ m (i+1)≤ w) :
    let k := kCnt σ m
    let padded := xs++List.replicate (2^t-xs.length) (0,0)
    let q := padded.foldl (slotsRead k N) (emptySlotStack k N t)
    let width := slotBits k N
    let pos := off+t*width
    ∀ c : Config w,
      (∀ j<5,Q[c.pc+j]?=(stackRootReadOps origin depthReg)[j]?.map Assignment.instr) →
      (∀ j<16,Q[c.pc+5+j]?=getFieldCode[j]?) →
      (∀ j<10,Q[c.pc+21+j]?=parentPublishOps[j]?.map Assignment.instr) →
      30≤ origin → 30≤ base → SlotsAt c.mem base off width (q.1++[q.2]) → 0< w → width≤ w →
      (c.mem origin).toNat=off → (c.mem depthReg).toNat=t → (c.mem 25).toNat=w →
      (c.mem 26).toNat=base → (c.mem 27).toNat=width → pos<2^w → base+pos/w+1<2^w →
      (c.mem 23).toNat=2^(k+1) → (c.mem 38).toNat=expBits σ m →
      (c.mem 41).toNat=(BitVec.ofBoolListBE y).toNat → (c.mem 44).toNat=flag.toNat →
      let d := run Q ω c 31
      d.pc=c.pc+31 ∧ d.mem 37=packedLabelWord w σ m (i+1) (.node y (sumK k xs) flag) ∧
      d.input=c.input ∧ d.output=c.output ∧ d.coinPos=c.coinPos ∧
      (∀ j∉insert 37 (Finset.range 17),d.mem j=c.mem j) ∧
      ∀ s≤31,(run Q ω c s).written⊆c.written∪insert 37 (Finset.range 17) := by
  intro k padded q width pos c setup fetch emit src safe image hw field start height word area wid fit cap
    radix exponent hash bit
  let a := run Q ω c 21
  obtain ⟨pc,digit,inp,out,coin,keep,used⟩ := read_group_root_digit ω xs t good mass deep c setup fetch
    src safe image hw field start height word area wid fit cap
  have spec := sum_spec k xs good
  have decoded : decodeDigit k (a.mem 7).toNat=sumK k xs := by
    rw [show (a.mem 7).toNat=cellDigit (pack k N (sumK k xs)) from digit,decode_cell]
    exact unpack_pack spec.1 (spec.2.1.trans mass)
  have occupied : 0<(a.mem 7).toNat := by
    rw [show (a.mem 7).toNat=cellDigit (pack k N (sumK k xs)) from digit]
    simp [cellDigit]
  obtain ⟨after,emitted,inpA,outA,coinA,keepA,wrote⟩ := publish_parent_word ω a y (sumK k xs) flag
    (by rwa [show a.pc=c.pc+21 from pc]) legal room occupied decoded
    ((congrArg BitVec.toNat (keep 23 (by decide))).trans radix)
    ((congrArg BitVec.toNat (keep 38 (by decide))).trans exponent)
    ((congrArg BitVec.toNat (keep 41 (by decide))).trans hash)
    ((congrArg BitVec.toNat (keep 44 (by decide))).trans bit)
  have first : Finset.range 11 ⊆ insert 37 (Finset.range 17) := by decide
  have second : ({10,11,14,16,37}:Finset ℕ) ⊆ insert 37 (Finset.range 17) := by decide
  dsimp only
  have clocks : 31=21+10 := by decide
  rw [clocks,run_add]
  refine ⟨after.trans (congrArg (·+10) pc),emitted,inpA.trans inp,outA.trans out,coinA.trans coin,?_,?_⟩
  · intro j hj
    apply (keepA j (fun h=> hj (second h))).trans
    apply keep
    by_contra! h
    exact hj (first (Finset.mem_range.mpr h))
  · intro s hs
    apply (run_written_mono Q ω c hs).trans
    rw [run_add,wrote]
    exact Finset.union_subset ((used 21 le_rfl).trans (Finset.union_subset_union_right first))
      (second.trans Finset.subset_union_right)

end ExactPatternStream.CounterProof
end

/- Stage.CounterStackReuse -/
section
namespace ExactPatternStream.CounterProof
open DynBrooks MachineProof PackedRAM HashProof

private theorem lemma92CounterStackReuse_pair_length_even {C : Type} (f : C → C → C) (xs : List C)
    (even : xs.length % 2 = 0) : (pairs f xs).length * 2 = xs.length := by
  induction xs using List.twoStepInduction with
  | nil => rfl
  | singleton x => simp at even
  | cons_cons x y xs ih =>
    simp only [List.length_cons] at even
    have h := ih (by omega)
    simp only [pairs,List.length_cons]
    omega

theorem pipe_full_block {C : Type} (f : C → C → C) (d : C) (t : ℕ)
    (xs : List C) (len : xs.length = 2^t) :
    ∃ root, xs.foldl (pipeStep f t) (pipeInit d t) = pipeInit root t := by
  induction t generalizing xs with
  | zero => exact ⟨_,rfl⟩
  | succ t ih =>
    have two : xs.length = 2^t * 2 := len.trans (pow_succ ..)
    have even : xs.length % 2 = 0 := by omega
    have half := lemma92CounterStackReuse_pair_length_even f xs even
    obtain ⟨root,h⟩ := ih (pairs f xs) (by omega)
    refine ⟨root,?_⟩
    exact (pipe_even f t xs even (pipeInit d t)).trans
      (congrArg (fun r : Pipe C t => ((none : Option C),r)) h)

theorem padded_group_slots_empty (k N : ℕ) (xs : List (ℕ × ℕ)) :
    let t := Nat.clog 2 xs.length
    let padded := xs ++ List.replicate (2^t-xs.length) (0,0)
    let q := padded.foldl (slotsRead k N) (List.replicate t 0,cellDigit (pack k N (0,0)))
    q.1 = List.replicate t 0 := by
  let t := Nat.clog 2 xs.length
  let padded := xs ++ List.replicate (2^t-xs.length) ((0,0) : ℕ × ℕ)
  have bound : xs.length ≤ 2^t := Nat.le_pow_clog (by decide) _
  have len : (padded.map (pack k N)).length = 2^t := by simp [padded]; omega
  obtain ⟨root,e⟩ := pipe_full_block (cellMerge k N) (pack k N (0,0)) t _ len
  change (padded.foldl (slotsRead k N) (List.replicate t 0,cellDigit (pack k N (0,0)))).1 = _
  rw [←slots_init,slots_fold,e,slots_init]

end ExactPatternStream.CounterProof
end

/- Stage.LongChildProtectedFinish -/
section
namespace ExactPatternStream.HashProof
open DynBrooks MachineProof PackedRAM ImplementationProof SoundProof

set_option maxRecDepth 6000
set_option maxHeartbeats 1200000

theorem long_hash_finish_length (entry : ℕ) : (longChildHashFinishCode entry).length=807 := by
  have l : (scannedCallbackCode entry).length=66:=rfl
  have m : resumeLabelCode.length=34:=rfl
  have r : (projectionHashReturnCode (entry+100)).length=707:=rfl
  simp only [longChildHashFinishCode,List.length_append,l,m,r]

end ExactPatternStream.HashProof
end

/- Stage.LongChildPublish -/
section
namespace ExactPatternStream.ImplementationProof
open DynBrooks MachineProof PackedRAM HashProof GroupReader CounterProof SoundProof

set_option maxRecDepth 6000
set_option maxHeartbeats 1200000

private theorem lemma92LongChildPublish_rootSites {Q : Program} {atPC : ℕ} (within : ∀ l<31,Q[atPC+l]?=publishClosedRoot[l]?) :
    (∀ l<5,Q[atPC+l]?=(stackRootReadOps 30 31)[l]?.map Assignment.instr) ∧
    (∀ l<16,Q[atPC+5+l]?=getFieldCode[l]?) ∧
    (∀ l<10,Q[atPC+21+l]?=parentPublishOps[l]?.map Assignment.instr) := by
  let h:=(stackRootReadOps 30 31).map Assignment.instr
  let p:=parentPublishOps.map Assignment.instr
  have lh : h.length=5:=rfl
  have lm : getFieldCode.length=16:=rfl
  have split : publishClosedRoot=h++(getFieldCode++p):=List.append_assoc .. 
  refine ⟨?_,?_,?_⟩
  · intro l hl;rw [within _ (by omega),split,List.getElem?_append_left (lh ▸ hl),List.getElem?_map]
  · intro l hl
    rw [Nat.add_assoc,within _ (by omega),split,List.getElem?_append_right (by rw [lh];omega),lh,Nat.add_sub_cancel_left,
      List.getElem?_append_left (lm ▸ hl)]
  · intro l hl
    rw [Nat.add_assoc,within _ (by omega),split,List.getElem?_append_right (by rw [lh];omega),lh,
      List.getElem?_append_right (by rw [lm];omega),lm,show 21+l-5-16=l by omega,List.getElem?_map]

theorem publish_and_reset_long_stack {w σ m i n base start save : ℕ}
    (pre post : Program) (ω : ℕ→BitVec w) (a : Config w) (pc : a.pc=pre.length)
    (low : 60≤ save) (safe : save+48≤ base) (xs : List (ℕ×ℕ)) (digest : List Bool) (flag : Bool)
    (good : ∀ z∈xs,IsCounter (kCnt σ m) z) (mass : (xs.map val).sum≤ n)
    (legal : Coded σ m (i+1) (.node digest (sumK (kCnt σ m) xs) flag)) (fits : levelBits σ m (i+1)≤ w) :
    let k:=kCnt σ m
    let width:=slotBits k n
    let dt:=Nat.clog 2 xs.length
    let fresh:=emptySlotStack k n dt
    let state:=xs.foldl (slotsRead k n) fresh
    let Q:=pre++longPublishCode pre.length save++post
    ∀ (front : List Bool) (pred : AlphaState) (done spare : Bool),
    let bank:=start+front.length
    let root:=bank+dt*width
    let record:=fun (s : SlotStack) (q : AlphaState)=> front++(counterFields width (s.1++[s.2])++
      List.ofFn (counterAlphaFlags q done spare))
    let R:=(stackSpan w base bank root∪{32,34,35})∪(Finset.range 48∪putFieldCells base root w)
    PadParameters w k base bank width dt a → (a.mem 33).toNat=xs.length →
    (a.mem 41).toNat=(BitVec.ofBoolListBE digest).toNat → (a.mem (save+44)).toNat=flag.toNat → (a.mem 38).toNat=expBits σ m →
    width+3≤ w → n<2^w → 2*max 1 xs.length<2^w → 2*dt<2^w → root<2^w → base+root/w+1<2^w →
    HeaderImage a base start (record state pred) →
    ∃ clocks,let z:=run Q ω a clocks
      z.pc=pre.length+196 ∧ z.mem 37=packedLabelWord w σ m (i+1) (.node digest (sumK k xs) flag) ∧
      z.mem 22=1 ∧ (z.mem 44).toNat=flag.toNat ∧ HeaderImage z base start (record fresh none) ∧
      (∀ bit,bit< bank ∨ root+width+3≤ bit → readBit z.mem base bit=readBit a.mem base bit) ∧
      z.input=a.input ∧ z.output=a.output ∧ z.coinPos=a.coinPos ∧ (∀ j,48≤ j → j< base → z.mem j=a.mem j) ∧
      ∀ t≤ clocks,(run Q ω a t).written⊆a.written∪R := by
  intro k width dt fresh state Q front pred done spare bank root record R par arity dig ann expo wide nFit arityFit depFit room addr img
  let p:=pre++recordPaddingCode pre.length
  let r:=p++[Instr.bor 44 (save+44) (save+44)]
  let s:=r++publishClosedRoot
  let e:=s++shortResetTail
  let finalB:Program:=[.one 22]
  have pl : p.length=pre.length+127:=by simp only [p,List.length_append,show (recordPaddingCode pre.length).length=127 from rfl]
  have rl : r.length=pre.length+128:=by simp only [r,List.length_append,List.length_singleton,pl]
  have sl : s.length=pre.length+159:=by simp only [s,List.length_append,rl,show publishClosedRoot.length=31 from rfl]
  have el : e.length=pre.length+195:=by simp only [e,List.length_append,sl,show shortResetTail.length=36 from rfl]
  have prog : Q=e++finalB++post:=by simp only [Q,longPublishCode,e,s,r,p,finalB,List.append_assoc]
  have padAt : RecordPaddingAt Q pre.length:=by
    simpa only [prog,e,s,r,p,List.append_assoc] using record_padding_append pre
      ([Instr.bor 44 (save+44) (save+44)]++(publishClosedRoot++(shortResetTail++(finalB++post))))
  let padded:=xs++List.replicate (2^dt-xs.length) (0,0)
  let closed:=padded.foldl (slotsRead k n) fresh
  let firstCells:=stackSpan w base bank root∪({32,34,35}:Finset ℕ)
  obtain ⟨t,pcB,pars,stored,ib,ob,cb,maskB,frameB,usedB⟩:=pad_counted_record (start:=start) padAt ω xs good mass (by omega)
    (by change width+1≤ w;omega) nFit front (List.ofFn (counterAlphaFlags pred done spare)) a pc par arity img arityFit depFit room addr
  let b:=run Q ω a t
  have highB (j : ℕ) (lo : 36≤ j) (hi : j< base) : b.mem j=a.mem j:=by
    apply frameB
    change j∉firstCells
    have ge:=Nat.le_add_right base (bank/w)
    simp only [firstCells,stackSpan,Finset.mem_union,Finset.mem_insert,Finset.mem_singleton,Finset.mem_range,Finset.mem_Icc,not_or];omega
  have atB : b.pc=p.length:=pcB.trans pl.symm
  have move : Q[b.pc]?=some (.bor 44 (save+44) (save+44)):=by
    have located:=inline_append p [Instr.bor 44 (save+44) (save+44)] (publishClosedRoot++(shortResetTail++(finalB++post))) 0 (by simp)
    simpa only [atB,prog,e,s,r,List.append_assoc,List.getElem?_cons_zero,Nat.add_zero] using located
  let h:=run Q ω b 1
  obtain ⟨pcH,alphaH,frameH,ih,oh,ch,wh⟩:=record_move ω b 44 (save+44) move
  have atH : h.pc=r.length:=pcH.trans (by rw [atB,pl,rl])
  have read (l : ℕ) (hl : l<31) : Q[h.pc+l]?=publishClosedRoot[l]? :=by
    have located:=inline_append r publishClosedRoot (shortResetTail++(finalB++post)) l hl
    simpa only [atH,prog,e,s,List.append_assoc] using located
  obtain ⟨setup,fetch,pub⟩:=lemma92LongChildPublish_rootSites read
  have heapH (l : ℕ) : readBit h.mem base l=readBit b.mem base l:=by unfold readBit;rw [frameH _ (by have:=Nat.le_add_right base (l/w);omega)]
  have imB : HeaderImage b base start (record closed pred):=stored
  have imH : HeaderImage h base start (record closed pred):=fun l hl=>(heapH _).trans (imB l hl)
  have rootH : SlotsAt h.mem base bank width (closed.1++[closed.2]):=(counter_fields_image h _).mp <|
    ((header_image_append_iff h _ _).mp ((header_image_append_iff h _ _).mp imH).2).1
  have parH : PadParameters w k base bank width dt h:=by
    constructor <;> rw [frameH _ (by decide)] <;>
      first | exact pars.start | exact pars.height | exact pars.radix | exact pars.ww | exact pars.area | exact pars.field | exact pars.precision
  have alphaVal : (h.mem 44).toNat=flag.toNat:=(congrArg BitVec.toNat (alphaH.trans (highB _ (by omega) (by omega)))).trans ann
  let g:=run Q ω h 31
  obtain ⟨pcG,parent,ig,og,cg,frameG,usedG⟩:=read_publish_root (origin:=30) (depthReg:=31) ω xs dt digest flag
    good mass le_rfl legal fits h setup fetch pub (by decide) (by omega) rootH (by omega) (by change width≤ w;omega)
    parH.start parH.height parH.ww parH.area parH.field room addr parH.radix
    ((congrArg BitVec.toNat ((frameH 38 (by decide)).trans (highB _ (by decide) (by omega)))).trans expo)
    ((congrArg BitVec.toNat ((frameH 41 (by decide)).trans (highB _ (by decide) (by omega)))).trans dig) alphaVal
  have atG : g.pc=s.length:=pcG.trans (by rw [atH,rl,sl])
  have reset (l : ℕ) (hl : l<36) : Q[g.pc+l]?=shortResetTail[l]?:=by
    have located:=inline_append s shortResetTail (finalB++post) l hl
    simpa only [atG,prog,e,List.append_assoc] using located
  have gReg (j : ℕ) (lo : 17≤ j) (ne : j≠37) : g.mem j=h.mem j:=frameG j (by simp [ne,Nat.not_lt.mpr lo])
  let z:=run Q ω g 36
  obtain ⟨pcZ,_,changed,iz,oz,cz,frameZ,usedZ⟩:=reset_counter_alpha ω g reset (by omega)
    ((congrArg BitVec.toNat (gReg 25 (by decide) (by decide))).trans parH.ww)
    ((congrArg BitVec.toNat (gReg 26 (by decide) (by decide))).trans parH.area)
    ((congrArg BitVec.toNat (gReg 27 (by decide) (by decide))).trans parH.field)
    ((congrArg BitVec.toNat (gReg 30 (by decide) (by decide))).trans parH.start)
    ((congrArg BitVec.toNat (gReg 31 (by decide) (by decide))).trans parH.height) wide room addr
  have zReg (j : ℕ) (lo : 16≤ j) (hi : j< base) (ne : j≠42) : z.mem j=g.mem j:=by
    apply frameZ
    have ge:=Nat.le_add_right base (root/w)
    change j∉putFieldCells base root w∪{42}
    simp only [putFieldCells,Finset.mem_union,Finset.mem_insert,Finset.mem_singleton,Finset.mem_range,not_or];omega
  have heapG (l : ℕ) : readBit g.mem base l=readBit h.mem base l:=by
    have ge:=Nat.le_add_right base (l/w)
    unfold readBit;rw [gReg _ (by omega) (by omega)]
  let left:=front++counterFields width (List.replicate dt 0)
  have leftLen : start+left.length=root:=by simp only [left,List.length_append,counter_fields_length,List.length_replicate,root,bank,Nat.add_assoc]
  have shape (rootWord : ℕ) (q : AlphaState) : record (List.replicate dt 0,rootWord) q=
      left++(counterField width rootWord++List.ofFn (counterAlphaFlags q done spare)):=by
    simp only [record,left,counterFields,List.flatMap_append,List.flatMap_cons,List.flatMap_nil,List.append_nil,List.append_assoc]
  have vacant : closed.1=List.replicate dt 0:=padded_group_slots_empty k n xs
  have freshRoot : fresh.2=1:=by simp [fresh,emptySlotStack,cellDigit,pack]
  have imG : HeaderImage g base start (left++(counterField width closed.2++List.ofFn (counterAlphaFlags pred done spare))):=by
    rw [←shape,←vacant];exact fun l hl=>(heapG _).trans (imH l hl)
  have resetImage:=reset_record_tail_image g z left pred done spare (by change 0< slotBits k n;simp [slotBits])
    imG (fun l=> leftLen.symm ▸ changed l)
  have freshImage : HeaderImage z base start (record fresh none):=by
    change HeaderImage z base start (record (List.replicate dt 0,fresh.2) none)
    rw [freshRoot,shape];exact resetImage
  have atZ : z.pc=e.length:=pcZ.trans (by rw [atG,sl,el])
  have oneSite : Q[z.pc]?=some (.one 22):=by
    have located:=inline_append e finalB post 0 (by decide)
    simpa only [atZ,prog,finalB,List.getElem?_cons_zero,Nat.add_zero] using located
  let d:=z.assign 22 1
  have doneRun : run Q ω z 1=d:=by change step Q ω z=_;rw [step,oneSite]
  have keeps (j : ℕ) (ne : j≠22) : d.mem j=z.mem j:=Function.update_of_ne ne .. 
  have bitsD (l : ℕ) : readBit d.mem base l=readBit z.mem base l:=by
    have ge:=Nat.le_add_right base (l/w)
    unfold readBit;rw [keeps _ (by omega)]
  have sum : run Q ω a (t+(1+(31+(36+1))))=d:=by rw [run_add,run_add Q ω b,run_add Q ω h,run_add Q ω g,doneRun]
  refine ⟨t+(1+(31+(36+1))),?_⟩
  dsimp only
  rw [sum]
  refine ⟨by change z.pc+1=_;rw [atZ,el],(keeps _ (by decide)).trans ((zReg 37 (by decide) (by omega) (by decide)).trans parent),
    (by simp [d,Config.assign]),(congrArg BitVec.toNat ((keeps _ (by decide)).trans ((zReg 44 (by decide) (by omega) (by decide)).trans
      (gReg 44 (by decide) (by decide))))).trans alphaVal,fun l hl=>(bitsD _).trans (freshImage l hl),?_,
    iz.trans (ig.trans (ih.trans ib)),oz.trans (og.trans (oh.trans ob)),cz.trans (cg.trans (ch.trans cb)),?_,?_⟩
  · intro bit outside
    have msk : readBit z.mem base bit=readBit g.mem base bit:=by
      rw [changed];change (if root≤ bit ∧ bit< root+width+3 then _ else _)=_
      have br : bank≤ root:=Nat.le_add_right .. 
      rw [if_neg (by omega)]
    exact (bitsD _).trans (msk.trans ((heapG _).trans ((heapH _).trans (maskB bit (by change bit< bank ∨ root+width≤ bit;omega)))))
  · intro l lo hi
    exact (keeps l (by omega)).trans ((zReg l (by omega) hi (by omega)).trans ((gReg l (by omega) (by omega)).trans ((frameH l (by omega)).trans (highB l (by omega) hi))))
  · intro u hu
    apply (run_written_mono Q ω a hu).trans
    rw [sum]
    have lowCells : Finset.range 48⊆R:=Finset.subset_union_left.trans Finset.subset_union_right
    have wB : b.written⊆a.written∪R:=(usedB t le_rfl).trans (Finset.union_subset_union_right Finset.subset_union_left)
    have wH : h.written⊆a.written∪R:=by rw [show h.written=insert 44 b.written from wh];exact Finset.insert_subset_iff.mpr ⟨Finset.mem_union_right _ (lowCells (by decide)),wB⟩
    have wG : g.written⊆a.written∪R:=(usedG 31 le_rfl).trans (Finset.union_subset wH (((by decide : insert 37 (Finset.range 17)⊆Finset.range 48).trans lowCells).trans Finset.subset_union_right))
    have wZ : z.written⊆a.written∪R:=(usedZ 36 le_rfl).trans (Finset.union_subset wG ((Finset.union_subset
      (Finset.subset_union_right.trans Finset.subset_union_right) ((by decide : ({42}:Finset ℕ)⊆Finset.range 48).trans lowCells)).trans Finset.subset_union_right))
    exact Finset.insert_subset_iff.mpr ⟨Finset.mem_union_right _ (lowCells (by decide)),wZ⟩

end ExactPatternStream.ImplementationProof
end

/- Stage.LongChildClose -/
section
namespace ExactPatternStream.ImplementationProof
open DynBrooks MachineProof PackedRAM HashProof CounterProof SoundProof CompletenessProof GroupReader
set_option maxRecDepth 9000
set_option maxHeartbeats 1500000
attribute [local irreducible] DynBrooks.run

private theorem lemma92LongChildClose_digestLength (save entry : ℕ) : (longDigestCall save entry).length=896 := by
  have l : (childBankCopy 0 save).length=48:=by simp [childBankCopy]
  simp only [longDigestCall,List.length_append,long_hash_finish_length,List.length_map,copyBank_length,l]

theorem close_parked_emitted_group {σ w exponent base start save : ℕ} (P T : List (Fin σ)) (seed : Seeds σ P.length)
    (hm : 1≤ P.length) (hmn : P.length≤ T.length) (short : T.length≤2*P.length)
    (hn : 3≤ T.length) (alphabet : σ≤ T.length^exponent) (word : 2*(64*(exponent+1)+33)*ell T.length≤ w)
    (j : ℕ) (live : j< topIndex (seededBuild P T seed)) (pre post : Program) (ω : ℕ→BitVec w)
    (low : 60≤ save) (safe : save+48≤ base) :
    let L:=lvl (seededBuild P T seed) j
    let D:=lvl (seededBuild P T seed) (j+1)
    let m:=P.length
    let n:=T.length
    let k:=kCnt σ m
    let g:=L.c+2
    let dt:=Nat.clog 2 g
    let width:=slotBits k n
    let bits:=levelBits σ m L.i
    let len:=g*bits
    let h:=countHashBits σ m L.i L.c
    let rowSeed:=levelSeed seed L.i len
    let row:=(List.ofFn rowSeed).map (fun z=>(z.1.val,z.2.val))
    let u:=fun j : Fin bits=>(packedLabelWord w σ m L.i L.u).toNat.testBit j.val
    let v:=fun j : Fin bits=>(packedLabelWord w σ m L.i L.v).toNat.testBit j.val
    let Q:=pre++longCloseCode save pre.length++post
    ∀ (S : List ParseTree) (A : List Bool) (parents : List ParseTree),
    (S=L.P ∧ A=L.AP ∧ parents=D.P) ∨ (S=L.T ∧ A=L.AT ∧ parents=D.T) →
    ∀ (idx : ℕ) (emitted : idx< parents.length),
    let G:=counterChildLabels L S A idx
    let pred:=G.foldl (alphaRead L.i L.u L.v) none
    let vals:=payloadCounterInputs σ m L S A idx
    let state:=vals.foldl (slotsRead k n) (emptySlotStack k n dt)
    let slots:=state.1++[state.2]
    let parent:=parents[idx]'emitted
    ∀ (rs rh : Fin h→Bool) (tr : TriggerState L.c) (rr t : Fin g) (done spare : Bool),
    let front:=counterRecordPrefix h bits L.c rs rh u v tr rr t
    let bank:=start+front.length
    let root:=bank+dt*width
    ∀ (a : Config w) (x : Label), a.pc=pre.length → LongChildArgs a σ m L.i L.c base start x →
      ChildProjectionFits w σ m L.i L.c base start → hashB σ m< len → childProjectionEnd σ m L.i L.c start≤ start+2*h →
      ParkedChild a σ m L.i L.c base start row G → PadParameters w k base bank width dt a →
      (a.mem 33).toNat=g → (a.mem 38).toNat=expBits σ m →
      a.mem 44=MachineProof.bitWord w (counterAlphaFlags pred done spare 2) →
      width+3≤ w → 2*max 1 g<2^w → root<2^w → base+root/w+1<2^w →
      HeaderImage a base start (front++(counterFields width slots++List.ofFn (counterAlphaFlags pred done spare))) →
      LongClosedResult (σ:=σ) (m:=m) (i:=L.i) (c:=L.c) (base:=base) (start:=start)
        Q ω a pre.length save width dt k n bank root parent.label rs u v tr rr t done spare := by
  intro L D m n k g dt width bits len h rowSeed row u v Q S A parents side idx emitted G pred vals state slots parent
    rs rh tr rr t done spare front bank root a x pc args fit mode workEnd park par arity expo alphaA tailFit gFit cap room img
  let p:=pre++longDigestCall save pre.length
  let pub:=longPublishCode (pre.length+896) save
  let e:=p++pub
  let move:Program:=[.bor 21 (save+21) (save+21)]
  have lp : p.length=pre.length+896:=by simp only [p,List.length_append,lemma92LongChildClose_digestLength]
  have le : e.length=pre.length+1092:=by
    have l : pub.length=196:=rfl
    simp only [e,List.length_append,lp,l]
  have full : Q=e++move++post:=by simp only [Q,longCloseCode,e,p,pub,move,List.append_assoc]
  have asDigest : pre++longDigestCall save pre.length++(pub++(move++post))=Q:=by simp only [full,e,p,List.append_assoc]
  have asPublish : p++longPublishCode p.length save++(move++post)=Q:=by rw [lp];simp only [full,e,pub,List.append_assoc]
  obtain ⟨size,good,mass⟩:=reachable_emitted_counter_domain P T seed hm hmn short j live idx S A parents side emitted
  change vals.length=g at size
  have mapCount : G.map (cntOf σ m)=vals:=by simp [G,counterChildLabels,payloadCounterInputs,vals,g,List.map_map,Function.comp_def]
  have fullSize : G.length=g:=by simpa only [←mapCount,List.length_map] using size
  have src:=side.imp (fun z=> And.intro z.1 z.2.1) (fun z=> And.intro z.1 z.2.1)
  have all : ∀ y∈G,Coded σ m L.i y:=by
    intro y hy
    obtain ⟨p,hp,rfl⟩:=List.mem_map.mp hy
    have mem:=List.mem_of_mem_drop (List.mem_of_mem_take hp)
    obtain ⟨r,hr,eq⟩:=List.mem_iff_getElem.mp mem
    exact eq ▸ arriving_label_coded P T seed hm j live S A src r hr
  have keyLen : (keyOf σ m L.i G).length=len:=(key_width G all).trans (by rw [fullSize])
  obtain ⟨_,hashFits,_,nFit,_,depthFit⟩:=emitted_child_word_bounds P T seed hm hmn short hn alphabet word j live
  have dg:=protected_long_digest pre (pub++(move++post)) ω a pc low safe G x args fit rowSeed mode hashFits keyLen park
  change ∃ c,let z:=run (pre++longDigestCall save pre.length++(pub++(move++post))) ω a c; _ at dg
  rw [asDigest] at dg
  obtain ⟨s,pcB,digest,ib,ob,cb,reg,shadow,mask,hi,used⟩:=dg
  let b:=run Q ω a s
  let work:=fun j : Fin h=> readBit b.mem base (start+h+j.val)
  let frontB:=counterRecordPrefix h bits L.c rs work u v tr rr t
  have frontEq : frontB.length=front.length:=by simp only [front,frontB,counter_record_prefix_length]
  have geom : start+2*h≤ bank:=by dsimp only [bank,front];rw [counter_record_prefix_length];omega
  have baseSlots : SlotsAt a.mem base bank width slots:=(counter_fields_image a _).mp
    (((header_image_append_iff a _ _).mp ((header_image_append_iff a _ _).mp img).2).1)
  have nextSlots : SlotsAt b.mem base bank width slots:=slots_same _ baseSlots (fun j hj=> mask j (.inr (workEnd.trans (geom.trans hj))))
  have imB : HeaderImage b base start (frontB++(counterFields width slots++List.ofFn (counterAlphaFlags pred done spare))):=
    long_child_record_image a b rs rh u v tr rr t slots slots _ rfl img nextSlots workEnd (fun j hj _=> mask j hj)
  have adj:=adjacent (seededF seed) (rawStr P) (rawStr T) j live
  let y:=hashEval len (hashB σ m) rowSeed (keyOf σ m L.i G)
  let flag:=alphaGroup L.i L.u L.v L.c G
  have label : parent.label=.node y (sumK k vals) flag:=by
    have eq:=emitted_label_fields seed adj S A parents side idx emitted
    change parent.label=.node y (sumK k (G.map (cntOf σ m))) flag at eq
    rw [mapCount] at eq;exact eq
  have level : L.i=j:=(dimensions (seededF seed) (rawStr P) (rawStr T) j live.le).1
  have coded : Coded σ m (L.i+1) parent.label:=by
    rw [level];obtain ⟨pat,txt⟩:=levels_coded P T seed hm (j+1) live
    rcases side with h|h
    · exact pat _ (h.2.2 ▸ List.getElem_mem emitted)
    · exact txt _ (h.2.2 ▸ List.getElem_mem emitted)
  have parentFit := (seeded_label_word_fits exponent n m σ (L.i+1) hmn hn short ((Nat.zero_le _).trans_lt (P[0]'hm).isLt) alphabet).trans word
  have flagVal : (b.mem (save+44)).toNat=flag.toNat:=by
    have eq:=counter_alpha_complete L.i L.u L.v L.c G fullSize done spare
    change counterAlphaFlags pred done spare 2=flag at eq
    rw [shadow _ (by decide),alphaA,eq]
    cases flag <;> simp [MachineProof.bitWord,BitVec.toNat_one (by omega : 0< w)]
  have parsB : PadParameters w k base bank width dt b:=by
    constructor <;> rw [reg _ (by decide)] <;>
      first | exact par.start | exact par.height | exact par.radix | exact par.ww | exact par.area | exact par.field | exact par.precision
  have publish:=publish_and_reset_long_stack (start:=start) p (move++post) ω b (pcB.trans lp.symm) low safe vals y flag
    good mass (label ▸ coded) parentFit frontB pred done spare
  dsimp only at publish
  rw [size,frontEq,asPublish] at publish
  obtain ⟨t,pcZ,parentZ,one,alphaZ,imageZ,ext,iz,oz,cz,high,charged⟩:=publish parsB
    ((congrArg BitVec.toNat (reg 33 (by decide))).trans arity) digest flagVal ((congrArg BitVec.toNat (reg 38 (by decide))).trans expo)
    tailFit nFit gFit depthFit cap room imB
  let z:=run Q ω b t
  have atZ : z.pc=e.length:=pcZ.trans (by rw [lp,le])
  have site : Q[z.pc]?=some (.bor 21 (save+21) (save+21)):=by
    have loc:=inline_append e move post 0 (by simp [move])
    simpa only [atZ,full,move,Nat.add_zero,List.getElem?_cons_zero] using loc
  let f:=run Q ω z 1
  obtain ⟨pcF,pad,stay,iff',of',cf,wf⟩:=record_move ω z 21 (save+21) site
  have bitF (j : ℕ) : readBit f.mem base j=readBit z.mem base j:=by
    have bnd:=Nat.le_add_right base (j/w)
    unfold readBit;rw [stay _ (by omega)]
  have bitFlag : z.mem 44=MachineProof.bitWord w (alphaOf parent.label):=by
    apply BitVec.eq_of_toNat_eq
    rw [label];change (z.mem 44).toNat=(MachineProof.bitWord w flag).toNat
    rw [alphaZ];cases flag <;> simp [MachineProof.bitWord,BitVec.toNat_one (by omega : 0< w)]
  have sum : run Q ω a (s+(t+1))=f:=by rw [run_add,run_add Q ω b]
  refine ⟨s+(t+1),?_⟩
  dsimp only
  rw [sum]
  refine ⟨work,pcF.trans (by rw [atZ,le]),(stay _ (by decide)).trans (label.symm ▸ parentZ),
    pad.trans ((high _ (by omega) (by omega)).trans (shadow 21 (by decide))), (stay _ (by decide)).trans one,
    (stay _ (by decide)).trans bitFlag,fun j hj=>(bitF _).trans (imageZ j hj),?_,iff'.trans (iz.trans ib),of'.trans (oz.trans ob),
    cf.trans (cz.trans cb),fun j lo up out=>(stay _ (by omega)).trans ((high j (by omega) up).trans (hi j lo up out)),?_,?_⟩
  · intro l out
    have lowF : start≤ childProjectionFrames σ m L.i L.c start:=Nat.le_add_right .. 
    have lowRoot : bank≤ root:=Nat.le_add_right .. 
    exact (bitF _).trans ((ext l (by change l< bank ∨ root+width+3≤ l;omega)).trans
      (mask l (by change l< childProjectionFrames σ m L.i L.c start ∨ childProjectionEnd σ m L.i L.c start≤ l;omega)))
  · intro l hl
    exact (stay _ (by omega)).trans ((high _ (by omega) (by omega)).trans (shadow l hl))
  · intro u hu
    apply (run_written_mono Q ω a hu).trans
    rw [sum]
    let F:=Finset.Ico save (save+48)∪childProjectionCells w σ m L.i L.c base start
    let R:=(stackSpan w base bank root∪({32,34,35}:Finset ℕ))∪(Finset.range 48∪putFieldCells base root w)
    have atB : b.written⊆a.written∪(F∪R):=(used s le_rfl).trans (Finset.union_subset_union_right Finset.subset_union_left)
    have atEnd : z.written⊆a.written∪(F∪R):=(charged t le_rfl).trans (Finset.union_subset atB (Finset.subset_union_right.trans Finset.subset_union_right))
    rw [show f.written=insert 21 z.written from wf]
    exact Finset.insert_subset_iff.mpr ⟨Finset.mem_union_right _ (Finset.mem_union_right _ (Finset.mem_union_right _ (Finset.mem_union_left _ (by decide)))),atEnd⟩

end ExactPatternStream.ImplementationProof
end

open ExactPatternStream
open ExactPatternStream.ImplementationProof
open DynBrooks MachineProof PackedRAM HashProof CounterProof SoundProof CompletenessProof GroupReader

theorem solution {σ w exponent base start save : ℕ} (P T : List (Fin σ)) (seed : Seeds σ P.length)
    (hm : 1≤ P.length) (hmn : P.length≤ T.length) (short : T.length≤2*P.length)
    (hn : 3≤ T.length) (alphabet : σ≤ T.length^exponent) (word : 2*(64*(exponent+1)+33)*ell T.length≤ w)
    (j : ℕ) (live : j< topIndex (seededBuild P T seed)) (pre post : Program) (ω : ℕ→BitVec w)
    (low : 60≤ save) (safe : save+48≤ base) :
    let L:=lvl (seededBuild P T seed) j
    let D:=lvl (seededBuild P T seed) (j+1)
    let m:=P.length
    let n:=T.length
    let k:=kCnt σ m
    let g:=L.c+2
    let dt:=Nat.clog 2 g
    let width:=slotBits k n
    let bits:=levelBits σ m L.i
    let len:=g*bits
    let h:=countHashBits σ m L.i L.c
    let rowSeed:=levelSeed seed L.i len
    let row:=(List.ofFn rowSeed).map (fun z=>(z.1.val,z.2.val))
    let u:=fun j : Fin bits=>(packedLabelWord w σ m L.i L.u).toNat.testBit j.val
    let v:=fun j : Fin bits=>(packedLabelWord w σ m L.i L.v).toNat.testBit j.val
    let Q:=pre++longCloseCode save pre.length++post
    ∀ (S : List ParseTree) (A : List Bool) (parents : List ParseTree),
    (S=L.P ∧ A=L.AP ∧ parents=D.P) ∨ (S=L.T ∧ A=L.AT ∧ parents=D.T) →
    ∀ (idx : ℕ) (emitted : idx< parents.length),
    let G:=counterChildLabels L S A idx
    let pred:=G.foldl (alphaRead L.i L.u L.v) none
    let vals:=payloadCounterInputs σ m L S A idx
    let state:=vals.foldl (slotsRead k n) (emptySlotStack k n dt)
    let slots:=state.1++[state.2]
    let parent:=parents[idx]'emitted
    ∀ (rs rh : Fin h→Bool) (tr : TriggerState L.c) (rr t : Fin g) (done spare : Bool),
    let front:=counterRecordPrefix h bits L.c rs rh u v tr rr t
    let bank:=start+front.length
    let root:=bank+dt*width
    ∀ (a : Config w) (x : Label), a.pc=pre.length → LongChildArgs a σ m L.i L.c base start x →
      ChildProjectionFits w σ m L.i L.c base start → hashB σ m< len → childProjectionEnd σ m L.i L.c start≤ start+2*h →
      ParkedChild a σ m L.i L.c base start row G → PadParameters w k base bank width dt a →
      (a.mem 33).toNat=g → (a.mem 38).toNat=expBits σ m →
      a.mem 44=MachineProof.bitWord w (counterAlphaFlags pred done spare 2) →
      width+3≤ w → 2*max 1 g<2^w → root<2^w → base+root/w+1<2^w →
      HeaderImage a base start (front++(counterFields width slots++List.ofFn (counterAlphaFlags pred done spare))) →
      LongClosedResult (σ:=σ) (m:=m) (i:=L.i) (c:=L.c) (base:=base) (start:=start)
        Q ω a pre.length save width dt k n bank root parent.label rs u v tr rr t done spare :=
  @ExactPatternStream.ImplementationProof.close_parked_emitted_group σ w exponent base start save P T seed hm hmn short hn alphabet word j live pre post ω low safe
