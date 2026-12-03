-- Prove2me | solution 1 for ExactPatternStream.ImplementationProof.pattern_quiet_core
-- status  : ACCEPTED   (prove)
-- author  : @cecece
-- created : 2026-12-02T21:51:39.582075+00:00
-- url     : https://prove2.me/submissions/5f536795-0700-4889-8f11-4777c197bf49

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
import Theorems.hex_fb.hex_d3.Thm_ExactPatternStream_ImplementationProof_public_pattern_event_position
import Theorems.hex_f9.hex_52.Thm_ExactPatternStream_ImplementationProof_public_pattern_scan_from_read_between

/- Stage.Run -/
section
namespace ExactPatternStream.MachineProof
open DynBrooks

variable {w : ℕ} (Q : Program) (ω : ℕ → BitVec w)

theorem run_succ (c : Config w) (t : ℕ) :
    run Q ω c (t+1) = step Q ω (run Q ω c t) := Function.iterate_succ_apply' _ _ _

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

/- Stage.HashCodes -/
section
namespace ExactPatternStream.HashProof
open ExactPatternStream

theorem natBits_injective {q x y : ℕ} (hx : x<2^q) (hy : y<2^q)
    (he : natBits q x=natBits q y) : x=y := by
  apply Nat.eq_of_testBit_eq
  intro j
  by_cases hj : j< q
  · exact List.map_inj_left.mp he j (by simpa using hj)
  · have hp := Nat.pow_le_pow_right (n:=2) (by decide) (show q ≤ j by omega)
    rw [Nat.testBit_lt_two_pow (hx.trans_le hp),Nat.testBit_lt_two_pow (hy.trans_le hp)]

end ExactPatternStream.HashProof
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

private theorem lemma92LabelCode_cnt_inj {σ m : ℕ} {u v : ℕ×ℕ}
    (hu : u.1<2^(kCnt σ m+1)) (hv : v.1<2^(kCnt σ m+1))
    (hu' : u.2<2^expBits σ m) (hv' : v.2<2^expBits σ m) (h : codeCnt σ m u=codeCnt σ m v) : u=v := by
  let k:=kCnt σ m+1
  have len (a : ℕ) : (natBits k a).length=k := by simp [natBits]
  have left:=congrArg (List.take k) h
  change (natBits k u.1++_).take k=(natBits k v.1++_).take k at left
  rw [List.take_left' (len _),List.take_left' (len _)] at left
  have fst:=HashProof.natBits_injective hu hv left
  apply Prod.ext fst
  unfold codeCnt at h; rw [fst] at h
  exact HashProof.natBits_injective hu' hv' (List.append_cancel_left h)

theorem code_injective {σ m i : ℕ} {a b : Label} (ha : Coded σ m i a) (hb : Coded σ m i b)
    (h : codeLabel σ m i a=codeLabel σ m i b) : a=b := by
  have cap : σ+2≤2^levelBits σ m 0 := Nat.le_pow_clog (by decide) _
  cases i with
  | zero =>
    cases ha <;> cases hb <;> simp only [codeLabel,if_pos rfl] at h <;>
      first | rfl | (have e:=HashProof.natBits_injective (by omega) (by omega) h; first | omega | exact congrArg Label.raw e)
  | succ i =>
    cases ha with
    | marker => cases hb <;> simp_all [codeLabel]
    | @node _ y z α hy hm he =>
      cases hb with
      | marker => simp [codeLabel] at h
      | @node _ y' z' α' hy' hm' he' =>
        simp only [codeLabel,Nat.succ_ne_zero,if_false,List.cons.injEq,true_and] at h
        have ha : α=α' := by
          have hh:=congrArg List.getLast? h; simpa using hh
        subst α'
        have hmid:=List.append_cancel_right h
        have hyz:=congrArg (List.take (hashB σ m)) hmid
        rw [List.take_left' hy,List.take_left' hy'] at hyz
        subst y'
        have hz:=lemma92LabelCode_cnt_inj hm hm' he he' (List.append_cancel_left hmid)
        subst z'; rfl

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

theorem packed_label_bit {w σ m i : ℕ} {x : Label} (legal : Coded σ m i x)
    (fit : levelBits σ m i ≤ w) (j : ℕ) (hj : j < levelBits σ m i) :
    (packedLabelWord w σ m i x).getLsbD (levelBits σ m i-1-j) =
      (codeLabel σ m i x).getD j false := by
  have pos : levelBits σ m i-1-j < levelBits σ m i := by omega
  have twice : levelBits σ m i-1-(levelBits σ m i-1-j) = j := by omega
  simp only [packedLabelWord,BitVec.getLsbD_setWidth,BitVec.getLsbD_ofBoolListBE,
    code_width legal,decide_eq_true (pos.trans_le fit),decide_eq_true pos,twice,Bool.true_and]

theorem packed_label_eq_iff {w σ m i : ℕ} {x y : Label}
    (left : Coded σ m i x) (right : Coded σ m i y) (fit : levelBits σ m i ≤ w) :
    packedLabelWord w σ m i x = packedLabelWord w σ m i y ↔ x = y := by
  constructor
  · intro equality
    apply code_injective left right
    apply List.ext_getElem ((code_width left).trans (code_width right).symm)
    intro j hx hy
    have hj : j < levelBits σ m i := hx.trans_eq (code_width left)
    have bit := congrArg (fun word : BitVec w => word.getLsbD (levelBits σ m i-1-j)) equality
    rw [packed_label_bit left fit j hj,packed_label_bit right fit j hj] at bit
    simpa [List.getD_eq_getElem?_getD,List.getElem?_eq_getElem hx,List.getElem?_eq_getElem hy] using bit
  · rintro rfl
    rfl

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

/- Stage.PromotionStateLayout -/
section
namespace ExactPatternStream.ImplementationProof
open DynBrooks MachineProof PackedRAM CounterProof SoundProof HashProof SeedRow

theorem PausedPromotionSource.frame {w g base : ℕ} {a b : Config w} {s : Packed}
    (h : PausedPromotionSource a g base s)
    (same : ∀ r,r=202 ∨ r=203 ∨ r=205 ∨ 512≤ r → b.mem r=a.mem r) :
    PausedPromotionSource b g base s := by
  constructor
  · rw [same 202 (by simp),h.addr]
  · rw [same 203 (by simp),h.free]
  · rw [same 205 (by simp),h.active]
  · intro r lo hi
    rw [same r (by simp [lo]),h.memory r lo hi]

end ExactPatternStream.ImplementationProof
end

/- Stage.TriggerCircuit -/
section
namespace ExactPatternStream.MachineProof
open DynBrooks ImplementationProof

theorem eqWord_correct {w : ℕ} (x y : BitVec w) : eqWord x y=bitWord w (decide (x=y)) := by
  by_cases e : x=y
  · subst y; simp [eqWord,bitWord]
  · have nz : x ^^^ y ≠ 0#w := mt BitVec.xor_eq_zero_iff.mp e
    simp [eqWord,bitWord,BitVec.udiv_self,nz,e]

end ExactPatternStream.MachineProof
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

/- Stage.OnlineReportTrace -/
section
namespace ExactPatternStream.OnlineReport
open CompletenessProof

mutual
  theorem expand_nodeItems : ∀ t : ParseTree, (nodeItems t).flatMap LeafItem.expand=t.leaves
    | .base _ _ => by simp [nodeItems,LeafItem.expand,ParseTree.leaves]
    | .padding _ _ => by simp [nodeItems,LeafItem.expand,ParseTree.leaves]
    | .node _ _ cs => expand_childItems cs
  theorem expand_childItems : ∀ ts : List (Bool × ParseTree),
      (childItems ts).flatMap LeafItem.expand=ParseTree.leavesChildren ts
    | [] => rfl
    | (_,t)::ts => by
      simp [childItems,ParseTree.leavesChildren,expand_nodeItems t,expand_childItems ts]
end

theorem expand_forest (S : List ParseTree) :
    (S.flatMap nodeItems).flatMap LeafItem.expand=leavesOf S := by
  induction S with
  | nil => rfl
  | cons t S ih =>
    simp [leavesOf] at ih ⊢
    simp [expand_nodeItems,ih]

end ExactPatternStream.OnlineReport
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

/- Stage.OnlineGroup -/
section
namespace ExactPatternStream.ImplementationProof
open ExactPatternStream.CompletenessProof

variable {α β δ L : Type*}

namespace LevelEvent

@[simp] theorem leaves_cons_leaf (x : L) (xs : List (LevelEvent L α)) :
    (leaf x::xs).filterMap leaf? = x::xs.filterMap leaf? := rfl
@[simp] theorem leaves_cons_done (a : α) (xs : List (LevelEvent L α)) :
    (done a::xs).filterMap leaf? = xs.filterMap leaf? := rfl
@[simp] theorem done_cons_leaf (x : L) (xs : List (LevelEvent L α)) :
    (leaf x::xs).filterMap done? = xs.filterMap done? := rfl
@[simp] theorem done_cons_done (a : α) (xs : List (LevelEvent L α)) :
    (done a::xs).filterMap done? = a::xs.filterMap done? := rfl
end LevelEvent

end ExactPatternStream.ImplementationProof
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

/- Stage.OnlinePadTrace -/
section
namespace ExactPatternStream.ImplementationProof

variable {L α : Type*}

@[simp] theorem trace_completions (nodes : List (TraceNode L α)) (trailing : List L) :
    (levelTrace nodes trailing).filterMap LevelEvent.done?=nodes.map Prod.snd := by
  have onlyLeaves (ys : List L) : (ys.map (LevelEvent.leaf (α:=α))).filterMap LevelEvent.done?=[] := by
    induction ys <;> simp [*]
  induction nodes with
  | nil => simp [levelTrace,onlyLeaves]
  | cons n ns ih =>
    have e : (nodeEvents n).filterMap LevelEvent.done?=[n.2] := by
      simp [nodeEvents,onlyLeaves,List.filterMap_append]
    simpa [levelTrace,List.append_assoc,List.filterMap_append,e] using congrArg (n.2 :: ·) ih

end ExactPatternStream.ImplementationProof
end

/- Stage.ProbeCircuit -/
section
namespace ExactPatternStream.MachineProof
open DynBrooks OnlineReport

private theorem lemma92ProbeCircuit_probe_eval {w : ℕ} (m : ℕ→BitVec w) (one : m 8=1) :
    let z:=regEval probeOps m
    let eq:=eqWord (m 0) (m 1)
    z 10=m 3*(1-eq) ∧ z 1=m 1+(1-m 3)*(m 0-m 1) ∧ z 2=1+m 3*(m 2+eq-1) ∧ z 3=1 := by
  let eq := m 8 - ((m 0 ^^^ m 1)/(m 0 ^^^ m 1))
  have h10 : regEval probeOps m 10 = m 3*(m 8-eq) := rfl
  have h1 : regEval probeOps m 1 = m 1+(m 8-m 3)*(m 0-m 1) := rfl
  have h2 : regEval probeOps m 2 = m 8+m 3*(m 2+eq-m 8) := rfl
  have h3 : regEval probeOps m 3 = 1 := rfl
  simpa only [eq,one,eqWord] using And.intro h10 (And.intro h1 (And.intro h2 h3))

theorem probe_block {w : ℕ} (Q : Program) (ω : ℕ→BitVec w) (z : Config w)
    (code : ∀ i< probeOps.length,Q[z.pc+i]?=probeOps[i]?.map Assignment.instr)
    (enc : Label→BitVec w) (head u a : Label) (n : ℕ) (counting : Bool)
    (incoming : z.mem 0=enc a)
    (runSymbol : counting=true → z.mem 1=enc u) (cmp : counting=true → (enc a=enc u ↔ a=u))
    (count : counting=true → z.mem 2=BitVec.ofNat w n)
    (flag : z.mem 3=bitWord w counting) (one : z.mem 8=1) :
    let d:=run Q ω z probeOps.length
    let q:=if counting then Probe.counting head u n else .symbol head
    d.pc=z.pc+probeOps.length ∧ d.input=z.input ∧ d.output=z.output ∧ d.coinPos=z.coinPos ∧
      d.written=z.written∪regCells probeOps ∧ d.mem 3=1 ∧
      match probeRead q a with
      | .counting _ s k => d.mem 10=0 ∧ d.mem 1=enc s ∧ d.mem 2=BitVec.ofNat w k
      | .fixed _ s k v => d.mem 10=1 ∧ d.mem 1=enc s ∧ d.mem 2=BitVec.ofNat w k ∧ z.mem 0=enc v
      | _ => False := by
  obtain ⟨pc,mem,inp,out,coin,wr⟩:=reg_circuit Q ω probeOps z code
  obtain ⟨prom,sym,num,on⟩:=lemma92ProbeCircuit_probe_eval z.mem one
  dsimp only at prom sym num on ⊢
  refine ⟨pc,inp,out,coin,wr,by rw [mem];exact on,?_⟩
  rw [mem]
  have restore (x y : BitVec w) : y + (x-y) = x := by
    rw [BitVec.add_comm, BitVec.sub_add_cancel]
  cases counting with
  | false => simp [probeRead,prom,sym,num,incoming,flag,bitWord,restore]
  | true =>
    by_cases e : a=u <;>
      simp [probeRead,e,prom,sym,num,eqWord_correct,incoming,runSymbol rfl,cmp rfl,
        flag,bitWord,count rfl,BitVec.ofNat_add,restore] <;>
      exact BitVec.add_comm _ _

end ExactPatternStream.MachineProof
end

/- Stage.TrainingPacket -/
section
namespace ExactPatternStream.ImplementationProof
open Dispatch OnlineReport

theorem packet_sweep {I S R : Type} (sink : R→LevelEvent I Label→R)
    (fs : List (FlatStage I S)) (carry : Option Label) (r : R) :
    let q:=packetSweep fs carry
    sweep sink fs carry r=(q.1,q.2.trace.foldl sink r) := by
  have repeated (i : I) (n : ℕ) (x : R) :
      repeatLeaves sink i n x=(List.replicate n (LevelEvent.leaf i)).foldl sink x := by
    induction n generalizing x with
    | zero => rfl
    | succ n ih => simpa only [repeatLeaves,List.replicate_succ,List.foldl_cons] using ih (sink x (.leaf i))
  induction fs generalizing carry r with
  | nil => cases carry <;> rfl
  | cons f fs ih =>
    cases carry with
    | none => rfl
    | some a =>
      let z:=f.update f.state a
      let up:=packetSweep fs z.2.2
      change ({f with state:=z.1}::(sweep sink fs z.2.2 _).1,(sweep sink fs z.2.2 _).2)=_
      rw [ih,repeated]
      simp [packetSweep,TopPacket.trace,z,List.foldl_append]

theorem discover_packet {p : ℕ} (a : ZMod p) (q : Probe) (d : ℕ×ZMod p)
    (packet : TopPacket LeafItem) (future : List (LevelEvent LeafItem Label)) :
    let z:=probePacket a q d packet
    discoverDigest a q d (packet.trace++future)=
      if z.2.2 then ((z.1,z.2.1),some future) else discoverDigest a z.1 z.2.1 future := by
  have leaves (ls : List LeafItem) (tail : List (LevelEvent LeafItem Label)) (init : ℕ×ZMod p) :
      discoverDigest a q init (ls.map LevelEvent.leaf++tail)=
        discoverDigest a q (ls.foldl (fun t i=> patternStep a t (some i)) init) tail := by
    induction ls generalizing init with
    | nil => rfl
    | cons x xs ih => exact ih _
  obtain ⟨ls,x⟩:=packet
  cases x with
  | none => simpa [TopPacket.trace,probePacket] using leaves ls future d
  | some x =>
    rw [TopPacket.trace,List.append_assoc,leaves]
    simp [probePacket,discoverDigest]
    split <;> simp_all

end ExactPatternStream.ImplementationProof
end

/- Stage.TrainingSweep -/
section
namespace ExactPatternStream.ImplementationProof
open OnlineReport Dispatch

private theorem lemma92TrainingSweep_probe_trace {p : ℕ} (a : ZMod p) (q : Probe) (d : ℕ×ZMod p)
    (v : TopPacket LeafItem) :
    v.trace.foldl (trainSink a) (q,d,false)=probePacket a q d v := by
  have items (ls : List LeafItem) (t : ℕ×ZMod p) :
      (ls.map (LevelEvent.leaf (α:=Label))).foldl (trainSink a) (q,t,false) =
        (q,ls.foldl (fun b x=> patternStep a b (some x)) t,false) := by
    induction ls generalizing t with
    | nil => rfl
    | cons x xs ih => exact ih _
  obtain ⟨ls,parent⟩:=v
  cases parent <;> simp [TopPacket.trace,List.foldl_append,items,probePacket,trainSink]

theorem train_sweep_discover {p : ℕ} {S : Type} (a : ZMod p) (fs : List (FlatStage LeafItem S))
    (q : Probe) (d : ℕ×ZMod p) (x : ℕ) (future : List (LevelEvent LeafItem Label)) :
    let v:=packetSweep fs (some (.raw x))
    let next:=trainSweep a fs q d x
    next.1=v.1 ∧ discoverDigest a q d (.leaf (.one (.sym x))::(v.2.trace++future))=
      if next.2.2.2 then ((next.2.1,next.2.2.1),some future)
      else discoverDigest a next.2.1 next.2.2.1 future := by
  unfold trainSweep
  rw [packet_sweep,lemma92TrainingSweep_probe_trace]
  exact ⟨rfl,discover_packet a q _ _ _⟩

end ExactPatternStream.ImplementationProof
end

/- Stage.TrainingProbeRAM -/
section
namespace ExactPatternStream.MachineProof
open DynBrooks OnlineReport ImplementationProof

theorem training_done_charge :
    regCells trainingDoneOps = ({1, 2, 3, 4, 5, 9, 10, 11, 12} : Finset ℕ) := by decide

private theorem lemma92TrainingProbeRAM_circuit_keep {w : ℕ} (ops : List Assignment) (m : ℕ → BitVec w)
    (i : ℕ) (outside : i ∉ regCells ops) : regEval ops m i = m i := by
  induction ops generalizing m with
  | nil => rfl
  | cons op ops ih =>
    have avoid : i ≠ op.dst ∧ i ∉ regCells ops := by
      simpa [regCells] using outside
    change regEval ops (op.apply m) i = m i
    rw [ih _ avoid.2]
    simp [Assignment.apply, avoid.1]

theorem training_done_inline {w p : ℕ} (Q : Program) (coins : ℕ → BitVec w)
    (z : Config w) (a : ZMod p) (digest : ℕ × ZMod p) (oldLocked : Bool)
    (enc : Label → BitVec w) (head u incomingLabel : Label) (count : ℕ) (counting : Bool)
    (code : ∀ j < trainingDoneOps.length,
      Q[z.pc + j]? = trainingDoneOps[j]?.map Assignment.instr)
    (incoming : z.mem 0 = enc incomingLabel)
    (runSymbol : counting = true → z.mem 1 = enc u)
    (cmp : counting = true → (enc incomingLabel = enc u ↔ incomingLabel = u))
    (num : counting = true → z.mem 2 = BitVec.ofNat w count) (flag : z.mem 3 = bitWord w counting)
    (savedHead : z.mem 6 = enc head) (one : z.mem 8 = 1) :
    let d := run Q coins z trainingDoneOps.length
    let q := if counting then Probe.counting head u count else .symbol head
    let r := trainSink a (q, digest, oldLocked) (.done incomingLabel)
    d.pc = z.pc + trainingDoneOps.length ∧
      d.input = z.input ∧ d.output = z.output ∧ d.coinPos = z.coinPos ∧
      d.written = z.written ∪ regCells trainingDoneOps ∧
      (∀ j ∉ regCells trainingDoneOps, d.mem j = z.mem j) ∧
      d.mem 6 = enc head ∧ d.mem 3 = 1 ∧
      d.mem 4 = BitVec.ofNat w r.2.1.1 ∧
      d.mem 5 = BitVec.ofNat w r.2.1.2.val ∧
      d.mem 10 = bitWord w r.2.2 ∧
      match r.1 with
      | .counting g s n => d.mem 6 = enc g ∧ d.mem 1 = enc s ∧ d.mem 2 = BitVec.ofNat w n
      | .fixed g s n v => d.mem 6 = enc g ∧ d.mem 1 = enc s ∧ d.mem 2 = BitVec.ofNat w n ∧ d.mem 0 = enc v
      | _ => False := by
  let mid := run Q coins z probeOps.length
  have pre : ∀ j < probeOps.length, Q[z.pc + j]? = probeOps[j]?.map Assignment.instr := by
    intro j hj
    rw [code j (by simp [trainingDoneOps]; omega)]
    simp [trainingDoneOps, List.getElem?_append_left hj]
  obtain ⟨_, _, _, _, _, setFlag, law⟩ :=
    probe_block Q coins z pre enc head u incomingLabel count counting incoming runSymbol cmp num flag one
  change mid.mem 3 = 1 at setFlag
  obtain ⟨pc, mem, inp, out, coin, written⟩ := reg_circuit Q coins trainingDoneOps z code
  obtain ⟨_, midMem, _, _, _, _⟩ := reg_circuit Q coins probeOps z pre
  let d := run Q coins z trainingDoneOps.length
  have keep (j : ℕ) (hj : j ∉ regCells trainingDoneOps) : d.mem j = z.mem j :=
    congrFun mem j |>.trans (lemma92TrainingProbeRAM_circuit_keep _ _ _ hj)
  have progressed (j : ℕ) (h4 : j ≠ 4) (h5 : j ≠ 5) : d.mem j = mid.mem j := by
    rw [mem, midMem]
    simp [trainingDoneOps, regEval, List.foldl_append, Assignment.apply, RegOp.eval,
      Function.update_of_ne h4, Function.update_of_ne h5]
  have clear4 : d.mem 4 = 0 := by
    rw [mem]
    simp [trainingDoneOps, regEval, List.foldl_append, Assignment.apply, RegOp.eval]
  have clear5 : d.mem 5 = 0 := by
    rw [mem]
    simp [trainingDoneOps, regEval, List.foldl_append, Assignment.apply, RegOp.eval]
  have h6 : d.mem 6 = enc head := (keep 6 (by decide)).trans savedHead
  have h3 : d.mem 3 = 1 := (progressed 3 (by decide) (by decide)).trans setFlag
  dsimp only
  refine ⟨pc, inp, out, coin, written, keep, h6, h3, ?_⟩
  simp only [trainSink]
  refine ⟨clear4, by rw [ZMod.val_zero]; exact clear5, ?_⟩
  have dq : probeRead (if counting then Probe.counting head u count else .symbol head) incomingLabel =
      if counting then
        if incomingLabel = u then .counting head u (count+1) else .fixed head u count incomingLabel
      else .counting head incomingLabel 1 := by
    cases counting <;> simp [probeRead]
  change (match probeRead (if counting then Probe.counting head u count else .symbol head) incomingLabel with
    | .counting _ s k => mid.mem 10 = 0 ∧ mid.mem 1 = enc s ∧ mid.mem 2 = BitVec.ofNat w k
    | .fixed _ s k v => mid.mem 10 = 1 ∧ mid.mem 1 = enc s ∧ mid.mem 2 = BitVec.ofNat w k ∧ z.mem 0 = enc v
    | _ => False) at law
  rw [dq] at law ⊢
  have h10 := progressed 10 (by decide) (by decide)
  have h1 := progressed 1 (by decide) (by decide)
  have h2 := progressed 2 (by decide) (by decide)
  have h0 := keep 0 (by decide)
  cases counting with
  | false =>
    obtain ⟨off, symbol, n⟩ := law
    exact ⟨h10.trans off, h6, h1.trans symbol, h2.trans n⟩
  | true =>
    by_cases e : incomingLabel = u
    · simp only [if_true, if_pos e] at law ⊢
      obtain ⟨off, symbol, n⟩ := law
      exact ⟨h10.trans off, h6, h1.trans symbol, h2.trans n⟩
    · simp only [if_true, if_neg e] at law ⊢
      obtain ⟨on, symbol, n, v⟩ := law
      exact ⟨h10.trans on, h6, h1.trans symbol, h2.trans n, h0.trans v⟩

end ExactPatternStream.MachineProof
end

/- Stage.TrainingProbeState -/
section
namespace ExactPatternStream.MachineProof
open DynBrooks OnlineReport ImplementationProof

theorem training_probe_frame {w : ℕ} (enc : Label → BitVec w) {c d : Config w}
    (q : Probe) (mem : ∀ j, j∈({0,1,2,3,6} : Finset ℕ) → d.mem j=c.mem j)
    (rep : trainingProbeRep enc c q) : trainingProbeRep enc d q := by
  have h0 := mem 0 (by decide)
  have h1 := mem 1 (by decide)
  have h2 := mem 2 (by decide)
  have h3 := mem 3 (by decide)
  have h6 := mem 6 (by decide)
  cases q <;> simpa only [trainingProbeRep,h0,h1,h2,h3,h6] using rep

private theorem lemma92TrainingProbeState_active_training_probe {w : ℕ} (enc : Label → BitVec w) (c : Config w)
    (q : Probe) (incoming : Label) (active : q.locked = false)
    (rep : trainingProbeRep enc c q) (cmp : trainingProbeComparison enc incoming q) :
    ∃ (head u : Label) (n : ℕ) (counting : Bool),
      q = (if counting then .counting head u n else .symbol head) ∧
      c.mem 6 = enc head ∧ c.mem 3 = bitWord w counting ∧
      (counting = true → c.mem 1 = enc u) ∧
      (counting = true → c.mem 2 = BitVec.ofNat w n) ∧
      (counting = true → (enc incoming = enc u ↔ incoming = u)) := by
  cases q with
  | first => exact False.elim rep
  | symbol head =>
    refine ⟨head,default,0,false,rfl,rep.1,rep.2,?_,?_,?_⟩ <;> intro h <;> cases h
  | counting head u n =>
    exact ⟨head,u,n,true,rfl,rep.1,rep.2.1,fun _ => rep.2.2.1,fun _ => rep.2.2.2,fun _ => cmp⟩
  | fixed h u n v =>
    simp [Probe.locked] at active

theorem training_probe_transition {w p : ℕ} (Q : Program) (coins : ℕ → BitVec w) (c : Config w)
    (a : ZMod p) (q : ProbeAcc p) (enc : Label → BitVec w) (incoming : Label)
    (code : ∀ j < trainingDoneOps.length, Q[c.pc+j]? = trainingDoneOps[j]?.map Assignment.instr)
    (label : c.mem 0 = enc incoming) (unit : c.mem 8 = 1) (active : q.1.locked = false)
    (rep : trainingProbeRep enc c q.1) (cmp : trainingProbeComparison enc incoming q.1) :
    let d := run Q coins c trainingDoneOps.length
    let r := trainSink a q (.done incoming)
    d.pc = c.pc + trainingDoneOps.length ∧
      d.input = c.input ∧ d.output = c.output ∧ d.coinPos = c.coinPos ∧
      d.written = c.written ∪ regCells trainingDoneOps ∧
      (∀ j ∉ regCells trainingDoneOps, d.mem j = c.mem j) ∧
      trainingProbeRep enc d r.1 ∧
      d.mem 4 = BitVec.ofNat w r.2.1.1 ∧
      d.mem 5 = BitVec.ofNat w r.2.1.2.val ∧
      d.mem 10 = bitWord w r.2.2 := by
  obtain ⟨head,u,n,counting,eq,hd,flag,symbol,count,compare⟩ :=
    lemma92TrainingProbeState_active_training_probe enc c q.1 incoming active rep cmp
  obtain ⟨q₀,digest,locked⟩ := q
  change q₀ = (if counting then .counting head u n else .symbol head) at eq
  subst q₀
  let next := trainSink a ((if counting then Probe.counting head u n else .symbol head), digest, locked)
    (.done incoming)
  let d := run Q coins c trainingDoneOps.length
  obtain ⟨pc,inp,out,coin,writes,frame,_,setFlag,clear4,clear5,promote,result⟩ :=
    training_done_inline Q coins c a digest locked enc head u incoming n counting code label
      symbol compare count flag hd unit
  refine ⟨pc,inp,out,coin,writes,frame,?_,clear4,clear5,promote⟩
  change trainingProbeRep enc d next.1
  change (match next.1 with
    | .counting g s k => d.mem 6 = enc g ∧ d.mem 1 = enc s ∧ d.mem 2 = BitVec.ofNat w k
    | .fixed g s k v => d.mem 6 = enc g ∧ d.mem 1 = enc s ∧ d.mem 2 = BitVec.ofNat w k ∧ d.mem 0 = enc v
    | _ => False) at result
  cases eqn : next.1 with
  | first => rw [eqn] at result; exact False.elim result
  | symbol h => rw [eqn] at result; exact False.elim result
  | counting h s k =>
    rw [eqn] at result
    exact ⟨result.1,setFlag,result.2⟩
  | fixed h s k v =>
    rw [eqn] at result
    exact ⟨result.1,setFlag,result.2⟩

end ExactPatternStream.MachineProof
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

/- Stage.OnlineReportRAM -/
section
namespace ExactPatternStream.OnlineReport
open DynBrooks MachineProof ImplementationProof

private theorem lemma92OnlineReportRAM_countdown {w : ℕ} (hw : 0< w) (z : BitVec w) (safe : 2*z.toNat<2^w) :
    (z-1#w).msb=decide (z.toNat=0) ∧ (0< z.toNat → (z-1#w).toNat=z.toNat-1) := by
  by_cases zero : z.toNat=0
  · have eqn : z=0 := BitVec.eq_of_toNat_eq (by simpa using zero)
    simp [eqn,BitVec.neg_one_eq_allOnes,BitVec.msb_allOnes hw]
  · obtain ⟨n,hn⟩:=Nat.exists_eq_succ_of_ne_zero zero
    have zv : z=BitVec.ofNat w (n+1) := by rw [show n+1=z.toNat by omega,BitVec.ofNat_toNat]; simp
    have e : z-1#w=BitVec.ofNat w n := by rw [zv,BitVec.ofNat_add]; simp
    have cap : n<2^w := by omega
    have mag : (BitVec.ofNat w n).toNat=n := by simp [BitVec.toNat_ofNat,Nat.mod_eq_of_lt cap]
    have sign : (BitVec.ofNat w n).msb=false := BitVec.msb_eq_false_iff_two_mul_lt.mpr (by rw [mag]; omega)
    rw [e,sign,mag,decide_eq_false zero,hn]
    simp

private theorem lemma92OnlineReportRAM_enterPad {w p : ℕ} (ω : ℕ → BitVec w) (c : Config w) (a x : ZMod p)
    (r limit seen : ℕ) (pc : c.pc=0) (base : (c.mem 1).toNat=a.val)
    (modulus : (c.mem 3).toNat=p) (acc : (c.mem 4).toNat=x.val)
    (remaining : (c.mem 5).toNat=r) (size : (c.mem 8).toNat=seen)
    (bound : (c.mem 9).toNat=limit) (fit : seen≤ limit) :
    lemma92OnlineReportRAM_PadHead (run padFingerprintCode ω c 2) a x r (limit-seen) seen := by
  have ord : c.mem 8≤ c.mem 9 := by rwa [BitVec.le_def,size,bound]
  constructor <;> simp [run,Function.iterate_succ_apply',step,Config.assign,padFingerprintCode,
    pc,Function.update,base,modulus,acc,remaining,size,bound,BitVec.toNat_sub_of_le ord]

set_option maxHeartbeats 800000 in
private theorem lemma92OnlineReportRAM_padAdvance {w p n k seen : ℕ} [NeZero p] (ω : ℕ → BitVec w) (c : Config w)
    (a x : ZMod p) (h : lemma92OnlineReportRAM_PadHead c a x (n+1) (k+1) seen) (hw : 0< w)
    (safeN : 2*(n+1)<2^w) (safeK : 2*(k+1)<2^w) (safeSeen : seen+1<2^w) (safeP : p*p≤2^w) :
    lemma92OnlineReportRAM_PadHead (run padFingerprintCode ω c 10) a (x*a) n k (seen+1) := by
  have left:=lemma92OnlineReportRAM_countdown hw (c.mem 5) (by rwa [h.remaining])
  have right:=lemma92OnlineReportRAM_countdown hw (c.mem 10) (by rwa [h.space])
  rw [h.remaining] at left
  rw [h.space] at right
  have lf : (c.mem 5-1#w).msb=false := by simpa using left.1
  have rf : (c.mem 10-1#w).msb=false := by simpa using right.1
  have ln : (c.mem 5-1#w).toNat=n := by simpa using left.2 (by omega)
  have rn : (c.mem 10-1#w).toNat=k := by simpa using right.2 (by omega)
  have aBound:=ZMod.val_lt a
  have xBound:=ZMod.val_lt x
  have prod:=Nat.mul_le_mul (show x.val+1≤ p by omega) (show a.val+1≤ p by omega)
  have nowrap : x.val*a.val<2^w := by nlinarith
  have mv : ((c.mem 4*c.mem 1)%c.mem 3).toNat=(x*a).val := by
    rw [BitVec.toNat_umod,BitVec.toNat_mul,h.value,h.base,h.modulus,Nat.mod_eq_of_lt nowrap,ZMod.val_mul]
  have sz : (c.mem 8+1#w).toNat=seen+1 := by
    rw [BitVec.toNat_add,h.size,BitVec.toNat_one hw,Nat.mod_eq_of_lt safeSeen]
  constructor <;> simp [run,Function.iterate_succ_apply',step,Config.assign,padFingerprintCode,
    h.pc,h.one,Function.update,lf,rf,h.base,h.modulus,h.value,ln,rn,sz,BitVec.umod_eq,
    Nat.mod_eq_of_lt nowrap,ZMod.val_mul]

private theorem lemma92OnlineReportRAM_padLoop {w p : ℕ} [NeZero p] (ω : ℕ → BitVec w) (a : ZMod p) (hw : 0< w)
    (safeP : p*p≤2^w) (r room seen : ℕ) (x : ZMod p) (c : Config w) (h : lemma92OnlineReportRAM_PadHead c a x r room seen)
    (safeR : 2*r<2^w) (safeRoom : 2*room<2^w) (safeTotal : seen+room<2^w) :
    ∃ t, let z:=run padFingerprintCode ω c t
      z.pc=12 ∧ (z.mem 4).toNat=(x*a^(min r room)).val ∧ (z.mem 8).toNat=seen+min r room := by
  induction r generalizing room seen x c with
  | zero =>
    have test:=(lemma92OnlineReportRAM_countdown hw (c.mem 5) (by rwa [h.remaining])).1
    have stop : (c.mem 5-1#w).msb=true := by simpa [h.remaining] using test
    exact ⟨2,by simp [run,Function.iterate_succ_apply',step,Config.assign,padFingerprintCode,
      h.pc,h.one,stop,h.value,h.size,Function.update]⟩
  | succ r ih =>
    cases room with
    | zero =>
      have test:=(lemma92OnlineReportRAM_countdown hw (c.mem 5) (by rwa [h.remaining])).1
      have test':=(lemma92OnlineReportRAM_countdown hw (c.mem 10) (by rwa [h.space])).1
      have go : (c.mem 5-1#w).msb=false := by simpa [h.remaining] using test
      have stop : (c.mem 10-1#w).msb=true := by simpa [h.space] using test'
      exact ⟨4,by simp [run,Function.iterate_succ_apply',step,Config.assign,padFingerprintCode,
        h.pc,h.one,go,stop,h.value,h.size,Function.update]⟩
    | succ k =>
      have next:=lemma92OnlineReportRAM_padAdvance ω c a x h hw safeR safeRoom (by omega) safeP
      obtain ⟨t,pc,val,size⟩:=ih k (seen+1) (x*a) _ next (by omega) (by omega) (by omega)
      refine ⟨10+t,?_⟩
      rw [run_add]
      refine ⟨pc,?_,?_⟩
      · simpa [Nat.succ_min_succ,pow_succ',mul_assoc] using val
      · simp only [Nat.succ_min_succ] at *
        omega

theorem padding_registers {w p : ℕ} [NeZero p] (ω : ℕ → BitVec w) (c : Config w)
    (a x : ZMod p) (r limit seen : ℕ) (hw : 0< w) (safeP : p*p≤2^w)
    (safeR : 2*r<2^w) (safeLimit : 2*limit<2^w) (fit : seen≤ limit) (pc : c.pc=0)
    (base : (c.mem 1).toNat=a.val) (modulus : (c.mem 3).toNat=p) (acc : (c.mem 4).toNat=x.val)
    (remaining : (c.mem 5).toNat=r) (size : (c.mem 8).toNat=seen) (bound : (c.mem 9).toNat=limit) :
    ∃ t, let z:=run padFingerprintCode ω c t
      z.pc=12 ∧ (z.mem 8).toNat=(readItem a limit (seen,x) (.padding r)).1 ∧
        (z.mem 4).toNat=(readItem a limit (seen,x) (.padding r)).2.val := by
  have initial:=lemma92OnlineReportRAM_enterPad ω c a x r limit seen pc base modulus acc remaining size bound fit
  obtain ⟨t,e,value,len⟩:=lemma92OnlineReportRAM_padLoop ω a hw safeP r (limit-seen) seen x _ initial safeR (by omega) (by omega)
  refine ⟨2+t,?_⟩
  rw [run_add]
  exact ⟨e,len,value⟩

theorem padding_space {w : ℕ} (ω : ℕ → BitVec w) (c : Config w) (t : ℕ) :
    (run padFingerprintCode ω c t).written ⊆ c.written∪{4,5,6,7,8,10} := by
  apply run_within
  · intro I h
    simp only [padFingerprintCode,List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> simp [WritesWithin]
  · exact Finset.subset_union_left

theorem seeded_padding_ranges {σ : ℕ} (P T : List (Fin σ)) (ω : Seeds σ P.length)
    (k : ℕ) (hm : 1≤ P.length) (hmn : P.length≤ T.length) (hn : 3≤ T.length)
    (hσ : σ≤ T.length^k) :
    let w:=(2*(64*(k+1)+33))*ell T.length
    let p : ℕ:=residualPrime T.length P.length σ
    let B:=seededBuild P T ω
    p*p≤2^w ∧ ∀ i≤ topIndex B,
      2*(lvl B i).w < 2^w ∧ 2*(lvl B i).Res.length < 2^w := by
  let p : ℕ:=residualPrime T.length P.length σ
  let B:=seededBuild P T ω
  have pc := residual_square_fits k T.length P.length σ hmn hn hσ
  have minPrime : 2≤ p := (residualPrime T.length P.length σ).property.two_le
  have lower := (residualPrime_bounds k T.length P.length σ hmn hn hσ).1
  change 2^(4*bigL σ P.length)< p at lower
  have wide : 2^(bigL σ P.length)< p :=
    (Nat.pow_le_pow_right (by decide) (by omega : bigL σ P.length≤4*bigL σ P.length)).trans_lt lower
  refine ⟨pc,?_⟩
  intro i hi
  have width := (SoundProof.level_width_bound P T ω hm i hi).trans_lt wide
  have short : (lvl B i).Res.length<(lvl B i).w :=
    (CompletenessProof.reachable_shape (seededF ω) (rawStr P) (rawStr T) i hi).1.remainder
  have fit : 2*(lvl B i).w < p*p := by
    change (lvl B i).w< p at width
    nlinarith [Nat.mul_le_mul_right p minPrime]
  exact ⟨fit.trans_le pc,(by omega : 2*(lvl B i).Res.length<2*(lvl B i).w).trans (fit.trans_le pc)⟩

end ExactPatternStream.OnlineReport
end

/- Stage.TrainingLeafRAM -/
section
namespace ExactPatternStream.MachineProof
open DynBrooks ImplementationProof OnlineReport

theorem training_leaf_inline {w p : ℕ} [NeZero p] (Q : Program) (coins : ℕ → BitVec w)
    (z : Config w) (a value : ZMod p) (n : ℕ) (leaf : Leaf)
    (ready : ∀ j < trainingLeafOps.length, Q[z.pc+j]? = trainingLeafOps[j]?.map Assignment.instr)
    (safeP : p*p ≤ 2^w) (safeLen : n+1 < 2^w)
    (oldLen : z.mem 4 = BitVec.ofNat w n) (oldVal : (z.mem 5).toNat = value.val) (unit : z.mem 8 = 1)
    (base : (z.mem 16).toNat = a.val) (modulus : (z.mem 17).toNat = p)
    (inputVal : (z.mem 18).toNat = (fpEnc p leaf).val) :
    let next := patternStep a (n,value) (some (.one leaf))
    let d := run Q coins z trainingLeafOps.length
    d.pc = z.pc + 4 ∧ d.input = z.input ∧ d.output = z.output ∧ d.coinPos = z.coinPos ∧
      d.written = z.written ∪ {4,5} ∧ (d.mem 4).toNat = next.1 ∧ (d.mem 5).toNat = next.2.val := by
  obtain ⟨loc, mem, inp, out, coin, writes⟩ := reg_circuit Q coins trainingLeafOps z ready
  have cells : regCells trainingLeafOps = ({4,5} : Finset ℕ) := by decide
  dsimp only
  refine ⟨loc, inp, out, coin, writes.trans (congrArg (fun R => z.written ∪ R) cells), ?_⟩
  rw [mem]
  change (z.mem 4 + z.mem 8).toNat = n+1 ∧
    ((z.mem 5 * z.mem 16 + z.mem 18) % z.mem 17).toNat = (value*a+fpEnc p leaf).val
  constructor
  · rw [oldLen, unit]
    change (BitVec.ofNat w n + BitVec.ofNat w 1).toNat = n+1
    rw [← BitVec.ofNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt safeLen]
  · have hx := ZMod.val_lt value
    have hy := ZMod.val_lt a
    have hs := ZMod.val_lt (fpEnc p leaf)
    have prod : value.val*a.val ≤ value.val*p := Nat.mul_le_mul_left _ hy.le
    have cross := Nat.mul_le_mul_right p (show value.val+1 ≤ p by omega)
    have fit : value.val*a.val+(fpEnc p leaf).val < 2^w := by
      calc
        _ < value.val*p+p := Nat.add_lt_add_of_le_of_lt prod hs
        _ = (value.val+1)*p := (Nat.succ_mul ..).symm
        _ ≤ p*p := cross
        _ ≤ _ := safeP
    rw [BitVec.toNat_umod, BitVec.toNat_add, BitVec.toNat_mul, oldVal, base, modulus, inputVal,
      Nat.mod_eq_of_lt (by omega : value.val*a.val < 2^w), Nat.mod_eq_of_lt fit,
      ZMod.val_add, ZMod.val_mul, Nat.mod_add_mod]

theorem training_leaf_frame {w : ℕ} (Q : Program) (coins : ℕ → BitVec w) (c : Config w)
    (placed : ∀ j < trainingLeafOps.length, Q[c.pc+j]? = trainingLeafOps[j]?.map Assignment.instr)
    (j : ℕ) (notLength : j ≠ 4) (notValue : j ≠ 5) :
    (run Q coins c trainingLeafOps.length).mem j = c.mem j := by
  obtain ⟨_, mem, _, _, _, _⟩ := reg_circuit Q coins trainingLeafOps c placed
  rw [mem]
  simp [trainingLeafOps, regEval, Assignment.apply, Function.update_of_ne notLength,
    Function.update_of_ne notValue]

end ExactPatternStream.MachineProof
end

/- Stage.TrainingDispatchRAM -/
section
namespace ExactPatternStream.MachineProof
open DynBrooks

theorem training_lock_dispatch {w entry stay promote : ℕ} {Q : Program}
    (code : ∀ j < 3, Q[entry+j]? = (trainingLockCode stay promote)[j]?)
    (coins : ℕ → BitVec w) (c : Config w) (locked : Bool) (wid : 0 < w) (pc : c.pc = entry)
    (flag : c.mem 10 = if locked then 1 else 0) (one : c.mem 8 = 1) :
    let d := run Q coins c (if locked then 3 else 2)
    d.pc = (if locked then promote else stay) ∧ d.input = c.input ∧
      d.output = c.output ∧ d.coinPos = c.coinPos ∧ d.written = insert 24 c.written ∧
      (∀ j ≠ 24, d.mem j = c.mem j) := by
  have at0 : Q[entry]? = some (.sub 24 10 8) := by
    simpa [trainingLockCode] using code 0 (by decide)
  have at1 : Q[entry+1]? = some (.bltz 24 stay) := by
    simpa [trainingLockCode] using code 1 (by decide)
  have at2 : Q[entry+2]? = some (.jmp promote) := by
    simpa [trainingLockCode] using code 2 (by decide)
  have neg : (-1#w).msb = true := by simp [BitVec.neg_one_eq_allOnes, BitVec.msb_allOnes wid]
  cases locked <;>
    simp [run, Function.iterate_succ_apply', step, Config.assign, at0, at1, at2, pc, flag,
      one, neg, Nat.add_assoc]
  all_goals
    intro j h
    exact Function.update_of_ne h _ _

end ExactPatternStream.MachineProof
end

/- Stage.TrainingProbeArrival -/
section
namespace ExactPatternStream.MachineProof
open DynBrooks SoundProof OnlineReport ImplementationProof

private theorem lemma92TrainingProbeArrival_scan_coded {σ m i : ℕ} (q : Probe) (xs : List Label)
    (initial : lemma92TrainingProbeArrival_codedRun σ m i q) (valid : ∀ x∈xs,Coded σ m i x) :
    lemma92TrainingProbeArrival_codedRun σ m i (xs.foldl probeRead q) := by
  induction xs generalizing q with
  | nil => exact initial
  | cons x xs ih =>
    apply ih _ _ (fun y hy => valid y (List.mem_cons_of_mem _ hy))
    have legal := valid x List.mem_cons_self
    cases q with
    | first => trivial
    | symbol h => exact legal
    | counting h u n =>
      by_cases eq : x=u <;> simp [probeRead,lemma92TrainingProbeArrival_codedRun,eq] at initial ⊢
      exact initial
    | fixed => trivial

theorem training_level_compare {w σ : ℕ} (P T : List (Fin σ)) (seed : Seeds σ P.length)
    (hm : 1≤ P.length) (j : ℕ) (reachable : j≤ topIndex (seededBuild P T seed))
    (pre rest : List (LevelEvent LeafItem Label)) (incoming : Label) :
    let B := seededBuild P T seed
    let L := lvl B j
    let enc := packedLabelWord w σ P.length j
    let q := (pre.filterMap LevelEvent.done?).foldl probeRead (.symbol (patternHead L))
    patternTail L=pre++(.done incoming::rest) → levelBits σ P.length j≤ w →
      trainingProbeComparison enc incoming q := by
  intro B L enc q split fit
  let prior := pre.filterMap LevelEvent.done?
  let later := rest.filterMap LevelEvent.done?
  have all : (patternTail L).filterMap LevelEvent.done?=prior++incoming::later := by
    rw [split,List.filterMap_append]; rfl
  have tree : (patternTail L).filterMap LevelEvent.done?=(L.P.drop 1).map ParseTree.label := by
    simp only [patternTail,trace_completions,List.map_map,Function.comp_def]
  have coded := (levels_coded P T seed hm j reachable).1
  have valid : ∀ x∈prior++incoming::later,Coded σ P.length j x := by
    intro x hx
    rw [←all,tree] at hx
    obtain ⟨node,found,rfl⟩ := List.mem_map.mp hx
    exact coded node (List.mem_of_mem_drop found)
  have earlier := lemma92TrainingProbeArrival_scan_coded (σ:=σ) (m:=P.length) (i:=j) (.symbol (patternHead L)) prior trivial
    (fun x hx => valid x (List.mem_append_left _ hx))
  have received := valid incoming (List.mem_append_right _ List.mem_cons_self)
  have compare : trainingProbeComparison enc incoming q := by
    change lemma92TrainingProbeArrival_codedRun σ P.length j q at earlier
    generalize eqn : q=candidate at earlier ⊢
    cases candidate with
    | counting g u n => exact packed_label_eq_iff received earlier fit
    | first | symbol _ | fixed _ _ _ _ => trivial
  exact compare

end ExactPatternStream.MachineProof
end

/- Stage.TrainingDigestBound -/
section
namespace ExactPatternStream.OnlineReport
open CompletenessProof

private theorem lemma92TrainingDigestBound_append_items_length {p : ℕ} (a : ZMod p) (items : List LeafItem) (z : ℕ × ZMod p) :
    ((items.map some).foldl (patternStep a) z).1 =
      z.1 + (items.flatMap LeafItem.expand).length := by
  induction items generalizing z with
  | nil => simp
  | cons item items ih =>
    cases item <;>
      simp [patternStep, appendItem, LeafItem.expand, ih, Nat.add_assoc] <;> omega

private theorem lemma92TrainingDigestBound_prefix_items_length (items : List LeafItem) (r : ℕ) :
    ((items.take r).flatMap LeafItem.expand).length ≤ (items.flatMap LeafItem.expand).length := by
  have h := congrArg (fun xs : List LeafItem => (xs.flatMap LeafItem.expand).length)
    (List.take_append_drop r items)
  simp only [List.flatMap_append, List.length_append] at h
  omega

theorem training_segment_bound {p : ℕ} (a : ZMod p) (w : ℕ) (nodes : List ParseTree)
    (tail : List LeafItem) (nodeLen : ∀ t ∈ nodes, t.leaves.length ≤ w)
    (tailLen : (tail.flatMap LeafItem.expand).length ≤ w) (r : ℕ) :
    (((completionsOf nodes ++ tail.map some).take r).foldl (patternStep a) (0,0)).1 ≤ w := by
  induction nodes generalizing r with
  | nil =>
    simp only [completionsOf, List.flatMap_nil, List.nil_append, ← List.map_take, lemma92TrainingDigestBound_append_items_length,
      Nat.zero_add]
    exact (lemma92TrainingDigestBound_prefix_items_length tail r).trans tailLen
  | cons t ts ih =>
    let items := nodeItems t
    let segment := items.map some ++ [none]
    have chunks : completionsOf (t::ts) ++ tail.map some =
        segment ++ (completionsOf ts ++ tail.map some) := by simp [completionsOf, segment, items, List.append_assoc]
    rw [chunks]
    by_cases h : r ≤ items.length
    · have whole : r ≤ segment.length := by simp [segment]; omega
      have front : (segment.take r) = (items.take r).map some := by
        simp [segment, List.take_append, Nat.sub_eq_zero_of_le h]
      rw [List.take_append, Nat.sub_eq_zero_of_le whole, List.take_zero, List.append_nil, front]
      rw [lemma92TrainingDigestBound_append_items_length, Nat.zero_add]
      apply (lemma92TrainingDigestBound_prefix_items_length items r).trans
      simpa [items, expand_nodeItems] using nodeLen t (by simp)
    · have whole : segment.length ≤ r := by simp [segment]; omega
      have reset : segment.foldl (patternStep a) (0,0) = (0,0) := by
        simp [segment, List.foldl_append, patternStep]
      rw [List.take_append, List.take_of_length_le whole, List.foldl_append, reset]
      exact ih (fun u hu => nodeLen u (List.mem_cons_of_mem _ hu)) (r - segment.length)

end ExactPatternStream.OnlineReport
end

/- Stage.RegisterPlacement -/
section
namespace ExactPatternStream.MachineProof
open DynBrooks

private theorem lemma92RegisterPlacement_place_update {w : ℕ} (ρ : Equiv.Perm ℕ) (f : ℕ→BitVec w) (i : ℕ) (v : BitVec w) :
    (fun a=> Function.update f i v (ρ.symm a))=Function.update (fun a=> f (ρ.symm a)) (ρ i) v := by
  funext a
  obtain ⟨x,rfl⟩:=ρ.surjective a
  by_cases h : x=i <;> simp [Function.update_apply,h]

private theorem lemma92RegisterPlacement_place_assign {w : ℕ} (ρ : Equiv.Perm ℕ) (c : Config w) (i : ℕ) (v : BitVec w) :
    placeConfig ρ (c.assign i v)=(placeConfig ρ c).assign (ρ i) v := by
  simp [placeConfig,Config.assign,lemma92RegisterPlacement_place_update,Finset.image_insert]

theorem place_step {w : ℕ} (ρ : Equiv.Perm ℕ) (Q : Program) (ω : ℕ→BitVec w) (c : Config w)
    (hp : FixedPointers ρ c Q[c.pc]?) :
    step (Q.map (placeInstr ρ)) ω (placeConfig ρ c)=placeConfig ρ (step Q ω c) := by
  have fetch : (Q.map (placeInstr ρ))[(placeConfig ρ c).pc]?=Q[c.pc]?.map (placeInstr ρ) :=
    List.getElem?_map
  cases h : Q[c.pc]? with
  | none => simp only [step,fetch,h,Option.map_none]
  | some I =>
    rw [h] at hp
    cases I with
    | load i j =>
      change ρ (c.mem j).toNat=(c.mem j).toNat at hp
      have inv : ρ.symm (c.mem j).toNat=(c.mem j).toNat := ρ.injective (by simp [hp])
      simp [step,fetch,h,placeInstr,lemma92RegisterPlacement_place_assign,placeConfig,inv,Config.assign,lemma92RegisterPlacement_place_update]
    | store i j =>
      change ρ (c.mem i).toNat=(c.mem i).toNat at hp
      simp [step,fetch,h,placeInstr,lemma92RegisterPlacement_place_assign,placeConfig,hp,Config.assign,lemma92RegisterPlacement_place_update]
    | read i =>
      cases hIn : c.input <;> simp [step,fetch,h,placeInstr,placeConfig,hIn,Config.assign,lemma92RegisterPlacement_place_update]
    | bltz i l =>
      by_cases test : (c.mem i).msb=true <;> simp [step,fetch,h,placeInstr,placeConfig,test]
    | _ => simp [step,fetch,h,placeInstr,lemma92RegisterPlacement_place_assign,placeConfig,Config.assign,lemma92RegisterPlacement_place_update]

theorem place_run {w : ℕ} (ρ : Equiv.Perm ℕ) (Q : Program) (ω : ℕ→BitVec w) (c : Config w)
    (t : ℕ) (hp : ∀ j< t,let q:=run Q ω c j; FixedPointers ρ q Q[q.pc]?) :
    run (Q.map (placeInstr ρ)) ω (placeConfig ρ c) t=placeConfig ρ (run Q ω c t) := by
  induction t with
  | zero => rfl
  | succ t ih =>
    rw [run_succ,run_succ,ih (fun j hj=> hp j (by omega))]
    exact place_step ρ Q ω (run Q ω c t) (hp t (by omega))

end ExactPatternStream.MachineProof
end

/- Stage.PaddingInlineRAM -/
section
namespace ExactPatternStream.OnlineReport
open DynBrooks MachineProof

private theorem lemma92PaddingInlineRAM_pad_frame {w : ℕ} (ω : ℕ → BitVec w) (z : Config w) (t : ℕ) :
    let d := run padFingerprintCode ω z t
    d.input = z.input ∧ d.output = z.output ∧ d.coinPos = z.coinPos ∧
      ∀ j, j ∉ lemma92PaddingInlineRAM_padScratch → d.mem j = z.mem j := by
  have once (c : Config w) :
      let d := step padFingerprintCode ω c
      d.input = c.input ∧ d.output = c.output ∧ d.coinPos = c.coinPos ∧
      ∀ j, j ∉ lemma92PaddingInlineRAM_padScratch → d.mem j = c.mem j := by
    cases fetched : padFingerprintCode[c.pc]? with
    | none => simp [step,fetched]
    | some i =>
      have hi := List.mem_of_getElem? fetched
      simp only [padFingerprintCode,List.mem_cons,List.not_mem_nil,or_false] at hi
      rcases hi with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;>
        simp [step,fetched,Config.assign,Function.update_apply,lemma92PaddingInlineRAM_padScratch] <;>
        first | grind | split <;> simp
  induction t with
  | zero => exact ⟨rfl,rfl,rfl,fun _ _ => rfl⟩
  | succ t ih =>
    rw [run_succ]
    obtain ⟨i,o,k,keep⟩ := once (run padFingerprintCode ω z t)
    exact ⟨i.trans ih.1,o.trans ih.2.1,k.trans ih.2.2.1,
      fun j hj => (keep j hj).trans (ih.2.2.2 j hj)⟩

private theorem lemma92PaddingInlineRAM_pad_fixed {w : ℕ} (ρ : Equiv.Perm ℕ) (q : Config w) :
    FixedPointers ρ q padFingerprintCode[q.pc]? := by
  cases hf : padFingerprintCode[q.pc]? with
  | none => trivial
  | some I =>
    have hI := List.mem_of_getElem? hf
    simp only [padFingerprintCode,List.mem_cons,List.not_mem_nil,or_false] at hI
    rcases hI with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> trivial

private theorem lemma92PaddingInlineRAM_place_inverse {w : ℕ} (ρ : Equiv.Perm ℕ) (z : Config w) :
    placeConfig ρ (placeConfig ρ.symm z) = z := by
  cases z
  simp [placeConfig,Finset.image_image,Function.comp_def]

set_option maxHeartbeats 2500000 in

theorem relocated_padding_digest {w p entry : ℕ} [NeZero p] {Q : Program}
    (ρ : Equiv.Perm ℕ)
    (code : AtBoundary Q (relocatedPaddingKernel ρ) entry (relocatedPaddingKernel ρ).length)
    (ω : ℕ → BitVec w) (z : Config w) (pc : z.pc = entry)
    (a x : ZMod p) (r limit seen : ℕ) (hw : 0 < w) (cap : p*p ≤ 2^w)
    (safeR : 2*r < 2^w) (safeLimit : 2*limit < 2^w) (fit : seen ≤ limit)
    (base : (z.mem (ρ 1)).toNat = a.val) (prime : (z.mem (ρ 3)).toNat = p)
    (digestVal : (z.mem (ρ 4)).toNat = x.val) (remaining : (z.mem (ρ 5)).toNat = r)
    (digestLen : (z.mem (ρ 8)).toNat = seen) (bound : (z.mem (ρ 9)).toNat = limit) :
    ∃ k, let d := run Q ω z k
      d.pc = entry+(relocatedPaddingKernel ρ).length ∧
      (d.mem (ρ 8)).toNat = (readItem a limit (seen,x) (.padding r)).1 ∧
      (d.mem (ρ 4)).toNat = (readItem a limit (seen,x) (.padding r)).2.val ∧
      d.input = z.input ∧ d.output = z.output ∧ d.coinPos = z.coinPos ∧
      (∀ j, j ∉ relocatedPaddingCells ρ → d.mem j = z.mem j) ∧
      ∀ t ≤ k,(run Q ω z t).written ⊆ z.written ∪ relocatedPaddingCells ρ := by
  let z0 := {z with pc := 0}
  let q := placeConfig ρ.symm z0
  have start : placeConfig ρ q = z0 := lemma92PaddingInlineRAM_place_inverse ρ z0
  have addr (j : ℕ) : q.mem j = z.mem (ρ j) := rfl
  obtain ⟨s,exit,len,value⟩ := padding_registers ω q a x r limit seen hw cap safeR safeLimit fit rfl
    (by rw [addr]; exact base) (by rw [addr]; exact prime)
    (by rw [addr]; exact digestVal) (by rw [addr]; exact remaining)
    (by rw [addr]; exact digestLen) (by rw [addr]; exact bound)
  have place (t : ℕ) : run (relocatedPaddingKernel ρ) ω z0 t =
      placeConfig ρ (run padFingerprintCode ω q t) := by
    rw [← start]
    exact place_run ρ padFingerprintCode ω q t (fun j _ => lemma92PaddingInlineRAM_pad_fixed ρ (run padFingerprintCode ω q j))
  have codeLength : (relocatedPaddingKernel ρ).length = 12 := rfl
  have atExit : (run (relocatedPaddingKernel ρ) ω z0 s).pc = (relocatedPaddingKernel ρ).length := by
    rw [place s]
    change (run padFingerprintCode ω q s).pc = _
    exact exit.trans codeLength.symm
  obtain ⟨k,_,done,trace⟩ := inline_to_end code ω z0 (run (relocatedPaddingKernel ρ) ω z0 s) s rfl atExit
  have normalized : atBase entry z0 = z := by cases z; simp_all [z0,atBase]
  rw [normalized,place s] at done
  rw [normalized] at trace
  obtain ⟨inp,out,coins,keep⟩ := lemma92PaddingInlineRAM_pad_frame ω q s
  refine ⟨k,?_⟩
  rw [done]
  refine ⟨?_,?_,?_,inp,out,coins,?_,?_⟩
  · change entry+(run padFingerprintCode ω q s).pc = _
    exact congrArg (entry+·) (exit.trans codeLength.symm)
  · change ((run padFingerprintCode ω q s).mem (ρ.symm (ρ 8))).toNat = _
    simpa only [ρ.symm_apply_apply] using len
  · change ((run padFingerprintCode ω q s).mem (ρ.symm (ρ 4))).toNat = _
    simpa only [ρ.symm_apply_apply] using value
  · intro j hj
    have h : ρ.symm j ∉ lemma92PaddingInlineRAM_padScratch := by
      intro loc
      exact hj (Finset.mem_image.mpr ⟨ρ.symm j,loc,ρ.apply_symm_apply j⟩)
    exact (keep (ρ.symm j) h).trans (by rw [addr,ρ.apply_symm_apply])
  · intro t ht j hj
    rw [trace t ht,place t] at hj
    obtain ⟨i,hi,rfl⟩ := Finset.mem_image.mp hj
    rcases Finset.mem_union.mp (padding_space ω q t hi) with init | added
    · obtain ⟨u,hu,rfl⟩ := Finset.mem_image.mp init
      exact Finset.mem_union_left _ (by simpa using hu)
    · exact Finset.mem_union_right _ (Finset.mem_image.mpr ⟨i,added,rfl⟩)

end ExactPatternStream.OnlineReport
end

/- Stage.TrainingPaddingABI -/
section
namespace ExactPatternStream.MachineProof
open DynBrooks

theorem training_padding_places :
    trainingPaddingPlace 1 = 16 ∧ trainingPaddingPlace 3 = 17 ∧
    trainingPaddingPlace 4 = 5 ∧ trainingPaddingPlace 5 = 19 ∧
    trainingPaddingPlace 6 = 20 ∧ trainingPaddingPlace 7 = 21 ∧
    trainingPaddingPlace 8 = 4 ∧ trainingPaddingPlace 9 = 22 ∧ trainingPaddingPlace 10 = 23 := by
  decide

theorem training_padding_cap {w : ℕ} (Q : Program) (coins : ℕ → BitVec w) (c : Config w)
    (seen count : ℕ) (code : Q[c.pc]? = some trainingPaddingCapInstruction)
    (len : c.mem 4 = BitVec.ofNat w seen) (item : c.mem 19 = BitVec.ofNat w count)
    (fit : seen+count < 2^w) :
    let d := step Q coins c
    d.pc = c.pc+1 ∧ (d.mem 22).toNat = seen+count ∧
      d.input = c.input ∧ d.output = c.output ∧ d.coinPos = c.coinPos ∧
      d.written = insert 22 c.written ∧ ∀ j ≠ 22, d.mem j = c.mem j := by
  have exec : step Q coins c = c.assign 22 (c.mem 4+c.mem 19) := by
    simp [step, code, trainingPaddingCapInstruction]
  dsimp only
  rw [exec]
  refine ⟨rfl, ?_, rfl, rfl, rfl, rfl, ?_⟩
  · change (Function.update c.mem 22 (c.mem 4+c.mem 19) 22).toNat = seen+count
    rw [Function.update_self, len, item, ← BitVec.ofNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt fit]
  · intro j h
    simp [Config.assign, Function.update_of_ne h]

end ExactPatternStream.MachineProof
end

/- Stage.TrainingPaddingInline -/
section
namespace ExactPatternStream.MachineProof
open DynBrooks OnlineReport

theorem training_padding_cells : trainingPaddingCells = {4,5,19,20,21,22,23} := by decide

theorem training_padding_inline {w p entry : ℕ} [NeZero p] {Q : Program}
    (placed : AtBoundary Q trainingPaddingKernel (entry+1) trainingPaddingKernel.length)
    (coins : ℕ → BitVec w) (c : Config w) (pc : c.pc=entry)
    (capCode : Q[entry]? = some trainingPaddingCapInstruction)
    (a x : ZMod p) (seen count : ℕ) (hw : 0 < w) (safeP : p*p ≤ 2^w)
    (safeLen : 2*(seen+count) < 2^w)
    (base : (c.mem 16).toNat = a.val) (prime : (c.mem 17).toNat = p)
    (digestVal : (c.mem 5).toNat = x.val) (digestLen : c.mem 4 = BitVec.ofNat w seen)
    (remaining : c.mem 19 = BitVec.ofNat w count) :
    let next := patternStep a (seen,x) (some (.padding count))
    ∃ t, let d := run Q coins c t
      d.pc = entry+1+trainingPaddingKernel.length ∧
      (d.mem 4).toNat = next.1 ∧ (d.mem 5).toNat = next.2.val ∧
      d.input = c.input ∧ d.output = c.output ∧ d.coinPos = c.coinPos ∧
      (∀ j ∉ trainingPaddingCells, d.mem j = c.mem j) ∧
      ∀ s ≤ t, (run Q coins c s).written ⊆ c.written ∪ trainingPaddingCells := by
  let z := step Q coins c
  obtain ⟨nextPC, bound, firstIn, firstOut, firstCoin, firstWrite, firstMem⟩ :=
    training_padding_cap Q coins c seen count (by rw [pc]; exact capCode) digestLen remaining (by omega)
  change z.pc = c.pc+1 at nextPC
  rw [pc] at nextPC
  obtain ⟨a1,a3,a4,a5,_,_,a8,a9,_⟩ := training_padding_places
  have countFits : count < 2^w := by omega
  have seenFits : seen < 2^w := by omega
  obtain ⟨s,done,len,val,inp,out,coin,mem,writes⟩ :=
    relocated_padding_digest trainingPaddingPlace placed coins z nextPC a x count (seen+count)
      seen hw safeP (by omega) safeLen (by omega)
      (by rw [a1, firstMem 16 (by decide)]; exact base)
      (by rw [a3, firstMem 17 (by decide)]; exact prime)
      (by rw [a4, firstMem 5 (by decide)]; exact digestVal)
      (by rw [a5, firstMem 19 (by decide), remaining, BitVec.toNat_ofNat, Nat.mod_eq_of_lt countFits])
      (by rw [a8, firstMem 4 (by decide), digestLen, BitVec.toNat_ofNat, Nat.mod_eq_of_lt seenFits])
      (by rw [a9]; exact bound)
  have after (j : ℕ) : run Q coins c (1+j) = run Q coins z j := by
    rw [run_add]
    rfl
  refine ⟨1+s,?_⟩
  rw [after]
  refine ⟨done,?_,?_,inp.trans firstIn,out.trans firstOut,coin.trans firstCoin,?_,?_⟩
  · simpa [a8, patternStep, appendItem, readItem] using len
  · simpa [a4, patternStep, appendItem, readItem] using val
  · intro j hj
    have off : j ≠ 22 ∧ j ∉ relocatedPaddingCells trainingPaddingPlace := by
      simpa [trainingPaddingCells] using hj
    exact (mem j off.2).trans (firstMem j off.1)
  · intro t ht
    cases t with
    | zero => exact Finset.subset_union_left
    | succ t =>
      rw [show t+1=1+t by omega, after]
      refine (writes t (by omega)).trans ?_
      change z.written ∪ relocatedPaddingCells trainingPaddingPlace ⊆ _
      rw [firstWrite]
      simp [trainingPaddingCells, Finset.union_insert]

end ExactPatternStream.MachineProof
end

/- Stage.TrainingTerminalSink -/
section
namespace ExactPatternStream.MachineProof
open DynBrooks OnlineReport SoundProof ImplementationProof

private theorem lemma92TrainingTerminalSink_terminal_digest_events (L : Level) :
    (patternTail L).map LevelEvent.leaf?=finishPhase L := by
  simp only [patternTail,levelTrace,nodeEvents,finishPhase,completionsOf,List.map_append,
    List.map_flatMap,List.flatMap_map,List.map_map,Function.comp_def,LevelEvent.leaf?,List.map_cons,List.map_nil]

theorem stage_event_length_fits {σ p : ℕ} (P T : List (Fin σ)) (seed : Seeds σ P.length)
    (a : ZMod p) (k w : ℕ) (hm : 1≤ P.length) (hmn : P.length≤ T.length)
    (hn : 3≤ T.length) (alphabet : σ≤ T.length^k) (width : 2*(64*(k+1)+33)*ell T.length≤ w)
    (j : ℕ) (reach : j≤ topIndex (seededBuild P T seed)) (pre rest : List (LevelEvent LeafItem Label)) (e : LevelEvent LeafItem Label) :
    let B := seededBuild P T seed
    let L := lvl B j
    let digest := (pre.map LevelEvent.leaf?).foldl (patternStep a) (0,0)
    patternTail L=pre++e::rest → 2*(patternStep a digest e.leaf?).1 < 2^w := by
  intro B L digest split
  let part := pre++[e]
  have phase : finishPhase L=part.map LevelEvent.leaf? ++ rest.map LevelEvent.leaf? := by
    rw [←lemma92TrainingTerminalSink_terminal_digest_events,split]
    simp only [part,List.map_append,List.map_cons,List.map_nil,List.append_assoc,List.singleton_append]
  have cut : (finishPhase L).take part.length=part.map LevelEvent.leaf? := by
    rw [phase]
    exact List.take_left' (List.length_map _)
  have shape := (CompletenessProof.reachable_shape (seededF seed) (rawStr P) (rawStr T) j reach).1
  have size := training_segment_bound a L.w (L.P.drop 1) (L.stackP.flatMap nodeItems)
    (fun t ht => (shape.width t (List.mem_of_mem_drop ht)).le)
    (by rw [expand_forest]; exact shape.remainder.le) part.length
  have margin := ((seeded_padding_ranges P T seed k hm hmn hn alphabet).2 j reach).1
  have bound := (Nat.mul_le_mul_left 2 size).trans_lt margin
  change 2*(((finishPhase L).take part.length).foldl (patternStep a) (0,0)).1 < _ at bound
  rw [cut] at bound
  have lift := bound.trans_le (Nat.pow_le_pow_right (by decide) width)
  simpa only [part,List.map_append,List.map_cons,List.map_nil,List.foldl_append,List.foldl_cons,
    List.foldl_nil] using lift

end ExactPatternStream.MachineProof
end

/- Stage.PatternPassPromotion -/
section
namespace ExactPatternStream.ImplementationProof
open DynBrooks MachineProof PackedRAM CounterProof SoundProof OnlineReport HashProof SeedRow

theorem PatternPassStorage.frame_exact {σ w j : ℕ} {P T : List (Fin σ)} {seed : Seeds σ P.length} {a c : Config w}
    {payload : ℕ→List Bool} {initial : ℕ→ℕ} (h : PatternPassStorage P T seed j a payload initial)
    (eq : ∀ r, r=14 ∨ r=75 ∨ r=141 ∨ r=171 ∨ r=192 ∨ r=193 ∨ r=194 ∨ r=202 ∨ r=203 ∨ r=205 ∨ 327≤ r ∧ r≤339 ∨ 512≤ r → c.mem r=a.mem r) : PatternPassStorage P T seed j c payload initial := by
  have wide : 512≤(a.mem 328).toNat:=by rw [h.base];exact (Nat.le_add_right _ _).trans (Nat.le_succ _)
  have bits (x : ℕ) : readBit c.mem (a.mem 328).toNat x=readBit a.mem (a.mem 328).toNat x:=by
    have hi : 512≤(a.mem 328).toNat+x/w:=wide.trans (Nat.le_add_right ..)
    rw [readBit,eq _ (by omega)];rfl
  refine ⟨(congrArg BitVec.toNat (eq 327 (by decide))).trans h.word,
    (congrArg BitVec.toNat (eq 328 (by decide))).trans h.base,
    (congrArg BitVec.toNat (eq 329 (by decide))).trans h.firstFree,
    (congrArg BitVec.toNat (eq 330 (by decide))).trans h.label,
    (congrArg BitVec.toNat (eq 331 (by decide))).trans h.slot,
    (congrArg BitVec.toNat (eq 14 (by decide))).trans h.level,
    (congrArg BitVec.toNat (eq 171 (by decide))).trans h.alphabet,
    (congrArg BitVec.toNat (eq 141 (by decide))).trans h.hash,
    (congrArg BitVec.toNat (eq 75 (by decide))).trans h.size,
    (congrArg BitVec.toNat (eq 192 (by decide))).trans h.prime,
    (congrArg BitVec.toNat (eq 193 (by decide))).trans h.block,
    (congrArg BitVec.toNat (eq 194 (by decide))).trans h.pack,(eq 337 (by decide)).trans h.rootBits,
    (eq 338 (by decide)).trans h.precision,(eq 339 (by decide)).trans h.rootTerm,h.lengths,?_,?_,?_⟩
  · rw [eq 328 (by decide)]
    intro r hr
    exact (bits (0+r)).trans (h.image r hr)
  · rw [eq 329 (by decide),eq 328 (by decide)]
    intro r hr;exact (bits r).trans (h.fresh r hr)
  · rw [eq 194 (by decide),eq 328 (by decide)]
    exact h.sampler.frame (fun r hr=> eq r (by omega))

theorem PatternPassStorage.frame {σ w j : ℕ} {P T : List (Fin σ)} {seed : Seeds σ P.length} {a c : Config w}
    {payload : ℕ→List Bool} {initial : ℕ→ℕ} (h : PatternPassStorage P T seed j a payload initial)
    (eq : ∀ r, r=14 ∨ r=75 ∨ r=141 ∨ r=171 ∨ r=192 ∨ r=193 ∨ r=194 ∨ r=202 ∨ r=203 ∨ r=205 ∨ 327≤ r → c.mem r=a.mem r) : PatternPassStorage P T seed j c payload initial := h.frame_exact (fun r hr=> eq r (by omega))

end ExactPatternStream.ImplementationProof
end

/- Stage.TrainingPrefixLock -/
section
namespace ExactPatternStream.ImplementationProof
open OnlineReport SoundProof CompletenessProof Dispatch

private theorem lemma92TrainingPrefixLock_packet_size {I S : Type} (fs : List (FlatStage I S)) (carry : Option Label) :
    (packetSweep fs carry).1.length=fs.length := by
  induction fs generalizing carry with
  | nil => cases carry <;> rfl
  | cons f fs ih =>
    cases carry with
    | none => rfl
    | some v => simp only [packetSweep,List.length_cons,ih]

private theorem lemma92TrainingPrefixLock_sink_lock {p : ℕ} (a : ZMod p) (es : List TextEvent) (q : ProbeAcc p)
    (valid : q.2.2=true → q.1.locked=true) :
    (es.foldl (trainSink a) q).2.2=true → (es.foldl (trainSink a) q).1.locked=true := by
  induction es generalizing q with
  | nil => exact valid
  | cons e es ih =>
    apply ih
    cases e with
    | leaf x => exact valid
    | done x => exact id

theorem train_sweep_lock {S : Type} {p : ℕ} (a : ZMod p) (fs : PatternBank S)
    (q : Probe) (d : ℕ×ZMod p) (x : ℕ) :
    let result:=trainSweep a fs q d x
    result.1.length=fs.length ∧ (result.2.2.2=true →
      ∃ h u c v,result.2.1=.fixed h u c v) := by
  unfold trainSweep
  rw [packet_sweep]
  refine ⟨lemma92TrainingPrefixLock_packet_size ..,?_⟩
  intro locked
  have valid:=lemma92TrainingPrefixLock_sink_lock a _ (q,patternStep a d (some (.one (.sym x))),false) (by simp) locked
  generalize hh : (List.foldl (trainSink a) _ _).1=mode at valid ⊢
  cases mode <;> simp [Probe.locked] at valid ⊢

private theorem lemma92TrainingPrefixLock_sweep_flag {S : Type} {p : ℕ} (a : ZMod p) (fs : PatternBank S)
    (q : Probe) (d : ℕ×ZMod p) (x : ℕ) (openProbe : q.locked=false) :
    let r:=trainSweep a fs q d x
    r.2.1.locked=r.2.2.2 := by
  have fold (es : List TextEvent) (acc : ProbeAcc p) (ok : acc.1.locked=acc.2.2) :
      (es.foldl (trainSink a) acc).1.locked=(es.foldl (trainSink a) acc).2.2 := by
    induction es generalizing acc with
    | nil => exact ok
    | cons e es ih =>
      apply ih
      cases e with
      | leaf _ => exact ok
      | done _ => rfl
  unfold trainSweep
  rw [packet_sweep]
  exact fold _ _ openProbe

theorem training_tick_live {S : Type} {p : ℕ} (install : RowInstaller S) (a : ZMod p)
    {m used : ℕ} {state : TrainingState S p} (live : LiveTraining m used state) (x : ℕ)
    (bound : used< m) : LiveTraining m (used+1) (trainingTick install a state x) := by
  obtain ⟨fs,rows,top,rfl,size,index,fuel,prior,openProbe⟩:=live
  have ready:=train_sweep_lock a fs top.probe top.digest x
  let res:=trainSweep a fs top.probe top.digest x
  change res.1.length=fs.length ∧ (res.2.2.2=true → _) at ready
  by_cases hit : res.2.2.2=true
  · obtain ⟨h,u,c,v,mode⟩:=ready.2 hit
    change res.2.1=.fixed h u c v at mode
    obtain ⟨left,remaining⟩ : ∃ left,top.fuel=left+1 := ⟨top.fuel-1,by omega⟩
    simp only [trainingTick,←show res=trainSweep a fs top.probe top.digest x from rfl,hit,if_true,remaining,mode]
    refine ⟨_,_,_,rfl,?_,?_,?_,?_,rfl⟩ <;> simp only [List.length_append,List.length_cons,List.length_nil] <;> omega
  · simp only [trainingTick,←show res=trainSweep a fs top.probe top.digest x from rfl,hit,if_false]
    exact ⟨_,_,_,rfl,ready.1.trans size,index,fuel,by omega,(lemma92TrainingPrefixLock_sweep_flag a fs top.probe top.digest x openProbe).trans (Bool.eq_false_iff.mpr hit)⟩

private theorem lemma92TrainingPrefixLock_fold_live {S : Type} {p : ℕ} (install : RowInstaller S) (a : ZMod p)
    (m : ℕ) (xs : List ℕ) (used : ℕ) (state : TrainingState S p) (live : LiveTraining m used state)
    (bound : used+xs.length≤ m) : LiveTraining m (used+xs.length) (xs.foldl (trainingTick install a) state) := by
  induction xs generalizing used state with
  | nil => simpa using live
  | cons x xs ih =>
    simp only [List.length_cons] at bound ⊢
    simpa only [List.foldl_cons,Nat.add_right_comm,Nat.add_assoc,Nat.add_left_comm] using
      ih (used+1) _ (training_tick_live install a live x (by omega)) (by omega)

theorem public_training_live {σ p : ℕ} (P T : List (Fin σ)) (seed : Seeds σ P.length) (a : ZMod p) (j : ℕ) :
    let initial : TrainingState LaneMemory p := .reading [] [] ⟨P.length+2,0,1,.symbol .guard,(0,0)⟩
    let state:=((P.take j).map Fin.val).foldl (trainingTick (canonicalRowInstaller seed T.length) a) initial
    LiveTraining P.length (min j P.length) state := by
  intro initial state
  have start : LiveTraining P.length 0 initial := ⟨[],[],_,rfl,rfl,rfl,by simp,by simp,rfl⟩
  simpa only [state,List.length_map,List.length_take,Nat.zero_add] using
    lemma92TrainingPrefixLock_fold_live (canonicalRowInstaller seed T.length) a P.length ((P.take j).map Fin.val) 0 initial start (by simp)

end ExactPatternStream.ImplementationProof
end

/- Stage.RawInputRAM -/
section
namespace ExactPatternStream.MachineProof
open DynBrooks ImplementationProof

theorem seeded_input_word_fits (k n m σ : ℕ) (hmn : m ≤ n) (hn : 3 ≤ n)
    (alphabet : σ ≤ n^k) (symbol : Fin σ) :
    let p : ℕ := residualPrime n m σ
    let w := (2*(64*(k+1)+33))*ell n
    symbol.val+1 < p ∧ symbol.val+1 < 2^w := by
  let p : ℕ := residualPrime n m σ
  have bound := (residualPrime_bounds k n m σ hmn hn alphabet).1
  have power : σ ≤ 2^(4*bigL σ m) := by
    calc
      σ ≤ m+σ := by omega
      _ ≤ 2^Nat.clog 2 (m+σ) := Nat.le_pow_clog (by decide) _
      _ ≤ 2^(4*bigL σ m) := by
        apply Nat.pow_le_pow_right (by decide)
        unfold bigL
        omega
  have residue : symbol.val+1 < p := (Nat.succ_le_of_lt symbol.isLt).trans_lt (power.trans_lt bound)
  have square := residual_square_fits k n m σ hmn hn alphabet
  have primePos : 0 < p := (residualPrime n m σ).property.pos
  have product : p ≤ p*p := Nat.le_mul_of_pos_right _ primePos
  exact ⟨residue,residue.trans_le (product.trans square)⟩

end ExactPatternStream.MachineProof
end

/- Stage.TextPassPacket -/
section
namespace ExactPatternStream.ImplementationProof
open OnlineReport Dispatch

theorem text_packet_rows {S : Type} (limit : ℕ) (fs : List (FlatStage LeafItem S))
    (rows : PaddingRows fs) (x : Option Label) (total : ℕ) :
    PaddingRows (textPacket limit fs x total).1 := by
  induction fs generalizing x total with
  | nil => cases x <;> exact rows
  | cons f fs ih =>
    cases x with
    | none => exact rows
    | some x =>
      let z := f.update f.state x
      let amt := min limit (total+z.2.1*padWidth f.item)
      intro g hg
      change g∈{f with state:=z.1}::(textPacket limit fs z.2.2 amt).1 at hg
      rcases List.mem_cons.mp hg with first | later
      · subst g; exact rows f List.mem_cons_self
      · exact ih (fun v hv => rows v (List.mem_cons_of_mem _ hv)) z.2.2 amt g later

end ExactPatternStream.ImplementationProof
end

/- Stage.TrainingPrefixPosition -/
section
namespace ExactPatternStream.ImplementationProof
open OnlineReport SoundProof CompletenessProof Dispatch MachineProof

private theorem lemma92TrainingPrefixPosition_leaf_probes (items : List LeafItem) :
    (items.map (LevelEvent.leaf (α:=Label))).filterMap LevelEvent.done?=[] := by
  induction items with
  | nil => rfl
  | cons i is ih => simpa [LevelEvent.done?] using ih

theorem public_pattern_compare {σ p w : ℕ} (P T : List (Fin σ)) (seed : Seeds σ P.length)
    (a : ZMod p) (hm : 1≤ P.length) (mn : P.length≤ T.length) (twice : T.length≤2*P.length)
    (j : ℕ) (hj : j< P.length) (fs : PatternBank LaneMemory) (rows : List LearnedRow) (top : TopRegisters p)
    (par : Label) :
    let initial : TrainingState LaneMemory p := .reading [] [] ⟨P.length+2,0,1,.symbol .guard,(0,0)⟩
    let state:=((P.take j).map Fin.val).foldl (trainingTick (canonicalRowInstaller seed T.length) a) initial
    let packet:=(packetSweep fs (some (.raw P[j].val))).2
    state=.reading fs rows top → packet.parent=some par → levelBits σ P.length top.index≤ w →
    trainingProbeComparison (packedLabelWord w σ P.length top.index) par top.probe := by
  intro initial state packet atRead sent fits
  obtain ⟨reach,_,seen,later,pos,probe,_⟩:=public_pattern_event_position P T seed a hm mn twice j hj fs rows top atRead
  let items : List LeafItem:=.one (.sym P[j].val)::packet.leaves
  let before:=seen++items.map LevelEvent.leaf
  let L:=lvl (seededBuild P T seed) top.index
  have cut : patternTail L=before++(.done par::later):=by
    change patternTail L=seen++(.leaf (.one (.sym P[j].val))::(packet.trace++later)) at pos
    simpa only [TopPacket.trace,sent,Option.toList_some,List.map_cons,List.map_nil,List.append_assoc,
      List.cons_append,List.nil_append,before,items] using pos
  have compare:=training_level_compare (w:=w) P T seed hm top.index reach before later par cut fits
  simpa only [before,List.filterMap_append,lemma92TrainingPrefixPosition_leaf_probes,List.append_nil,←probe] using compare

private theorem lemma92TrainingPrefixPosition_pattern_leaf_length {p : ℕ} (a : ZMod p) (items : List LeafItem) (d : ℕ×ZMod p) :
    ((items.map some).foldl (patternStep a) d).1=d.1+(items.flatMap LeafItem.expand).length := by
  induction items generalizing d with
  | nil => simp
  | cons i is ih =>
    cases i <;> simp [patternStep,appendItem,LeafItem.expand,ih,Nat.add_assoc] <;> omega

private theorem lemma92TrainingPrefixPosition_stage_prefix_length {σ p w : ℕ} (P T : List (Fin σ)) (seed : Seeds σ P.length)
    (a : ZMod p) (k : ℕ) (hm : 1≤ P.length) (mn : P.length≤ T.length) (hn : 3≤ T.length) (alphabet : σ≤ T.length^k)
    (wide : 2*(64*(k+1)+33)*ell T.length≤ w) (i : ℕ) (reach : i≤ topIndex (seededBuild P T seed))
    (before afterEvents : TrainingEvents) (pos : patternTail (lvl (seededBuild P T seed) i)=before++afterEvents) :
    2*((before.map LevelEvent.leaf?).foldl (patternStep a) (0,0)).1<2^w := by
  obtain null|⟨pre,e,shape⟩:=List.eq_nil_or_concat before
  · simp [null]
  · rw [List.concat_eq_append] at shape
    subst before
    rw [List.append_assoc,List.singleton_append] at pos
    have fits:=stage_event_length_fits P T seed a k w hm mn hn alphabet wide i reach pre afterEvents e pos
    simpa only [List.map_append,List.map_cons,List.map_nil,List.foldl_append,List.foldl_cons,List.foldl_nil] using fits

theorem public_pattern_padding_fits {σ p w : ℕ} (P T : List (Fin σ)) (seed : Seeds σ P.length)
    (a : ZMod p) (k : ℕ) (hm : 1≤ P.length) (mn : P.length≤ T.length) (twice : T.length≤2*P.length)
    (hn : 3≤ T.length) (alphabet : σ≤ T.length^k) (wide : 2*(64*(k+1)+33)*ell T.length≤ w)
    (j : ℕ) (hj : j< P.length) (fs : PatternBank LaneMemory) (rows : List LearnedRow) (top : TopRegisters p) :
    let initial : TrainingState LaneMemory p := .reading [] [] ⟨P.length+2,0,1,.symbol .guard,(0,0)⟩
    let state:=((P.take j).map Fin.val).foldl (trainingTick (canonicalRowInstaller seed T.length) a) initial
    let packet:=(packetSweep fs (some (.raw P[j].val))).2
    state=.reading fs rows top →
    2*(top.digest.1+1+(packet.leaves.flatMap LeafItem.expand).length)<2^w := by
  intro initial state packet atRead
  obtain ⟨reach,_,seen,later,pos,_,digest⟩:=public_pattern_event_position P T seed a hm mn twice j hj fs rows top atRead
  let items : List LeafItem:=.one (.sym P[j].val)::packet.leaves
  let before:=seen++items.map LevelEvent.leaf
  let rest:=packet.parent.toList.map LevelEvent.done++later
  let L:=lvl (seededBuild P T seed) top.index
  change patternTail L=seen++(.leaf (.one (.sym P[j].val))::(packet.trace++later)) at pos
  have split : patternTail L=before++rest:=by
    simpa only [TopPacket.trace,before,rest,items,List.map_cons,List.append_assoc,List.cons_append] using pos
  have fits:=lemma92TrainingPrefixPosition_stage_prefix_length P T seed a k hm mn hn alphabet wide top.index reach before rest split
  have norm : (items.map (LevelEvent.leaf (α:=Label))).map LevelEvent.leaf?=items.map some := by
    simp only [List.map_map];rfl
  simp only [before,List.map_append,norm,List.foldl_append,←digest,lemma92TrainingPrefixPosition_pattern_leaf_length] at fits
  simpa only [items,List.flatMap_cons,LeafItem.expand,List.singleton_append,List.length_cons,Nat.add_assoc,
    Nat.add_comm 1] using fits

end ExactPatternStream.ImplementationProof
end

/- Stage.TrainingPaddingTotal -/
section
namespace ExactPatternStream.ImplementationProof
open OnlineReport SoundProof CompletenessProof Dispatch

theorem packet_expanded_padding {S : Type} (fs : PatternBank S) (rows : PaddingRows fs)
    (limit : ℕ) (parent : Option Label) (total : ℕ) (bounded : total≤ limit) :
    let spec:=packetSweep fs parent
    let actual:=textPacket limit fs parent total
    actual.1=spec.1 ∧ actual.2.1=min limit (total+(spec.2.leaves.flatMap LeafItem.expand).length) ∧
      actual.2.2=spec.2.parent := by
  have repeated (item : LeafItem) (n : ℕ) :
      ((List.replicate n item).flatMap LeafItem.expand).length=n*item.expand.length := by
    induction n with
    | zero => simp
    | succ n ih => simp only [List.replicate_succ,List.flatMap_cons,List.length_append,ih,Nat.succ_mul];omega
  induction fs generalizing parent total with
  | nil => cases parent <;> exact ⟨rfl,(min_eq_right bounded).symm,rfl⟩
  | cons f fs ih =>
    cases parent with
    | none => exact ⟨rfl,(min_eq_right bounded).symm,rfl⟩
    | some x =>
      let z:=f.update f.state x
      let next:=min limit (total+z.2.1*padWidth f.item)
      have tail : PaddingRows fs:=fun g hg=> rows g (List.mem_cons_of_mem _ hg)
      obtain ⟨st,sum,last⟩:=ih tail z.2.2 next (Nat.min_le_left ..)
      have width : f.item.expand.length=padWidth f.item := by
        have eq:=rows f List.mem_cons_self
        conv_lhs => rw [eq]
        simp [LeafItem.expand]
      change _ ∧ (textPacket limit fs z.2.2 next).2.1 =
        min limit (total+((List.replicate z.2.1 f.item++(packetSweep fs z.2.2).2.leaves).flatMap LeafItem.expand).length) ∧ _
      let updated : FlatStage LeafItem S:={f with state:=z.1}
      refine ⟨congrArg (List.cons updated) st,?_,last⟩
      rw [sum,List.flatMap_append,List.length_append,repeated,width]
      dsimp only [next]
      omega

private theorem lemma92TrainingPaddingTotal_tick_padding {σ m p : ℕ} (seed : Seeds σ m) (n : ℕ) (a : ZMod p)
    (s : TrainingState LaneMemory p) (x : ℕ) (previous : lemma92TrainingPaddingTotal_RowsArePadding s) :
    lemma92TrainingPaddingTotal_RowsArePadding (trainingTick (canonicalRowInstaller seed n) a s x) := by
  cases s with
  | finished _ => trivial
  | reading fs rows top =>
    let r:=trainSweep a fs top.probe top.digest x
    have raw : PaddingRows fs:=previous
    have st:=(packet_expanded_padding fs raw 0 (some (.raw x)) 0 le_rfl).1
    have eq : r.1=(packetSweep fs (some (.raw x))).1:=(train_sweep_discover a fs top.probe top.digest x []).1
    have next : PaddingRows r.1:=eq.symm ▸ st ▸ text_packet_rows 0 fs raw (some (.raw x)) 0
    have extend (row : LearnedRow) : PaddingRows (r.1++[(canonicalRowInstaller seed n row).1]) := by
      intro f hf
      obtain prior|new:=List.mem_append.mp hf
      · exact next f prior
      · have t:=List.mem_singleton.mp new
        subst f
        rfl
    simp only [trainingTick,←show r=trainSweep a fs top.probe top.digest x from rfl]
    split
    · split <;> first | exact extend _ | trivial
    · exact next

theorem public_padding_lanes {σ p : ℕ} (P T : List (Fin σ)) (seed : Seeds σ P.length) (a : ZMod p)
    (j : ℕ) (fs : PatternBank LaneMemory) (rows : List LearnedRow) (top : TopRegisters p) :
    let initial : TrainingState LaneMemory p := .reading [] [] ⟨P.length+2,0,1,.symbol .guard,(0,0)⟩
    ((P.take j).map Fin.val).foldl (trainingTick (canonicalRowInstaller seed T.length) a) initial=.reading fs rows top →
      PaddingRows fs := by
  intro initial received
  have fold (xs : List ℕ) (state : TrainingState LaneMemory p) (old : lemma92TrainingPaddingTotal_RowsArePadding state) :
      lemma92TrainingPaddingTotal_RowsArePadding (xs.foldl (trainingTick (canonicalRowInstaller seed T.length) a) state) := by
    induction xs generalizing state with
    | nil => exact old
    | cons x xs ih => exact ih _ (lemma92TrainingPaddingTotal_tick_padding seed T.length a state x old)
  have ok:=fold ((P.take j).map Fin.val) initial (fun _ h=> by cases h)
  rw [received] at ok
  exact ok

theorem public_pattern_accumulator {σ p w : ℕ} (P T : List (Fin σ)) (seed : Seeds σ P.length)
    (a : ZMod p) (k : ℕ) (hm : 1≤ P.length) (mn : P.length≤ T.length) (twice : T.length≤2*P.length)
    (hn : 3≤ T.length) (alphabet : σ≤ T.length^k) (wide : 2*(64*(k+1)+33)*ell T.length≤ w)
    (j : ℕ) (hj : j< P.length) (fs : PatternBank LaneMemory) (rows : List LearnedRow) (top : TopRegisters p) :
    let initial : TrainingState LaneMemory p := .reading [] [] ⟨P.length+2,0,1,.symbol .guard,(0,0)⟩
    let state:=((P.take j).map Fin.val).foldl (trainingTick (canonicalRowInstaller seed T.length) a) initial
    let spec:=packetSweep fs (some (.raw P[j].val))
    let actual:=textPacket ((2^w-1)/2) fs (some (.raw P[j].val)) 0
    state=.reading fs rows top → actual.1=spec.1 ∧ actual.2.2=spec.2.parent ∧
      actual.2.1=(spec.2.leaves.flatMap LeafItem.expand).length ∧ 2*(top.digest.1+1+actual.2.1)<2^w := by
  intro initial state spec actual received
  have pads:=public_padding_lanes P T seed a j fs rows top received
  have fits:=public_pattern_padding_fits P T seed a k hm mn twice hn alphabet wide j hj fs rows top received
  obtain ⟨st,count,last⟩:=packet_expanded_padding fs pads ((2^w-1)/2) (some (.raw P[j].val)) 0 (Nat.zero_le _)
  change 2*(top.digest.1+1+(spec.2.leaves.flatMap LeafItem.expand).length)<2^w at fits
  change actual.2.1=min ((2^w-1)/2) (0+(spec.2.leaves.flatMap LeafItem.expand).length) at count
  rw [Nat.zero_add,min_eq_right (by omega)] at count
  exact ⟨st,last,count,count.symm ▸ fits⟩

end ExactPatternStream.ImplementationProof
end

/- Stage.PatternPassPacket -/
section
namespace ExactPatternStream.ImplementationProof
open DynBrooks Dispatch OnlineReport

theorem pattern_packet_padding_rows {S : Type} (fs : List (FlatStage LeafItem S)) (rows : PaddingRows fs)
    (carry : Option Label) : ∀ i∈(packetSweep fs carry).2.leaves,i=.padding (padWidth i) := by
  induction fs generalizing carry with
  | nil => cases carry <;> simp [packetSweep]
  | cons f fs ih =>
    cases carry with
    | none => simp [packetSweep]
    | some x =>
      intro i hi
      simp only [packetSweep,List.mem_append] at hi
      rcases hi with lo|high
      · have eq : i=f.item:=(List.eq_of_mem_replicate lo)
        exact eq ▸ rows f List.mem_cons_self
      · exact ih (fun t ht=> rows t (List.mem_cons_of_mem _ ht)) _ i high

private theorem lemma92PatternPassPacket_pattern_pad_fold {p : ℕ} (a : ZMod p) (xs : List LeafItem)
    (onlyPads : ∀ i∈xs,i=.padding (padWidth i)) (d : ℕ×ZMod p) :
    xs.foldl (fun t i=> appendItem a t i) d=appendItem a d (.padding (xs.map padWidth).sum) := by
  induction xs generalizing d with
  | nil => simp [appendItem]
  | cons i xs ih =>
    have h:=onlyPads i List.mem_cons_self
    have step:=ih (fun y hy=> onlyPads y (List.mem_cons_of_mem _ hy)) (appendItem a d i)
    rw [List.foldl_cons,step]
    conv_lhs => arg 2; rw [h]
    simp [appendItem,pow_add,Nat.add_assoc,mul_assoc]

theorem pattern_packet_finish {p : ℕ} {S : Type} (a : ZMod p) (fs : List (FlatStage LeafItem S))
    (rows : PaddingRows fs) (q : Probe) (d : ℕ×ZMod p) (x : ℕ) :
    let packet:=packetSweep fs (some (.raw x))
    trainSweep a fs q d x=(packet.1,finishPatternPacket a q d x (packet.2.leaves.map padWidth).sum packet.2.parent) := by
  intro packet
  let digit:=appendItem a d (.one (.sym x))
  have step (xs : List LeafItem) (t : ℕ×ZMod p) :
       (xs.map (LevelEvent.leaf (α:=Label))).foldl (trainSink a) (q,t,false)=
         (q,xs.foldl (fun u i=> appendItem a u i) t,false) := by
    induction xs generalizing t with
    | nil => rfl
    | cons i xs ih => exact ih (appendItem a t i)
  have pads:=lemma92PatternPassPacket_pattern_pad_fold a packet.2.leaves (pattern_packet_padding_rows fs rows _) digit
  unfold trainSweep
  rw [packet_sweep]
  change (packet.1,packet.2.trace.foldl (trainSink a) (q,digit,false))=_
  simp only [TopPacket.trace,List.foldl_append,step,pads]
  cases h : packet.2.parent <;> rfl

end ExactPatternStream.ImplementationProof
end

/- Stage.PatternPassReceiver -/
section
namespace ExactPatternStream.ImplementationProof
open DynBrooks MachineProof PackedRAM OnlineReport

set_option maxHeartbeats 1100000
set_option maxRecDepth 5000

theorem pattern_receiver_empty {w p e phase : ℕ} [NeZero p] {Q : Program}
    (ω : ℕ→BitVec w) (c : Config w) (site : PatternReceiverAt Q e phase) (pc : c.pc=e)
    (a : ZMod p) (q : Probe) (d : ℕ×ZMod p) (x total : ℕ) (enc : Label→BitVec w)
    (initial : TrainingSinkRep enc (q,d,false) c) (empty : (c.mem 234).msb=false)
    (length : c.mem 230=BitVec.ofNat w total) (digit : (c.mem 18).toNat=(fpEnc p (.sym x)).val)
    (unit : c.mem 8=1) (base : (c.mem 16).toNat=a.val) (prime : (c.mem 17).toNat=p)
    (field : p*p≤2^w) (margin : 2*(d.1+1+total)<2^w) :
    ∃ t,let z:=run Q ω c t
      z.pc=phase ∧ TrainingSinkRep enc (finishPatternPacket a q d x total none) z ∧ z.input=c.input ∧
      z.output=c.output ∧ z.coinPos=c.coinPos ∧ (∀ r,r∉patternReceiverCells → z.mem r=c.mem r) ∧
      ∀ h≤ t,(run Q ω c h).written⊆c.written∪patternReceiverCells := by
  let b:=({c with pc:=e+1} : Config w).assign 19 (c.mem 230)
  have first : run Q ω c 2=b:=by
    simp [run,Function.iterate_succ_apply',step,pc,site.branch,site.total,empty,b]
  have bpc : b.pc=e+2:=rfl
  have b19 : b.mem 19=BitVec.ofNat w total:=by simpa [b,Config.assign] using length
  have beq (r : ℕ) (hr : r≠19) : b.mem r=c.mem r:=Function.update_of_ne hr ..
  have old : b.mem 4=BitVec.ofNat w d.1:=by
    rw [beq 4 (by decide),←initial.digestLength,BitVec.ofNat_toNat,BitVec.setWidth_eq]
  have placed (i : ℕ) (hi : i< trainingLeafOps.length) : Q[b.pc+i]?=trainingLeafOps[i]?.map Assignment.instr:=site.leaf i hi
  obtain ⟨atL,li,lo,lc,lw,lengthL,valueL⟩:=training_leaf_inline Q ω b a d.2 d.1 (.sym x) placed field (by omega) old
    ((congrArg BitVec.toNat (beq 5 (by decide))).trans initial.digestValue) ((beq 8 (by decide)).trans unit)
    ((congrArg BitVec.toNat (beq 16 (by decide))).trans base) ((congrArg BitVec.toNat (beq 17 (by decide))).trans prime)
    ((congrArg BitVec.toNat (beq 18 (by decide))).trans digit)
  let l:=run Q ω b trainingLeafOps.length
  have lpc : l.pc=e+6:=atL.trans (by rw [bpc])
  have lf (r : ℕ) (h4 : r≠4) (h5 : r≠5) : l.mem r=b.mem r:=training_leaf_frame Q ω b placed r h4 h5
  let dx:=appendItem a d (.one (.sym x))
  have lWord : l.mem 4=BitVec.ofNat w dx.1:=by
    rw [←show (l.mem 4).toNat=dx.1 from lengthL,BitVec.ofNat_toNat,BitVec.setWidth_eq]
  have hw : 0< w:=by by_contra! z;simp [show w=0 by omega] at margin
  obtain ⟨s,here,len,hash,pi,po,pp,pf,pw⟩:=training_padding_inline site.pad ω l lpc site.cap a dx.2 dx.1 total hw field margin
    ((congrArg BitVec.toNat ((lf 16 (by decide) (by decide)).trans (beq 16 (by decide)))).trans base)
    ((congrArg BitVec.toNat ((lf 17 (by decide) (by decide)).trans (beq 17 (by decide)))).trans prime)
    valueL lWord ((lf 19 (by decide) (by decide)).trans b19)
  let r:=run Q ω l s
  let z:={r with pc:=phase}
  have jump : run Q ω r 1=z:=by
    have atR : r.pc=e+19:=here
    change step Q ω r=z
    simp [step,atR,site.phaseJump,z]
  have whole : run Q ω c (2+4+s+1)=z:=by
    rw [run_add,run_add,run_add,first];exact jump
  have outside (i : ℕ) (h : i∉patternReceiverCells) : z.mem i=c.mem i:=by
    simp only [patternReceiverCells,Finset.mem_insert,Finset.mem_singleton,not_or] at h
    change r.mem i=c.mem i
    exact (pf i (by rw [training_padding_cells];simp; tauto)).trans ((lf i (by tauto) (by tauto)).trans (beq i (by tauto)))
  have fromC (i : ℕ) (h : i=0 ∨ i=1 ∨ i=2 ∨ i=3 ∨ i=6) : z.mem i=c.mem i:=by
    change r.mem i=c.mem i
    exact (pf i (by rw [training_padding_cells];simp;omega)).trans ((lf i (by omega) (by omega)).trans (beq i (by omega)))
  have state : TrainingSinkRep enc (finishPatternPacket a q d x total none) z:=
    ⟨training_probe_frame _ _ (fun j hj=> fromC j (by simpa using hj)) initial.probe,len,hash,
      (outside 10 (by decide)).trans initial.locked⟩
  have costs : z.written⊆c.written∪patternReceiverCells:=by
    apply (pw s le_rfl).trans
    apply Finset.union_subset _ ((by rw [training_padding_cells];decide : trainingPaddingCells⊆patternReceiverCells).trans Finset.subset_union_right)
    rw [show l.written=b.written∪{4,5} from lw]
    refine Finset.union_subset ?_ ((by decide : ({4,5}:Finset ℕ)⊆patternReceiverCells).trans Finset.subset_union_right)
    change insert 19 c.written⊆_
    exact Finset.insert_subset (Finset.mem_union_right _ (by decide)) Finset.subset_union_left
  refine ⟨2+4+s+1,?_⟩
  dsimp only
  rw [whole]
  exact ⟨rfl,state,pi.trans li,po.trans lo,pp.trans lc,outside,fun h hh=>(run_written_mono Q ω c hh).trans (whole.symm ▸ costs)⟩

theorem pattern_receiver_child {w e phase : ℕ} {Q : Program}
    (ω : ℕ→BitVec w) (c : Config w) (site : PatternReceiverAt Q e phase) (pc : c.pc=e)
    (enc : Label→BitVec w) (u : Label) (q : Probe) (init : trainingProbeRep enc c q)
    (active : q.locked=false) (child : c.mem 242=enc u) (carry : (c.mem 234).msb=true) :
    let z:=run Q ω c 2
    z.pc=e+21 ∧ z.mem 0=enc u ∧ trainingProbeRep enc z q ∧
      z.input=c.input ∧ z.output=c.output ∧ z.coinPos=c.coinPos ∧
      (∀ r,r≠0 → z.mem r=c.mem r) ∧ z.written=insert 0 c.written := by
  let b:={c with pc:=e+20}
  let z:=b.assign 0 (c.mem 242)
  have run : DynBrooks.run Q ω c 2=z:=by simp [DynBrooks.run,Function.iterate_succ_apply',step,pc,site.branch,site.child,b,z,carry]
  rw [run]
  have same (r : ℕ) (h : r≠0) : z.mem r=c.mem r:=Function.update_of_ne h ..
  refine ⟨rfl,by simpa [z,Config.assign,b] using child,?_,rfl,rfl,rfl,same,rfl⟩
  cases q with
  | fixed h u n v => simp [Probe.locked] at active
  | first => exact init
  | symbol h | counting h u n => simpa only [trainingProbeRep,same 1 (by decide),same 2 (by decide),same 3 (by decide),same 6 (by decide)] using init

end ExactPatternStream.ImplementationProof
end

/- Stage.PatternPassReceiverBranch -/
section
namespace ExactPatternStream.ImplementationProof
open DynBrooks MachineProof PackedRAM OnlineReport

set_option maxHeartbeats 850000
set_option maxRecDepth 5500

theorem pattern_receiver_quiet {w p e phase promote : ℕ} [NeZero p] {Q : Program}
    (ω : ℕ→BitVec w) (c : Config w) (site : PatternReceiverAt Q e phase) (pc : c.pc=e)
    (done : ∀ j< trainingDoneOps.length,Q[e+21+j]?=trainingDoneOps[j]?.map Assignment.instr)
    (route : ∀ j<3,Q[e+21+trainingDoneOps.length+j]?=(trainingLockCode phase promote)[j]?)
    (a : ZMod p) (enc : Label→BitVec w) (q : Probe) (d : ℕ×ZMod p) (x total : ℕ) (u : Label)
    (hw : 0< w) (init : trainingProbeRep enc c q) (unit : c.mem 8=1) (active : q.locked=false)
    (child : c.mem 242=enc u) (carry : (c.mem 234).msb=true) (cmp : trainingProbeComparison enc u q)
    (quiet : (probeRead q u).locked=false) :
    let z:=run Q ω c (2+trainingDoneOps.length+2)
    z.pc=phase ∧ TrainingSinkRep enc (finishPatternPacket a q d x total (some u)) z ∧
      z.input=c.input ∧ z.output=c.output ∧ z.coinPos=c.coinPos ∧
      (∀ r, r≠0 → r∉regCells trainingDoneOps → r≠24 → z.mem r=c.mem r) ∧
      ∀ h≤2+trainingDoneOps.length+2,(run Q ω c h).written⊆c.written∪Finset.range 25 := by
  let b:=run Q ω c 2
  obtain ⟨bp,label,rep,bi,bo,bc,bf,bw⟩:=pattern_receiver_child ω c site pc enc u q init active child carry
  have bu : b.mem 8=1:=(bf 8 (by decide)).trans unit
  obtain ⟨sp,si,so,sc,sw,sf,srep,len,val,flag⟩:=training_probe_transition Q ω b a (q,d,false) enc u
    (fun j hj=> by rw [bp];exact done j hj) label bu active rep cmp
  let s:=run Q ω b trainingDoneOps.length
  have s8 : s.mem 8=1:=(sf 8 (by rw [training_done_charge];decide)).trans bu
  have here : s.pc=e+21+trainingDoneOps.length:=sp.trans (congrArg (·+trainingDoneOps.length) bp)
  have falseFlag : s.mem 10=0:=by simpa only [trainSink,quiet,MachineProof.bitWord,Bool.false_eq_true,if_false] using flag
  obtain ⟨zp,zi,zo,zc,zw,zf⟩:=training_lock_dispatch route ω s false hw here falseFlag s8
  let z:=run Q ω s 2
  change ∀ r,r≠24 → z.mem r=s.mem r at zf
  have whole : run Q ω c (2+trainingDoneOps.length+2)=z:=by rw [run_add,run_add]
  change (s.mem 4)=BitVec.ofNat w 0 at len
  change (s.mem 5)=BitVec.ofNat w (0:ZMod p).val at val
  have sink : TrainingSinkRep enc (finishPatternPacket a q d x total (some u)) z:=by
    refine ⟨training_probe_frame enc _ (fun r hr=> zf r (by simp at hr;omega)) srep,?_,?_,(zf 10 (by decide)).trans flag⟩
    · rw [zf 4 (by decide),len];rfl
    · simp [zf 5 (by decide),val,finishPatternPacket]
  have cost : z.written⊆c.written∪Finset.range 25:=by
    rw [show z.written=insert 24 s.written from zw,show s.written=b.written∪regCells trainingDoneOps from sw,
      show b.written=insert 0 c.written from bw,training_done_charge]
    exact Finset.insert_subset (Finset.mem_union_right _ (by decide))
      (Finset.union_subset (Finset.insert_subset (Finset.mem_union_right _ (by decide)) Finset.subset_union_left)
        ((by decide : ({1,2,3,4,5,9,10,11,12}:Finset ℕ)⊆Finset.range 25).trans Finset.subset_union_right))
  dsimp only
  rw [whole]
  exact ⟨zp,sink,zi.trans (si.trans bi),zo.trans (so.trans bo),zc.trans (sc.trans bc),
    fun r h0 hd h24=>(zf r h24).trans ((sf r hd).trans (bf r h0)),fun h hh=>(run_written_mono Q ω c hh).trans (whole.symm ▸ cost)⟩

end ExactPatternStream.ImplementationProof
end

/- Stage.PatternPassPublicReceiver -/
section
namespace ExactPatternStream.ImplementationProof
open DynBrooks MachineProof PackedRAM CounterProof SoundProof OnlineReport

set_option maxRecDepth 5500
set_option maxHeartbeats 900000

theorem public_pattern_packet_model {σ p w : ℕ} (P T : List (Fin σ)) (seed : Seeds σ P.length)
    (a : ZMod p) (k : ℕ) (hm : 1≤ P.length) (mn : P.length≤ T.length) (twice : T.length≤2*P.length)
    (hn : 3≤ T.length) (alphabet : σ≤ T.length^k) (wide : 2*(64*(k+1)+33)*ell T.length≤ w)
    (j : ℕ) (hj : j< P.length) (fs : PatternBank LaneMemory) (rows : List LearnedRow) (top : TopRegisters p) :
    let initial : TrainingState LaneMemory p:=.reading [] [] ⟨P.length+2,0,1,.symbol .guard,(0,0)⟩
    let state:=((P.take j).map Fin.val).foldl (trainingTick (canonicalRowInstaller seed T.length) a) initial
    let actual:=textPacket ((2^w-1)/2) fs (some (.raw P[j].val)) 0
    let step:=trainSweep a fs top.probe top.digest P[j].val
    state=.reading fs rows top →
    step=(actual.1,finishPatternPacket a top.probe top.digest P[j].val actual.2.1 actual.2.2) ∧
      2*(top.digest.1+1+actual.2.1)<2^w := by
  intro initial state actual step atRead
  let spec:=packetSweep fs (some (.raw P[j].val))
  obtain ⟨lanes,parent,size,margin⟩:=public_pattern_accumulator P T seed a k hm mn twice hn alphabet wide j hj fs rows top atRead
  have pads:=public_padding_lanes P T seed a j fs rows top atRead
  have allPads:=pattern_packet_padding_rows fs pads (some (.raw P[j].val))
  have exactSum (ls : List LeafItem) (all : ∀ z∈ls,z=.padding (padWidth z)) :
      (ls.flatMap LeafItem.expand).length=(ls.map padWidth).sum:=by
    induction ls with
    | nil => rfl
    | cons u us ih =>
      have tail:=ih (fun z hz=> all z (List.mem_cons_of_mem _ hz))
      have one : u.expand.length=padWidth u:=by conv_lhs => rw [all u List.mem_cons_self];simp [LeafItem.expand]
      simp only [List.flatMap_cons,List.length_append,List.map_cons,List.sum_cons,one,tail]
  refine ⟨?_,margin⟩
  change actual.1=spec.1 at lanes
  change actual.2.2=spec.2.parent at parent
  change actual.2.1=(spec.2.leaves.flatMap LeafItem.expand).length at size
  rw [lanes,parent,size,exactSum _ allPads]
  exact pattern_packet_finish a fs pads top.probe top.digest P[j].val

theorem public_pattern_quiet_receiver {σ p w e phase promote : ℕ} [NeZero p] {Q : Program}
    (P T : List (Fin σ)) (seed : Seeds σ P.length) (a : ZMod p) (k : ℕ) (hm : 1≤ P.length)
    (mn : P.length≤ T.length) (twice : T.length≤2*P.length) (hn : 3≤ T.length) (alphabet : σ≤ T.length^k)
    (wide : 2*(64*(k+1)+33)*ell T.length≤ w) (j : ℕ) (hj : j< P.length)
    (fs : PatternBank LaneMemory) (rows : List LearnedRow) (top : TopRegisters p)
    (ω : ℕ→BitVec w) (c : Config w) (site : PatternReceiverAt Q e phase) (pc : c.pc=e)
    (done : ∀ i< trainingDoneOps.length,Q[e+21+i]?=trainingDoneOps[i]?.map Assignment.instr)
    (route : ∀ i<3,Q[e+21+trainingDoneOps.length+i]?=(trainingLockCode phase promote)[i]?)
    (room : levelBits σ P.length top.index≤ w)
    (digit : (c.mem 18).toNat=(fpEnc p (.sym P[j].val)).val)
    (unit : c.mem 8=1) (base : (c.mem 16).toNat=a.val) (prime : (c.mem 17).toNat=p) (field : p*p≤2^w) :
    let initial : TrainingState LaneMemory p:=.reading [] [] ⟨P.length+2,0,1,.symbol .guard,(0,0)⟩
    let state:=((P.take j).map Fin.val).foldl (trainingTick (canonicalRowInstaller seed T.length) a) initial
    let actual:=textPacket ((2^w-1)/2) fs (some (.raw P[j].val)) 0
    let step:=trainSweep a fs top.probe top.digest P[j].val
    let enc:=packedLabelWord w σ P.length top.index
    state=.reading fs rows top → TrainingSinkRep enc (top.probe,top.digest,false) c →
    (c.mem 230).toNat=actual.2.1 → TextCarry σ P.length top.index actual.2.2 c.mem → step.2.2.2=false →
    ∃ t,let z:=run Q ω c t
      z.pc=phase ∧ TrainingSinkRep enc step.2 z ∧ z.input=c.input ∧ z.output=c.output ∧ z.coinPos=c.coinPos ∧
      (∀ i, i=8 ∨ i=13 ∨ 14≤ i ∧ i<19 ∨ 25≤ i → z.mem i=c.mem i) ∧
      ∀ h≤ t,(run Q ω c h).written⊆c.written∪Finset.range 25 := by
  intro initial state actual step enc atRead rep total carry quiet
  obtain ⟨model,margin⟩:=public_pattern_packet_model P T seed a k hm mn twice hn alphabet wide j hj fs rows top atRead
  change step=(actual.1,finishPatternPacket a top.probe top.digest P[j].val actual.2.1 actual.2.2) at model
  rw [model] at quiet ⊢
  have len : c.mem 230=BitVec.ofNat w actual.2.1:=by rw [←total];simp
  cases sent : actual.2.2 with
  | none =>
    have flag:=(carry.flag.trans (congrArg Option.isSome sent))
    obtain ⟨t,loc,result,ins,outs,coins,keep,charge⟩:=pattern_receiver_empty ω c site pc a top.probe top.digest P[j].val actual.2.1 enc rep flag len digit unit base prime field margin
    refine ⟨t,loc,by simpa only [sent] using result,ins,outs,coins,?_,?_⟩
    · intro i hi;apply keep;simp [patternReceiverCells];omega
    · exact fun h hh=>(charge h hh).trans (Finset.union_subset_union_right (by decide))
  | some u =>
    obtain ⟨_,par,_,_⟩:=public_pattern_accumulator P T seed a k hm mn twice hn alphabet wide j hj fs rows top atRead
    have parent : (packetSweep fs (some (.raw P[j].val))).2.parent=some u:=par.symm.trans sent
    have cmp:=public_pattern_compare P T seed a hm mn twice j hj fs rows top u atRead parent room
    obtain ⟨fs',rows',top',eqn,_,_,_,_,active⟩:=public_training_live P T seed a j
    change state=.reading fs' rows' top' at eqn
    rw [atRead] at eqn
    cases eqn
    have unlocked : (probeRead top.probe u).locked=false:=by simpa only [sent,finishPatternPacket] using quiet
    have hw : 0< w:=by by_contra! hw;simp [show w=0 by omega] at margin
    obtain ⟨loc,result,ins,outs,coins,keep,charge⟩:=pattern_receiver_quiet ω c site pc done route a enc top.probe top.digest P[j].val actual.2.1 u hw rep.probe unit active (carry.value u sent) (carry.flag.trans (congrArg Option.isSome sent)) cmp unlocked
    refine ⟨_,loc,by simpa only [sent] using result,ins,outs,coins,?_,charge⟩
    intro i hi
    apply keep i (by omega) _ (by omega)
    rw [training_done_charge];simp;omega

end ExactPatternStream.ImplementationProof
end

/- Stage.PublicTrainingTransition -/
section
namespace ExactPatternStream.ImplementationProof
open OnlineReport SoundProof CompletenessProof MachineProof

theorem public_training_quiet {S : Type} {p : ℕ} (install : RowInstaller S) (a : ZMod p)
    (fs : PatternBank S) (rows : List LearnedRow) (top : TopRegisters p) (x : ℕ) :
    let r:=trainSweep a fs top.probe top.digest x
    r.2.2.2=false → trainingTick install a (.reading fs rows top) x=
      .reading r.1 rows {top with probe:=r.2.1,digest:=r.2.2.1} := by
  intro r quiet
  simp only [trainingTick,←show r=trainSweep a fs top.probe top.digest x from rfl,quiet,
    Bool.false_eq_true,if_false]

end ExactPatternStream.ImplementationProof
end

/- Stage.AlternatePatternInvariant -/
section
namespace ExactPatternStream.ImplementationProof
open DynBrooks MachineProof PackedRAM CounterProof HashProof SoundProof OnlineReport SeedRow

set_option maxRecDepth 6500
set_option maxHeartbeats 1500000

theorem public_pattern_state_succ {σ p : ℕ} (P T : List (Fin σ)) (s : Seeds σ P.length)
    (a : ZMod p) (j : ℕ) (hj : j< P.length) :
    publicPatternState P T s a (j+1)=trainingTick (canonicalRowInstaller s T.length) a
      (publicPatternState P T s a j) P[j].val := by
  simp only [publicPatternState,List.take_succ_eq_append_getElem hj,List.map_append,List.foldl_append,
    List.map_cons,List.map_nil,List.foldl_cons,List.foldl_nil]

end ExactPatternStream.ImplementationProof
end

/- Stage.PatternPublicQuietBetween -/
section
namespace ExactPatternStream.ImplementationProof
open DynBrooks MachineProof PackedRAM CounterProof SoundProof OnlineReport

set_option maxRecDepth 6500
set_option maxHeartbeats 1500000

theorem public_pattern_quiet_feed_between (k : ℕ) : ∃ C : ℕ,∀ {σ w e j : ℕ} {Q : Program}
    (P T : List (Fin σ)) (seed : Seeds σ P.length) (hm : 1≤ P.length) (mn : P.length≤ T.length) (twice : T.length≤2*P.length)
    (hn : 3≤ T.length) (alpha : σ≤ T.length^k) (wide : C*ell T.length≤ w)
    (atWord : j< P.length) (row : ℕ→Program)
    (read : ∀ i< trainingInputCode.length,Q[e+i]?=trainingInputCode[i]?)
    (site : PatternSweepAt Q (e+2) row) (ω : ℕ→BitVec w) (c : Config w) (pc : c.pc=e)
    (fs : PatternBank LaneMemory) (rows : List LearnedRow)
    (a : ZMod (residualPrime T.length P.length σ : ℕ)) (top : TopRegisters (residualPrime T.length P.length σ : ℕ))
    (payload : ℕ→List Bool) (initial : ℕ→ℕ) (before after : TextRowMeaning LaneMemory),
    let m:=P.length
    let n:=T.length
    let B:=seededBuild P T seed
    let pr : ℕ:=residualPrime n m σ
    let h:=top.index
    let phase:=patternScanReceiver (e+2) row+21+2858
    let widths:=fun i=>(lvl B i).w
    let counts:=trainedCounts B
    let bank:=fun cut=> PatternPackedRows P T seed h (mixedTextMeaning before after cut) (w:=w)
    let arena:=trainedParentArena w σ m n B h
    let x:=P[j]
    let pkt:=textPacket ((2^w-1)/2) fs (some (.raw x.val)) 0
    let f:=feed c [(streamWords P T).getD j 0]
    let enc:=packedLabelWord w σ m h
    let boot : TrainingState LaneMemory pr:=.reading [] [] ⟨m+2,0,1,.symbol .guard,(0,0)⟩
    let state:=((P.take j).map Fin.val).foldl (trainingTick (canonicalRowInstaller seed n) a) boot
    let step:=trainSweep a fs top.probe top.digest x.val
    0< h → state=.reading fs rows top → step.2.2.2=false →
    (∀ i< trainingDoneOps.length,Q[patternScanReceiver (e+2) row+21+i]?=trainingDoneOps[i]?.map Assignment.instr) →
    (∀ i<3,Q[patternScanReceiver (e+2) row+21+trainingDoneOps.length+i]?=(trainingLockCode phase (patternScanReceiver (e+2) row+21+19))[i]?) →
    PatternPassStorage P T seed h c payload initial → TrainingSinkRep enc (top.probe,top.digest,false) c →
    (c.mem 16).toNat=a.val → (c.mem 17).toNat=pr →
    c.mem 8=1 → c.written⊆arena →
    (∀ i f,fs[i]?=some f → padWidth f.item=widths i ∧ before i f (payload i)) →
    (∀ ls stage rest tot,TextVisit ((2^w-1)/2) fs (.raw x.val) ls (stage::rest) none tot →
      ∀ i f,(ls++stage::rest)[i]?=some f → ls.length ≤ i → ∀ bits,before i f bits → after i f bits) →
    (∀ ls stage rest a tot,TextVisit ((2^w-1)/2) fs (.raw x.val) ls (stage::rest) (some a) tot →
      let pcRow:=patternScanEntry (e+2)+82
      TextRowEvaluatorBetween Q ω σ m n (promotionHeapBase w σ m) h ((2^w-1)/2) pcRow (pcRow+(row pcRow).length)
        counts widths (bank ls.length) (bank (ls.length+1)) arena ls stage rest a tot) →
    ∃ t,let z:=run Q ω f t
      z.pc=phase ∧ z.input=[] ∧ z.output=c.output ∧ z.coinPos=c.coinPos ∧
      TrainingSinkRep enc step.2 z ∧
      (∃ new,PatternPassStorage P T seed h z new initial ∧
        ∀ i st,step.1[i]?=some st → padWidth st.item=widths i ∧ after i st (new i)) ∧
      (∀ r,r=8 ∨ r=13 ∨ r=14 ∨ r=15 ∨ r=16 ∨ r=17 ∨ r=32 ∨ r=170 ∨ r=172 → z.mem r=c.mem r) ∧
      ∀ v≤ t,(run Q ω f v).written⊆arena:=by
  obtain ⟨W,walk⟩:=public_pattern_scan_from_read_between k
  let C:=max W (2*(64*(k+1)+33))
  refine ⟨C,?_⟩
  intro σ w e j Q P T seed hm mn twice hn alpha wide atWord row read site ω c pc fs rows a top payload initial before after m n B pr h phase widths counts bank arena x pkt f enc boot state step pos atRead quiet done route data old base prime unit used meanings stopEarly child
  letI : NeZero pr:=⟨(residualPrime n m σ).property.ne_zero⟩
  have A : W*ell n≤ w:=(Nat.mul_le_mul_right _ (le_max_left ..)).trans wide
  have D : 2*(64*(k+1)+33)*ell n≤ w:=(Nat.mul_le_mul_right _ (le_max_right ..)).trans wide
  obtain ⟨fs',rows',top',eqn,len,index,_,_,active⟩:=public_training_live P T seed a j
  change state=.reading fs' rows' top' at eqn
  rw [atRead] at eqn
  cases eqn
  have live:=(public_pattern_event_position P T seed a hm mn twice j atWord fs rows top atRead).1
  obtain ⟨s,bp,be,bo,bc,rep,amount,carry,digit,⟨new,store,rel⟩,keep,charge⟩:=walk P T seed hm mn twice hn alpha A atWord pos live row read site ω c pc fs
    (len.trans index.symm) top.probe top.digest active payload initial before after data old unit used meanings stopEarly child
  let b:=run Q ω f s
  have field : pr*pr≤2^w:=(residual_square_fits k n m σ mn hn alpha).trans (Nat.pow_le_pow_right (by decide) D)
  have digitB : (b.mem 18).toNat=(fpEnc pr (.sym x.val)).val:=by
    rw [show (b.mem 18).toNat=x.val+1 from digit,fpEnc,ZMod.val_natCast,Nat.mod_eq_of_lt (seeded_input_word_fits k n m σ mn hn alpha x).1]
  have room:=(seeded_label_word_fits k n m σ h mn hn twice (lt_of_le_of_lt (Nat.zero_le _) (P[0]'hm).isLt) alpha).trans D
  obtain ⟨t,loc,res,zi,zo,zc,kept,foot⟩:=public_pattern_quiet_receiver P T seed a k hm mn twice hn alpha D j atWord fs rows top ω b site.recv bp
    done route room digitB ((keep 8 (by decide)).trans unit) ((congrArg BitVec.toNat (keep 16 (by decide))).trans base)
    ((congrArg BitVec.toNat (keep 17 (by decide))).trans prime) field atRead rep amount carry quiet
  let z:=run Q ω b t
  have after : PatternPassStorage P T seed h z new initial:=store.frame (fun r hr=> kept r (by omega))
  have model:=(public_pattern_packet_model P T seed a k hm mn twice hn alpha D j atWord fs rows top atRead).1
  have lanes : step.1=pkt.1:=congrArg Prod.fst model
  have full : run Q ω f (s+t)=z:=run_add ..
  have low : Finset.range 25⊆arena:=(Finset.range_mono (by decide : 25≤512)).trans (Finset.subset_union_left.trans Finset.subset_union_left)
  have arenaZ : z.written⊆arena:=(foot t le_rfl).trans (Finset.union_subset (charge s le_rfl) low)
  refine ⟨s+t,?_⟩
  dsimp only
  rw [full]
  exact ⟨loc,zi.trans be,zo.trans bo,zc.trans bc,res,⟨new,after,by rw [lanes];exact rel⟩,
    fun r hr=>(kept r (by omega)).trans (keep r hr),
    fun v hv=>(run_written_mono Q ω f hv).trans (full.symm ▸ arenaZ)⟩

end ExactPatternStream.ImplementationProof
end

/- Stage.AlternatePatternStep -/
section
namespace ExactPatternStream.ImplementationProof
open DynBrooks MachineProof PackedRAM CounterProof HashProof SoundProof OnlineReport SeedRow

set_option maxRecDepth 6000
set_option maxHeartbeats 1200000
attribute [local irreducible] DynBrooks.run

theorem pattern_quiet_core (k : ℕ) : ∃ C : ℕ,∀ {σ w j : ℕ} {Q : Program}
    (P T : List (Fin σ)) (s : Seeds σ P.length) (hm : 1≤ P.length) (mn : P.length≤ T.length)
    (twice : T.length≤2*P.length) (hn : 3≤ T.length) (alpha : σ≤ T.length^k) (wide : C*ell T.length≤ w)
    (hj : j< P.length) (row : ℕ→Program) (sites : PatternWordSites Q row) (ω : Tape w) (c : Config w) (pc : c.pc=3310)
    (a : ZMod (residualPrime T.length P.length σ : ℕ)) (meaning : ℕ→TextRowMeaning LaneMemory)
    (child : PatternChildKernels P T s a ω Q row meaning)
    (fs : PatternBank LaneMemory) (rows : List LearnedRow) (top : TopRegisters (residualPrime T.length P.length σ : ℕ))
    (payload : ℕ→List Bool) (initial : ℕ→ℕ),
    let p : ℕ:=residualPrime T.length P.length σ
    letI : NeZero p:=⟨(residualPrime T.length P.length σ).property.ne_zero⟩
    publicPatternState P T s a j=.reading fs rows top → 0< top.index →
    PatternReadRegisters P a top c → PatternPassStorage P T s top.index c payload initial →
    PromotionRowCursor σ P.length p ω a top.index c.coinPos → PatternRowFields P T s (meaning j) fs payload →
    c.written⊆trainedParentArena w σ P.length T.length (seededBuild P T s) top.index →
    (trainSweep a fs top.probe top.digest P[j].val).2.2.2=false →
    PatternWordResult P T s a ω Q row (meaning (j+1)) j c := by
  obtain ⟨C,walk⟩:=public_pattern_quiet_feed_between k
  refine ⟨C,?_⟩
  intro σ w j Q P T s hm mn twice hn alpha wide hj row sites ω c pc a meaning child fs rows top payload initial p
    state pos regs data cur fields arena quiet
  letI : NeZero p:=⟨(residualPrime T.length P.length σ).property.ne_zero⟩
  let f:=feed c [(streamWords P T).getD j 0]
  let r:=trainSweep a fs top.probe top.digest P[j].val
  let newTop:={top with probe:=r.2.1,digest:=r.2.2.1}
  obtain ⟨t,atDispatch,inp,out,coins,sink,⟨new,stored,agree⟩,frame,foot⟩:=
    walk P T s hm mn twice hn alpha wide hj row sites.read sites.sweep ω c pc fs rows a top payload initial (meaning j) (meaning (j+1))
      pos state quiet sites.done sites.route data regs.sink regs.residual regs.modulus regs.unit arena fields (child.stopped j hj fs rows top state) (child.evaluator j hj fs rows top state)
  let z:=run Q ω f t
  have after : publicPatternState P T s a (j+1)=.reading r.1 rows newTop:=by
    rw [public_pattern_state_succ P T s a j hj,state]
    exact public_training_quiet (canonicalRowInstaller s T.length) a fs rows top P[j].val quiet
  have eq : (r.2.1,r.2.2.1,false)=r.2:=by rw [←quiet]
  have newRegs : PatternReadRegisters P a newTop z:=by
    refine ⟨?_,(frame 13 (by decide)).trans regs.width,(frame 15 (by decide)).trans regs.fuel,
      (frame 8 (by decide)).trans regs.unit,(congrArg BitVec.toNat (frame 16 (by decide))).trans regs.residual,
      (congrArg BitVec.toNat (frame 17 (by decide))).trans regs.modulus,(congrArg BitVec.toNat (frame 32 (by decide))).trans regs.deadline⟩
    change TrainingSinkRep _ (r.2.1,r.2.2.1,false) _
    rw [eq];exact sink
  exact ⟨z,⟨t,rfl⟩,atDispatch,inp,out,frame 172 (by decide),r.1,rows,newTop,new,initial,after,pos,newRegs,
    stored,coins.symm ▸ cur,agree,foot t le_rfl⟩

end ExactPatternStream.ImplementationProof
end

open ExactPatternStream
open ExactPatternStream.ImplementationProof
open DynBrooks MachineProof PackedRAM CounterProof HashProof SoundProof OnlineReport SeedRow

theorem solution (k : ℕ) : ∃ C : ℕ,∀ {σ w j : ℕ} {Q : Program}
    (P T : List (Fin σ)) (s : Seeds σ P.length) (hm : 1≤ P.length) (mn : P.length≤ T.length)
    (twice : T.length≤2*P.length) (hn : 3≤ T.length) (alpha : σ≤ T.length^k) (wide : C*ell T.length≤ w)
    (hj : j< P.length) (row : ℕ→Program) (sites : PatternWordSites Q row) (ω : Tape w) (c : Config w) (pc : c.pc=3310)
    (a : ZMod (residualPrime T.length P.length σ : ℕ)) (meaning : ℕ→TextRowMeaning LaneMemory)
    (child : PatternChildKernels P T s a ω Q row meaning)
    (fs : PatternBank LaneMemory) (rows : List LearnedRow) (top : TopRegisters (residualPrime T.length P.length σ : ℕ))
    (payload : ℕ→List Bool) (initial : ℕ→ℕ),
    let p : ℕ:=residualPrime T.length P.length σ
    letI : NeZero p:=⟨(residualPrime T.length P.length σ).property.ne_zero⟩
    publicPatternState P T s a j=.reading fs rows top → 0< top.index →
    PatternReadRegisters P a top c → PatternPassStorage P T s top.index c payload initial →
    PromotionRowCursor σ P.length p ω a top.index c.coinPos → PatternRowFields P T s (meaning j) fs payload →
    c.written⊆trainedParentArena w σ P.length T.length (seededBuild P T s) top.index →
    (trainSweep a fs top.probe top.digest P[j].val).2.2.2=false →
    PatternWordResult P T s a ω Q row (meaning (j+1)) j c :=
  @ExactPatternStream.ImplementationProof.pattern_quiet_core k
