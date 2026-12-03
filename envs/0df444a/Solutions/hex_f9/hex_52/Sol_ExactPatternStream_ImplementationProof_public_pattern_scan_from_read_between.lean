-- Prove2me | solution 1 for ExactPatternStream.ImplementationProof.public_pattern_scan_from_read_between
-- status  : ACCEPTED   (prove)
-- author  : @cecece
-- created : 2026-12-02T21:48:47.243157+00:00
-- url     : https://prove2.me/submissions/38ef9e58-ef4e-4d02-9cac-c62ca7d512f2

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

/- Stage.Run -/
section
namespace ExactPatternStream.MachineProof
open DynBrooks

variable {w : ℕ} (Q : Program) (ω : ℕ → BitVec w)

@[simp] theorem run_zero (c : Config w) : run Q ω c 0 = c := rfl

theorem run_succ (c : Config w) (t : ℕ) :
    run Q ω c (t+1) = step Q ω (run Q ω c t) := Function.iterate_succ_apply' _ _ _

theorem run_add (c : Config w) (a b : ℕ) : run Q ω c (a+b) = run Q ω (run Q ω c a) b := by
  rw [Nat.add_comm, run, Function.iterate_add_apply]
  rfl

end ExactPatternStream.MachineProof
end

/- Stage.Assembler -/
section
namespace ExactPatternStream.MachineProof
open DynBrooks

theorem Reach.trans {w : ℕ} {Q : Program} {ω : ℕ → BitVec w} {a b c : Config w}
    (h : Reach Q ω a b) (k : Reach Q ω b c) : Reach Q ω a c := by
  obtain ⟨u,rfl⟩ := h
  obtain ⟨v,rfl⟩ := k
  exact ⟨u+v, run_add Q ω a u v⟩

end ExactPatternStream.MachineProof
end

/- Stage.PackedWord -/
section
namespace ExactPatternStream.PackedRAM
open DynBrooks MachineProof

theorem extract_word {w : ℕ} (hw : 0< w) (x : BitVec w) (j : ℕ) :
    (x >>> j) &&& 1 = bitWord w (x.getLsbD j) := by
  ext k hk
  rw [←BitVec.getLsbD_eq_getElem hk,←BitVec.getLsbD_eq_getElem hk]
  by_cases h : k=0 <;> cases hv : x.getLsbD j <;> simp [bitWord,h,hw,hv]

end ExactPatternStream.PackedRAM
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

/- Stage.StreamingTrigger -/
section
namespace ExactPatternStream.ImplementationProof
open ExactPatternStream

theorem trigger_state_count (c : ℕ) : Fintype.card (TriggerState c)=2*(c+2) := by
  simp [TriggerState,Nat.mul_comm]

end ExactPatternStream.ImplementationProof
end

/- Stage.PackedBudgetRate -/
section
namespace ExactPatternStream.ImplementationProof
open ExactPatternStream ResidualProof

theorem packed_parameter_bounds (k : ℕ) :
    ∃ C : ℕ, ∀ n m σ : ℕ, 3≤ n → 1 ≤ m → m≤ n → 1≤ σ → σ≤ n^k →
      (bigL σ m:ℝ) ≤ C*Real.logb 2 n ∧
      (hashB σ m:ℝ) ≤ C*Real.logb 2 (Real.logb 2 n) ∧
      (CounterProof.slotBits (kCnt σ m) n : ℝ) ≤ C*Real.logb 2 (Real.logb 2 n) := by
  let A : ℕ := 64*(k+1)+33
  let r : ℝ := Real.logb 2 (Real.logb 2 3)
  have h2 : (1:ℝ)<2 := by norm_num
  have h3 : (1:ℝ)< Real.logb 2 3 := by
    rw [← Real.logb_self_eq_one h2]; apply Real.logb_lt_logb h2 <;> norm_num
  have hr : 0< r := Real.logb_pos h2 h3
  obtain ⟨D,hD⟩ := exists_nat_ge ((16*Real.logb 2 A+20)/r)
  let C := A+D+17
  refine ⟨C,?_⟩
  intro n m σ hn hm hmn hσ hσn
  let x := Real.logb 2 n
  let y := Real.logb 2 x
  let L := bigL σ m
  have hlarge : Real.logb 2 3 ≤ x :=
    Real.logb_le_logb_of_le h2 (by norm_num) (by exact_mod_cast hn)
  have hy : r ≤ y := Real.logb_le_logb_of_le h2 (by linarith) hlarge
  have hx : 0< x := by linarith
  have hy0 : 0< y := by linarith
  have hA : 0<(A:ℝ) := by dsimp [A]; positivity
  have hLpos : 0< L := by
    have : 0< Nat.clog 2 (m+σ) := Nat.clog_pos (by decide) (by omega)
    dsimp [L,bigL]; omega
  have hLr : (0:ℝ)< L := by exact_mod_cast hLpos
  obtain ⟨hprime,hlog⟩ := residualPrime_bounds k n m σ hmn hn hσn
  have hl : Real.logb 2 ((2:ℝ)^(4*L)) ≤ Real.logb 2 (residualPrime n m σ:ℕ) :=
    Real.logb_le_logb_of_le h2 (by positivity) (by exact_mod_cast hprime.le)
  rw [Real.logb_pow,Real.logb_self_eq_one h2,mul_one] at hl
  change _ ≤ (A:ℝ)*x at hlog
  push_cast at hl
  have hLB : (L:ℝ)≤(A:ℝ)*x := by linarith
  have hcl : Nat.clog 2 L ≤ Nat.log 2 L+1 :=
    Nat.clog_le_of_le_pow (Nat.lt_pow_succ_log_self (by decide) L).le
  have hcl' : (Nat.clog 2 L:ℝ)≤(Nat.log 2 L:ℝ)+1 := by exact_mod_cast hcl
  have hlogL : (Nat.log 2 L:ℝ)≤ Real.logb 2 L := by simpa using Real.natLog_le_logb L 2
  have hlogL' := Real.logb_le_logb_of_le h2 hLr hLB
  rw [Real.logb_mul hA.ne' hx.ne'] at hlogL'
  change _ ≤ Real.logb 2 A+y at hlogL'
  have hconst : 16*Real.logb 2 A+20 ≤ (D:ℝ)*y :=
    ((div_le_iff₀ hr).mp hD).trans (mul_le_mul_of_nonneg_left hy (by positivity))
  have hb : (hashB σ m:ℝ) ≤ ((D:ℝ)+16)*y-4 := by
    change ((16*Nat.clog 2 L:ℕ):ℝ) ≤ _
    push_cast; nlinarith
  have hwidth := (packed_widths hσ hm).2.2 1 (by decide)
  have hkc : kCnt σ m ≤ hashB σ m := by
    simp only [levelBits,if_neg (by decide : (1:ℕ)≠0),bCnt] at hwidth
    omega
  have hkc' : (kCnt σ m:ℝ)≤ hashB σ m := by exact_mod_cast hkc
  have hnlog : 1≤ Nat.log 2 n := Nat.le_log_of_pow_le (by decide) (by simpa using (show 2≤ n by omega))
  have hs : Nat.clog 2 (Nat.log 2 n+1)≤ Nat.log 2 (Nat.log 2 n)+1 :=
    Nat.clog_le_of_le_pow (Nat.lt_pow_succ_log_self (by decide) (Nat.log 2 n))
  have hsc : (Nat.clog 2 (Nat.log 2 n+1):ℝ)≤(Nat.log 2 (Nat.log 2 n):ℝ)+1 := by exact_mod_cast hs
  have hinner : (Nat.log 2 n:ℝ)≤ x := by simpa [x] using Real.natLog_le_logb n 2
  have houter : (Nat.log 2 (Nat.log 2 n):ℝ)≤ y :=
    (show _≤ Real.logb 2 (Nat.log 2 n:ℝ) by simpa using Real.natLog_le_logb (Nat.log 2 n) 2).trans
      (Real.logb_le_logb_of_le h2 (by exact_mod_cast (show 0 < Nat.log 2 n by omega)) hinner)
  have hC1 : (A:ℝ)≤ C := by dsimp [C]; push_cast; linarith [show 0≤(D:ℝ) by positivity]
  have hC2 : (D:ℝ)+17 ≤ C := by dsimp [C]; push_cast; linarith
  refine ⟨hLB.trans (mul_le_mul_of_nonneg_right hC1 hx.le),?_,?_⟩
  · change _ ≤ (C:ℝ)*y
    nlinarith [mul_le_mul_of_nonneg_right hC2 hy0.le]
  · change ((kCnt σ m+2+Nat.clog 2 (Nat.log 2 n+1):ℕ):ℝ) ≤ (C:ℝ)*y
    push_cast
    nlinarith [mul_le_mul_of_nonneg_right hC2 hy0.le]

end ExactPatternStream.ImplementationProof
end

/- Stage.PackedBudgetState -/
section
namespace ExactPatternStream.ImplementationProof
open ExactPatternStream ResidualProof

theorem aux_budget_sum {σ : ℕ} (P T : List (Fin σ)) (ω : Seeds σ P.length)
    (n : ℕ) (hm : 1≤ P.length) {j : ℕ} (hj : j≤ topIndex (seededBuild P T ω)) :
    (∑ i ∈ Finset.range j, levelAuxBits σ P.length n (seededBuild P T ω) i) ≤
      (4*hashB σ P.length + 8 + 2*CounterProof.slotBits (kCnt σ P.length) n)*bigL σ P.length := by
  let B := seededBuild P T ω
  let L := bigL σ P.length
  let b := hashB σ P.length
  let S := CounterProof.slotBits (kCnt σ P.length) n
  let d := fun i => Nat.clog 2 ((lvl B i).c+2)
  have hσ : 1≤ σ := lt_of_le_of_lt (Nat.zero_le _) (P[0]'hm).isLt
  obtain ⟨_,hz,hp⟩ := packed_widths hσ hm
  have hlocal (i : ℕ) : levelAuxBits σ P.length n B i ≤
      (4*b+6+2*S)*d i+(if i=0 then 2*L else 0) := by
    let c := (lvl B i).c
    have hd : 1≤ d i := Nat.clog_pos (by decide) (by omega : 1<(lvl B i).c+2)
    have htr : Nat.clog 2 (Fintype.card (TriggerState c)) ≤ d i+1 := by
      rw [trigger_state_count]
      apply Nat.clog_le_of_le_pow
      have h : c+2 ≤ 2^d i := Nat.le_pow_clog (by decide) _
      rw [pow_succ]; omega
    have hw : levelBits σ P.length i ≤ 2*b*d i + (if i=0 then L else 0) := by
      by_cases hi : i=0
      · subst i; simpa using hz.trans (Nat.le_add_left L (2*b*d 0))
      · simp only [if_neg hi,add_zero]
        exact (hp i (by omega)).trans (Nat.le_mul_of_pos_right _ hd)
    change 2*levelBits σ P.length i + Nat.clog 2 (Fintype.card (TriggerState c)) + d i +
      3 + (d i+1)*S ≤ _
    split_ifs at * <;> nlinarith [Nat.le_mul_of_pos_left S hd]
  have hcost : (∑ i ∈ Finset.range j, d i) ≤ L := WeightProof.cost_bound P T ω hm hj
  have hone : (∑ i ∈ Finset.range j, if i=0 then 2*L else 0) ≤ 2*L := by
    simp only [Finset.sum_ite_eq',Finset.mem_range]
    split_ifs <;> omega
  calc
    _ ≤ ∑ i ∈ Finset.range j, ((4*b+6+2*S)*d i+(if i=0 then 2*L else 0)) :=
      Finset.sum_le_sum fun i _ => hlocal i
    _ ≤ _ := by
      rw [Finset.sum_add_distrib,← Finset.mul_sum]
      change _ ≤ (4*b+8+2*S)*L
      nlinarith [Nat.mul_le_mul_left (4*b+6+2*S) hcost]

end ExactPatternStream.ImplementationProof
end

/- Stage.CountHeader -/
section
namespace ExactPatternStream.ImplementationProof
open ExactPatternStream

theorem countHeader_len (c : ℕ) : (countHeader c).length=2*Nat.clog 2 (c+2)+1 := by
  simp [countHeader,natBits]; omega

end ExactPatternStream.ImplementationProof
end

/- Stage.CountRecordBudget -/
section
namespace ExactPatternStream.ImplementationProof
open ExactPatternStream ResidualProof

private theorem lemma92CountRecordBudget_count_hash_sum {σ : ℕ} (P T : List (Fin σ)) (ω : Seeds σ P.length)
    (hm : 1≤ P.length) {j : ℕ} (hj : j≤ topIndex (seededBuild P T ω)) :
    (∑ i ∈ Finset.range j,countHashBits σ P.length i (lvl (seededBuild P T ω) i).c) ≤
      680*hashB σ P.length*bigL σ P.length := by
  let B := seededBuild P T ω
  let L := bigL σ P.length
  let d := fun i => Nat.clog 2 ((lvl B i).c+2)
  have cost : (∑ i ∈ Finset.range j,d i) ≤ L := WeightProof.cost_bound P T ω hm hj
  have head : (∑ i ∈ Finset.range j, if i=0 then L else 0) ≤ L := by
    simp only [Finset.sum_ite_eq',Finset.mem_range]
    split_ifs <;> omega
  change (∑ i ∈ Finset.range j,(170*hashB σ P.length*(3*d i+(if i=0 then L else 0)))) ≤ _
  rw [←Finset.mul_sum,Finset.sum_add_distrib,←Finset.mul_sum]
  change _ ≤ 680*hashB σ P.length*L
  nlinarith [Nat.mul_le_mul_left (170*hashB σ P.length) (show 3*(∑ i ∈ Finset.range j,d i)+
    (∑ i ∈ Finset.range j,if i=0 then L else 0)≤4*L by omega)]

theorem count_records_sum {σ : ℕ} (P T : List (Fin σ)) (ω : Seeds σ P.length) (n : ℕ)
    (hm : 1≤ P.length) {j : ℕ} (hj : j≤ topIndex (seededBuild P T ω)) :
    (∑ i ∈ Finset.range j,((countHeader (lvl (seededBuild P T ω) i).c).length+
      countPayloadBits σ P.length n i (lvl (seededBuild P T ω) i).c)) ≤
      (1364*hashB σ P.length+14+2*CounterProof.slotBits (kCnt σ P.length) n)*bigL σ P.length := by
  let B := seededBuild P T ω
  let L := bigL σ P.length
  let d := fun i => Nat.clog 2 ((lvl B i).c+2)
  let q := fun i => countHashBits σ P.length i (lvl B i).c
  let aux := levelAuxBits σ P.length n B
  have cost : (∑ i ∈ Finset.range j,d i) ≤ L := WeightProof.cost_bound P T ω hm hj
  have depth : j≤ L := by
    calc
      j = ∑ _i ∈ Finset.range j,1 := by simp
      _ ≤ ∑ i ∈ Finset.range j,d i := Finset.sum_le_sum fun i _ =>
        Nat.clog_pos (by decide) (by omega : 1<(lvl B i).c+2)
      _ ≤ L := cost
  have hs := lemma92CountRecordBudget_count_hash_sum P T ω hm hj
  change (∑ i ∈ Finset.range j,q i) ≤ 680*hashB σ P.length*L at hs
  have ha := aux_budget_sum P T ω n hm hj
  change (∑ i ∈ Finset.range j,aux i) ≤ (4*hashB σ P.length+8+2*CounterProof.slotBits (kCnt σ P.length) n)*L at ha
  have per (i:ℕ) (_ : i∈Finset.range j) :
      (countHeader (lvl B i).c).length + countPayloadBits σ P.length n i (lvl B i).c =
        2*q i+aux i+3*d i+3 := by
    simp [countHeader_len,countPayloadBits,aux,levelAuxBits,trigger_state_count,d,q,Nat.mul_comm]
    <;> omega
  rw [Finset.sum_congr rfl per]
  simp only [Finset.sum_add_distrib,←Finset.mul_sum,Finset.sum_const,Finset.card_range,smul_eq_mul]
  change _ ≤ (1364*hashB σ P.length+14+2*CounterProof.slotBits (kCnt σ P.length) n)*L
  nlinarith

theorem count_records_rate (k : ℕ) : ∃ E : ℕ, ∀ {σ n : ℕ} (P T : List (Fin σ))
    (ω : Seeds σ P.length), 3≤ n → 1≤ P.length → P.length≤ n → σ≤ n^k →
    ∀ j ≤ topIndex (seededBuild P T ω),
      ((∑ i ∈ Finset.range j,((countHeader (lvl (seededBuild P T ω) i).c).length+
        countPayloadBits σ P.length n i (lvl (seededBuild P T ω) i).c) : ℕ):ℝ) ≤
        E*Real.logb 2 n*Real.logb 2 (Real.logb 2 n) := by
  obtain ⟨C,hC⟩ := packed_parameter_bounds k
  let r := Real.logb 2 (Real.logb 2 3)
  have h2 : (1:ℝ)<2 := by norm_num
  have h3 : (1:ℝ)< Real.logb 2 3 := by
    rw [← Real.logb_self_eq_one h2]; apply Real.logb_lt_logb h2 <;> norm_num
  have hr : 0< r := Real.logb_pos h2 h3
  obtain ⟨D,hD⟩ := exists_nat_ge (14/r)
  refine ⟨(1366*C+D)*C,?_⟩
  intro σ n P T ω hn hm hmn hσn j hj
  let x := Real.logb 2 n
  let y := Real.logb 2 x
  have hx3 : Real.logb 2 3 ≤ x := Real.logb_le_logb_of_le h2 (by norm_num) (by exact_mod_cast hn)
  have hy : r ≤ y := Real.logb_le_logb_of_le h2 (by linarith) hx3
  have h0 : 0≤ y := by linarith
  have hconst : 14≤(D:ℝ)*y :=
    ((div_le_iff₀ hr).mp hD).trans (mul_le_mul_of_nonneg_left hy (by positivity))
  have hσ : 1≤ σ := lt_of_le_of_lt (Nat.zero_le _) (P[0]'hm).isLt
  obtain ⟨hL,hb,hS⟩ := hC n P.length σ hn hm hmn hσ hσn
  change _ ≤ (C:ℝ)*x at hL
  change _ ≤ (C:ℝ)*y at hb hS
  have hs := count_records_sum P T ω n hm hj
  have hcast : ((∑ i ∈ Finset.range j,((countHeader (lvl (seededBuild P T ω) i).c).length+
      countPayloadBits σ P.length n i (lvl (seededBuild P T ω) i).c) : ℕ):ℝ) ≤
      (1364*(hashB σ P.length:ℝ)+14+2*(CounterProof.slotBits (kCnt σ P.length) n:ℝ))*(bigL σ P.length:ℝ) := by exact_mod_cast hs
  apply hcast.trans
  calc
    _ ≤ (((1366:ℝ)*C+D)*y)*(C*x) := mul_le_mul (by nlinarith) hL (by positivity) (by positivity)
    _ = _ := by change _ = (((1366*C+D)*C:ℕ):ℝ)*x*y; push_cast; ring

end ExactPatternStream.ImplementationProof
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

end ExactPatternStream.MachineProof
end

/- Stage.PackedAccess -/
section
namespace ExactPatternStream.PackedRAM
open DynBrooks MachineProof

theorem addr_spec {w : ℕ} (c : Config w) (width : (c.mem 2).toNat=w)
    (h : (c.mem 3).toNat + (c.mem 1).toNat / w < 2^w) :
    addr c = (c.mem 3).toNat + (c.mem 1).toNat / w := by
  simp [addr,BitVec.toNat_add,BitVec.toNat_udiv,width,Nat.mod_eq_of_lt h]

private theorem lemma92PackedAccess_address_nat {w : ℕ} (c : Config w) :
    ((c.mem 3).toNat+(c.mem 1).toNat/(c.mem 2).toNat)%2^w = addr c := by
  simp [addr,BitVec.toNat_udiv]

private theorem lemma92PackedAccess_frame (a : ℕ) (h : 10≤ a) :
    a≠5 ∧ a≠6 ∧ a≠7 ∧ a≠8 ∧ a≠9 := by omega

theorem get_result {w : ℕ} (ω : ℕ → BitVec w) (c : Config w) (pc : c.pc=0)
    (ha : 10 ≤ addr c) :
    (run getProgram ω c 7).mem 7 = ((c.mem (addr c)) >>> offset c) &&& 1 := by
  obtain ⟨h5,h6,h7,h8,h9⟩ := lemma92PackedAccess_frame _ ha
  simp [run,Function.iterate_succ_apply',step,Config.assign,getProgram,Function.update,pc,
    BitVec.udiv_eq,BitVec.umod_eq,lemma92PackedAccess_address_nat,BitVec.toNat_umod,offset,h5,h6]

theorem get_correct {w : ℕ} (hw : 0< w) (ω : ℕ → BitVec w) (c : Config w)
    (pc : c.pc=0) (width : (c.mem 2).toNat=w) (base : 10≤(c.mem 3).toNat)
    (cap : (c.mem 3).toNat + (c.mem 1).toNat / w < 2^w) :
    (run getProgram ω c 7).mem 7 =
      bitWord w (readBit c.mem (c.mem 3).toNat (c.mem 1).toNat) := by
  have ha := addr_spec c width cap
  rw [get_result ω c pc (ha.symm ▸ base.trans (Nat.le_add_right _ _)),ha]
  simpa [offset,width,readBit] using
    extract_word hw (c.mem ((c.mem 3).toNat+(c.mem 1).toNat/w)) ((c.mem 1).toNat%w)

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

/- Stage.PackedRecordArithmetic -/
section
namespace ExactPatternStream.PackedRAM

theorem binary_horner_cons (accum : Nat) (b : Bool) (bits : List Bool) :
    (2*accum+b.toNat)*2^bits.length+(BitVec.ofBoolListBE bits).toNat =
      accum*2^(b::bits).length+(BitVec.ofBoolListBE (b::bits)).toNat := by
  simp only [List.length_cons,BitVec.ofBoolListBE,BitVec.toNat_cons',Nat.shiftLeft_eq,
    Nat.pow_succ,Nat.add_mul]
  have cover : 2*accum*2^bits.length=accum*(2^bits.length*2) := by
    rw [Nat.mul_comm 2 accum,Nat.mul_assoc,Nat.mul_comm 2 (2^bits.length)]
  rw [cover,Nat.add_assoc]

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

/- Stage.PackedRecordNavigation -/
section
namespace ExactPatternStream.PackedRAM
open DynBrooks MachineProof ImplementationProof

private theorem lemma92PackedRecordNavigation_scanCount_readOnly : ∀ I∈scanCountCode,lemma92PackedRecordNavigation_ScanReadOnly scanCountCells I := by
  intro I h
  simp only [scanCountCode,getProgram,List.mem_append,List.mem_cons,List.not_mem_nil,or_false,or_assoc] at h
  rcases h with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;>
    simp [lemma92PackedRecordNavigation_ScanReadOnly,WritesWithin,scanCountCells]

private theorem lemma92PackedRecordNavigation_scanCount_frame {w : ℕ} (ω : ℕ→BitVec w) (c : Config w) (t : ℕ) :
    let d := run scanCountCode ω c t
    d.input=c.input ∧ d.output=c.output ∧ d.coinPos=c.coinPos ∧
      (∀ a∉scanCountCells,d.mem a=c.mem a) ∧ d.written⊆c.written∪scanCountCells := by
  have one (q : Config w) :
      let d := step scanCountCode ω q
      d.input=q.input ∧ d.output=q.output ∧ d.coinPos=q.coinPos ∧
        (∀ a∉scanCountCells,d.mem a=q.mem a) ∧ d.written⊆q.written∪scanCountCells := by
    cases e : scanCountCode[q.pc]? with
    | none => simp [step,e,Finset.subset_union_left]
    | some i =>
      have h := lemma92PackedRecordNavigation_scanCount_readOnly i (List.mem_of_getElem? e)
      have fixed (k : ℕ) (hk : k∈scanCountCells) (v : BitVec w) :
          (∀ a∉scanCountCells,(q.assign k v).mem a=q.mem a) ∧
            (q.assign k v).written ⊆ q.written∪scanCountCells := by
        refine ⟨fun a ha=> Function.update_of_ne (by intro he; subst a; exact ha hk) _ _,?_⟩
        exact Finset.insert_subset (Finset.mem_union_right _ hk) Finset.subset_union_left
      cases i <;> simp only [lemma92PackedRecordNavigation_ScanReadOnly,WritesWithin] at h <;>
        simp only [step,e,Config.assign,true_and] <;>
        try exact False.elim h
      all_goals first
        | exact fixed _ h _
        | exact ⟨fun _ _ => trivial, Finset.subset_union_left⟩
        | split <;> simp [Finset.subset_union_left]
  induction t with
  | zero => simp [Finset.subset_union_left]
  | succ t ih =>
    rw [run_succ]
    obtain ⟨h1,h2,h3,h4,h5⟩ := one (run scanCountCode ω c t)
    exact ⟨h1.trans ih.1,h2.trans ih.2.1,h3.trans ih.2.2.1,
      fun a ha=>(h4 a ha).trans (ih.2.2.2.1 a ha),
      h5.trans (Finset.union_subset (ih.2.2.2.2) Finset.subset_union_right)⟩

theorem scan_count_space {w : ℕ} (ω : ℕ→BitVec w) (c : Config w) (t : ℕ) :
    (run scanCountCode ω c t).written⊆c.written∪scanCountCells :=
  (lemma92PackedRecordNavigation_scanCount_frame ω c t).2.2.2.2

private theorem lemma92PackedRecordNavigation_readAt {w : ℕ} (ω : ℕ→BitVec w) (q : Config w)
    (pc : q.pc=2 ∨ q.pc=17) (hw : 0< w) (width : (q.mem 2).toNat=w)
    (hb : 13≤(q.mem 3).toNat) (cap : (q.mem 3).toNat+(q.mem 1).toNat/w<2^w) :
    let z := run scanCountCode ω q 7
    z.pc=q.pc+7 ∧
      z.mem 7=bitWord w (readBit q.mem (q.mem 3).toNat (q.mem 1).toNat) ∧ z.mem 8=1 ∧
      ∀ a, a≠5 → a≠6 → a≠7 → a≠8 → z.mem a=q.mem a := by
  let q₀ := {q with pc:=0}
  have lift : atBase q.pc q₀=q := by simp [q₀,atBase]
  have body : ∀ i< getProgram.length,scanCountCode[q.pc+i]?=getProgram[i]? := by
    intro i hi
    have h : i<7 := hi
    have index : i=0 ∨ i=1 ∨ i=2 ∨ i=3 ∨ i=4 ∨ i=5 ∨ i=6 := by omega
    rcases pc with pc|pc <;>
      rcases index with rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> simp [pc,scanCountCode,getProgram]
  have fall : ∀ I∈getProgram,FallThrough I := by
    intro I h
    simp only [getProgram,List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> trivial
  obtain ⟨eqn,t⟩ := inline_block ω body fall q₀ rfl 7 (by decide)
  rw [lift] at eqn
  have heap : 10≤(q₀.mem 3).toNat := (by decide : 10≤13).trans hb
  have yes := get_correct hw ω q₀ rfl width heap cap
  dsimp only
  rw [eqn]
  refine ⟨congrArg (q.pc+·) t,yes,?_,?_⟩
  · simp [atBase,run,Function.iterate_succ_apply',step,getProgram,q₀,Config.assign]
  · intro a h5 h6 h7 h8
    simp [atBase,run,Function.iterate_succ_apply',step,getProgram,q₀,Config.assign,
      Function.update_of_ne,h5,h6,h7,h8]

theorem header_image_of_append {w : ℕ} (q : Config w) (base start : ℕ)
    (pre post : List Bool) (count : ℕ)
    (image : HeaderImage q base start (pre++(countHeader count++post))) :
    HeaderImage q base (start+pre.length) (countHeader count) := by
  intro i hi
  have length : pre.length+i<(pre++(countHeader count++post)).length := by
    simp only [List.length_append]
    omega
  rw [Nat.add_assoc,image _ length,List.getElem?_append_right (Nat.le_add_right _ _),
    Nat.add_sub_cancel_left,List.getElem?_append_left hi]

private theorem lemma92PackedRecordNavigation_sameRead {w : ℕ} (ω : ℕ→BitVec w) (c : Config w) (t base i : ℕ)
    (hb : 13≤ base) :
    readBit (run scanCountCode ω c t).mem base i=readBit c.mem base i := by
  unfold readBit
  rw [(lemma92PackedRecordNavigation_scanCount_frame ω c t).2.2.2.1]
  have ha : 13≤ base+i/w := hb.trans (Nat.le_add_right _ _)
  simp [scanCountCells]
  omega

private theorem lemma92PackedRecordNavigation_bitNat {w : ℕ} (hw : 0< w) (b : Bool) :
    (bitWord w b).toNat=b.toNat := by cases b <;> simp [bitWord,BitVec.toNat_one hw]

private theorem lemma92PackedRecordNavigation_bitSign {w : ℕ} (big : 2<2^w) (b : Bool) :
    (bitWord w b-1).msb=(!b) := by
  have hw : 0< w := by cases w <;> simp_all
  have small : 2*(bitWord w b).toNat<2^w := by
    rw [lemma92PackedRecordNavigation_bitNat hw]
    cases b <;> simp_all <;> omega
  rw [header_zero_test hw (bitWord w b) small,lemma92PackedRecordNavigation_bitNat hw]
  cases b <;> rfl

private theorem lemma92PackedRecordNavigation_advanceNat {w p : ℕ} (x y : BitVec w) (hx : x.toNat=p) (hy : y=1)
    (lim : p+1<2^w) : (x+y).toNat=p+1 := by
  have hw : 0< w := by cases w <;> simp_all
  have one : y.toNat=1 := by rw [hy]; exact BitVec.toNat_one hw
  rw [BitVec.toNat_add,hx,one,Nat.mod_eq_of_lt lim]

private theorem lemma92PackedRecordNavigation_unaryBitRun {w : ℕ} (ω : ℕ→BitVec w) (r : Config w)
    (pc : r.pc=9) (separator : Bool) (sign : (r.mem 7-r.mem 8).msb=separator) :
    run scanCountCode ω r 3=lemma92PackedRecordNavigation_unaryBitState r separator := by
  let a := r.assign 1 (r.mem 1+r.mem 8)
  let b := a.assign 7 (r.mem 7-r.mem 8)
  have locA : a.pc=10 := by simp [a,Config.assign,pc]
  have locB : b.pc=11 := by simp [b,Config.assign,locA]
  have stepA : step scanCountCode ω r=a := by
    rw [step,pc] <;> rfl
  have stepB : step scanCountCode ω a=b := by
    rw [step,locA] <;> simp [scanCountCode,getProgram,b,a,Config.assign]
  have test : (b.mem 7).msb=separator := by simpa [b,Config.assign] using sign
  have stepC : step scanCountCode ω b=lemma92PackedRecordNavigation_unaryBitState r separator := by
    have instr : scanCountCode[11]?=some (.bltz 7 14) := rfl
    rw [step,locB,instr]
    change (if (b.mem 7).msb then {b with pc:=14} else {b with pc:=12})=_
    rw [test]
    cases separator <;> simp [lemma92PackedRecordNavigation_unaryBitState,b,a,Config.assign,pc]
  change run scanCountCode ω r (0+1+1+1)=_
  rw [run_succ,run_succ,run_succ,run_zero,stepA,stepB,stepC]

set_option maxHeartbeats 1000000 in
private theorem lemma92PackedRecordNavigation_unaryLoop {w : ℕ} (ω : ℕ→BitVec w) (q : Config w) (base start d : ℕ)
    (pc : q.pc=2) (ix : (q.mem 1).toNat=start) (width : (q.mem 2).toNat=w)
    (addr : (q.mem 3).toNat=base) (hb : 13≤ base) (init : q.mem 10=0) (zero : q.mem 12=0)
    (big : 2<2^w) (offsetFit : start+2*d+1<2^w) (heapFit : base+(start+2*d+1)/w<2^w)
    (bs : List Bool)
    (image : HeaderImage q base start (List.replicate d true ++ false::bs)) :
    let z := run scanCountCode ω q (12*d+11)
    z.pc=15 ∧ (z.mem 1).toNat=start+d+1 ∧ (z.mem 10).toNat=d ∧
      (z.mem 11).toNat=d ∧ z.mem 12=0 ∧ z.mem 8=1 := by
  have hw : 0< w := by cases w <;> simp_all
  have loop (j : ℕ) (hj : j≤ d) :
      let z := run scanCountCode ω q (12*j)
      z.pc=2 ∧ (z.mem 1).toNat=start+j ∧ (z.mem 10).toNat=j ∧ z.mem 12=0 := by
    induction j with
    | zero => simpa [init,zero] using And.intro pc ix
    | succ j ih =>
      let c := run scanCountCode ω q (12*j)
      obtain ⟨atLoop,idx,cnt,no⟩ := ih (by omega)
      change c.pc=2 at atLoop
      change (c.mem 1).toNat=start+j at idx
      change (c.mem 10).toNat=j at cnt
      change c.mem 12=0 at no
      have width' : (c.mem 2).toNat=w := by
        rw [(lemma92PackedRecordNavigation_scanCount_frame ω q (12*j)).2.2.2.1 2 (by decide),width]
      have addr' : (c.mem 3).toNat=base := by
        rw [(lemma92PackedRecordNavigation_scanCount_frame ω q (12*j)).2.2.2.1 3 (by decide),addr]
      have read := lemma92PackedRecordNavigation_readAt ω c (.inl atLoop) hw width' (by omega) (by
        rw [idx,addr']; apply lt_of_le_of_lt _ heapFit
        exact Nat.add_le_add_left (Nat.div_le_div_right (by omega)) _)
      let r := run scanCountCode ω c 7
      obtain ⟨atRead,value,unit,keep⟩ := read
      change r.pc=c.pc+7 at atRead
      have at9 : r.pc=9 := atRead.trans (by rw [atLoop])
      have bit : readBit c.mem base (start+j)=true := by
        rw [lemma92PackedRecordNavigation_sameRead ω q (12*j) base _ hb,image j (by simp; omega)]
        have lt : j< d := by omega
        rw [List.getElem?_append_left (by simpa)]
        simp [lt]
      have sign : (r.mem 7-r.mem 8).msb=false := by
        change r.mem 7=_ at value
        change r.mem 8=1 at unit
        rw [value,unit,idx,addr',bit]
        exact lemma92PackedRecordNavigation_bitSign big true
      have inc := lemma92PackedRecordNavigation_advanceNat (r.mem 1) (r.mem 8)
        (by rw [keep 1 (by decide) (by decide) (by decide) (by decide),idx]) unit
        (show start+j+1<2^w by omega)
      have more := lemma92PackedRecordNavigation_advanceNat (r.mem 10) (r.mem 8)
        (by rw [keep 10 (by decide) (by decide) (by decide) (by decide),cnt]) unit
        (show j+1<2^w by omega)
      have acc : r.mem 12=0 :=
        (keep 12 (by decide) (by decide) (by decide) (by decide)).trans no
      rw [show 12*(j+1)=12*j+(7+(3+2)) by omega,run_add,run_add,run_add]
      change (run scanCountCode ω (run scanCountCode ω r 3) 2).pc=2 ∧ _
      rw [lemma92PackedRecordNavigation_unaryBitRun ω r at9 false sign]
      simp [run,Function.iterate_succ_apply',step,scanCountCode,getProgram,Config.assign,
        lemma92PackedRecordNavigation_unaryBitState,inc,more,Nat.add_assoc,acc,-BitVec.toNat_add]
  let c := run scanCountCode ω q (12*d)
  obtain ⟨atLoop,idx,cnt,no⟩ := loop d le_rfl
  change c.pc=2 at atLoop
  change (c.mem 1).toNat=start+d at idx
  change (c.mem 10).toNat=d at cnt
  change c.mem 12=0 at no
  have width' : (c.mem 2).toNat=w := by
    rw [(lemma92PackedRecordNavigation_scanCount_frame ω q (12*d)).2.2.2.1 2 (by decide),width]
  have addr' : (c.mem 3).toNat=base := by
    rw [(lemma92PackedRecordNavigation_scanCount_frame ω q (12*d)).2.2.2.1 3 (by decide),addr]
  have read := lemma92PackedRecordNavigation_readAt ω c (.inl atLoop) hw width' (by omega) (by
    rw [idx,addr']; apply lt_of_le_of_lt _ heapFit
    exact Nat.add_le_add_left (Nat.div_le_div_right (by omega)) _)
  let r := run scanCountCode ω c 7
  obtain ⟨atRead,value,unit,keep⟩ := read
  change r.pc=c.pc+7 at atRead
  have at9 : r.pc=9 := atRead.trans (by rw [atLoop])
  have bit : readBit c.mem base (start+d)=false := by
    rw [lemma92PackedRecordNavigation_sameRead ω q (12*d) base _ hb,image d (by simp)]
    rw [List.getElem?_append_right (by simp)]
    simp
  have sign : (r.mem 7-r.mem 8).msb=true := by
    change r.mem 7=_ at value
    change r.mem 8=1 at unit
    rw [value,unit,idx,addr',bit]
    exact lemma92PackedRecordNavigation_bitSign big false
  have inc := lemma92PackedRecordNavigation_advanceNat (r.mem 1) (r.mem 8)
    (by rw [keep 1 (by decide) (by decide) (by decide) (by decide),idx]) unit
    (show start+d+1<2^w by omega)
  have acc : r.mem 12=0 := (keep 12 (by decide) (by decide) (by decide) (by decide)).trans no
  have widthValue : (r.mem 10).toNat=d :=
    (congrArg BitVec.toNat (keep 10 (by decide) (by decide) (by decide) (by decide))).trans cnt
  dsimp only
  rw [show 12*d+11=12*d+(7+(3+1)) by omega,run_add,run_add,run_add]
  change (run scanCountCode ω (run scanCountCode ω r 3) 1).pc=15 ∧ _
  rw [lemma92PackedRecordNavigation_unaryBitRun ω r at9 true sign]
  simp [run,Function.iterate_succ_apply',step,scanCountCode,getProgram,Config.assign,
    lemma92PackedRecordNavigation_unaryBitState,inc,widthValue,acc,-BitVec.toNat_add] <;> exact unit

private theorem lemma92PackedRecordNavigation_bitWord_ofNat {w : ℕ} (bit : Bool) : bitWord w bit=BitVec.ofNat w bit.toNat := by
  cases bit <;> rfl

private theorem lemma92PackedRecordNavigation_binaryGateRun {w : ℕ} (ω : ℕ→BitVec w) (q : Config w)
    (pc : q.pc=15) (empty : Bool) (sign : (q.mem 11-q.mem 8).msb=empty) :
    run scanCountCode ω q 2=lemma92PackedRecordNavigation_binaryGateState q empty := by
  let a := q.assign 7 (q.mem 11-q.mem 8)
  have loc : a.pc=16 := by simp [a,Config.assign,pc]
  have first : step scanCountCode ω q=a := by
    rw [step,pc] <;> rfl
  have test : (a.mem 7).msb=empty := by simpa [a,Config.assign] using sign
  have tail : step scanCountCode ω a=lemma92PackedRecordNavigation_binaryGateState q empty := by
    have instr : scanCountCode[16]?=some (.bltz 7 29) := rfl
    rw [step,loc,instr]
    change (if (a.mem 7).msb then {a with pc:=29} else {a with pc:=17})=_
    rw [test]
    cases empty <;> simp [lemma92PackedRecordNavigation_binaryGateState,a,Config.assign,pc]
  change run scanCountCode ω q (0+1+1)=_
  rw [run_succ,run_succ,run_zero,first,tail]

set_option maxHeartbeats 1000000 in
private theorem lemma92PackedRecordNavigation_binaryLoop {w : ℕ} (ω : ℕ→BitVec w) (q : Config w) (base start accum : ℕ)
    (bits : List Bool) (pc : q.pc=15) (ix : (q.mem 1).toNat=start) (width : (q.mem 2).toNat=w)
    (addr : (q.mem 3).toNat=base) (hb : 13≤ base) (unit : q.mem 8=1)
    (rem : (q.mem 11).toNat=bits.length) (value : q.mem 12=BitVec.ofNat w accum)
    (big : 2<2^w) (lenFit : 2*bits.length<2^w) (offsetFit : start+bits.length<2^w)
    (heapFit : base+(start+bits.length)/w<2^w) (image : HeaderImage q base start bits) :
    let z := run scanCountCode ω q (14*bits.length+2)
    z.pc=29 ∧ (z.mem 1).toNat=start+bits.length ∧ z.mem 10=q.mem 10 ∧
      z.mem 12=BitVec.ofNat w (accum*2^bits.length+(BitVec.ofBoolListBE bits).toNat) ∧ z.mem 8=1 := by
  have hw : 0< w := by cases w <;> simp_all
  have compare (c : Config w) (length : ℕ) (rem : (c.mem 11).toNat=length)
      (unit : c.mem 8=1) (lim : 2*length<2^w) :
      (c.mem 11-c.mem 8).msb=decide (length=0) := by
    rw [unit,header_zero_test hw (c.mem 11) (by omega),rem]
  induction bits generalizing q start accum with
  | nil =>
    have cmp' : (q.mem 11-q.mem 8).msb=true := by simpa using compare q _ rem unit lenFit
    simp only [List.length_nil,Nat.mul_zero,Nat.zero_add,Nat.add_zero,
      Nat.pow_zero,Nat.mul_one,BitVec.ofBoolListBE,BitVec.toNat_zero]
    rw [lemma92PackedRecordNavigation_binaryGateRun ω q pc true cmp']
    simp [lemma92PackedRecordNavigation_binaryGateState,Config.assign,ix,value,unit,BitVec.ofBoolListBE]
  | cons b bs ih =>
    have cmp' : (q.mem 11-q.mem 8).msb=false := by simpa using compare q _ rem unit lenFit
    let g:=run scanCountCode ω q 2
    have gate : g=lemma92PackedRecordNavigation_binaryGateState q false := lemma92PackedRecordNavigation_binaryGateRun ω q pc false cmp'
    have atGate : g.pc=17 := by rw [gate] <;> rfl
    have saved (a : ℕ) (ha : a≠7) : g.mem a=q.mem a := by
      simp [gate,lemma92PackedRecordNavigation_binaryGateState,Config.assign,Function.update_of_ne,ha]
    have sub : ∀ i, i≤ bs.length+1 → base+(start+i)/w<2^w := by
      intro i hi
      refine lt_of_le_of_lt (Nat.add_le_add_left (Nat.div_le_div_right ?_) _) heapFit
      simpa only [List.length_cons] using Nat.add_le_add_left hi start
    have read := lemma92PackedRecordNavigation_readAt ω g (.inr atGate) hw
      (by rw [saved 2 (by decide),width])
      (by rw [saved 3 (by decide),addr]; exact hb) (by
        rw [saved 3 (by decide),saved 1 (by decide),addr,ix]
        simpa using sub 0 (by omega))
    let r := run scanCountCode ω g 7
    obtain ⟨atRead,bit,one,keep⟩ := read
    change r.pc=g.pc+7 at atRead
    have at24 : r.pc=24 := atRead.trans (by rw [atGate])
    have idxG : (g.mem 1).toNat=start := (congrArg BitVec.toNat (saved 1 (by decide))).trans ix
    have baseG : (g.mem 3).toNat=base := (congrArg BitVec.toNat (saved 3 (by decide))).trans addr
    have bitAt : readBit q.mem base start=b := by
      simpa using image 0 (by simp)
    have hbit : r.mem 7=bitWord w b := by
      calc
        r.mem 7 = bitWord w (readBit g.mem (g.mem 3).toNat (g.mem 1).toNat) := bit
        _ = bitWord w (readBit g.mem base start) := by rw [baseG,idxG]
        _ = bitWord w b :=
          congrArg (bitWord w) ((lemma92PackedRecordNavigation_sameRead ω q 2 base start hb).trans bitAt)
    have track (a : ℕ) (h5 : a≠5) (h6 : a≠6) (h7 : a≠7) (h8 : a≠8) :
        r.mem a=q.mem a := (keep a h5 h6 h7 h8).trans (saved a h7)
    have stepIdx := lemma92PackedRecordNavigation_advanceNat (r.mem 1) (r.mem 8)
      (by rw [track 1 (by decide) (by decide) (by decide) (by decide),ix]) one
      (show start+1<2^w by simp at offsetFit; omega)
    have remNat : (r.mem 11).toNat=bs.length+1 := by
      rw [track 11 (by decide) (by decide) (by decide) (by decide),rem] <;> rfl
    have oneNat : (r.mem 8).toNat=1 := by rw [one]; exact BitVec.toNat_one hw
    have noWrap : ¬BitVec.usubOverflow (r.mem 11) (r.mem 8) := by
      simp [BitVec.usubOverflow,remNat,oneNat]
    have subRem : (r.mem 11-r.mem 8).toNat=bs.length := by
      rw [BitVec.toNat_sub_of_not_usubOverflow noWrap,remNat,oneNat] <;> omega
    have addValue : r.mem 12+r.mem 12+r.mem 7=BitVec.ofNat w (2*accum+b.toNat) := by
      rw [track 12 (by decide) (by decide) (by decide) (by decide),value,hbit,lemma92PackedRecordNavigation_bitWord_ofNat,
        ←BitVec.ofNat_add,←BitVec.ofNat_add,Nat.two_mul]
    let p := run scanCountCode ω r 5
    have atNext : p.pc=15 ∧ (p.mem 1).toNat=start+1 ∧ (p.mem 11).toNat=bs.length ∧
        p.mem 12=BitVec.ofNat w (2*accum+b.toNat) ∧ p.mem 8=1 ∧
        p.mem 10=q.mem 10 ∧ p.mem 2=q.mem 2 ∧ p.mem 3=q.mem 3 := by
      simp [p,run,Function.iterate_succ_apply',step,scanCountCode,getProgram,Config.assign,at24,
        stepIdx,subRem,addValue,track 10 (by decide) (by decide) (by decide) (by decide),
        track 2 (by decide) (by decide) (by decide) (by decide),
        track 3 (by decide) (by decide) (by decide) (by decide),-BitVec.toNat_add,-BitVec.toNat_sub] <;> exact one
    obtain ⟨hp,ip,rp,vp,up,kp,wp,bp⟩ := atNext
    have baseStep (i : ℕ) : readBit p.mem base i=readBit q.mem base i := by
      exact (lemma92PackedRecordNavigation_sameRead ω r 5 base i hb).trans
        ((lemma92PackedRecordNavigation_sameRead ω g 7 base i hb).trans (lemma92PackedRecordNavigation_sameRead ω q 2 base i hb))
    have nextImage : HeaderImage p base (start+1) bs := by
      intro i hi
      rw [baseStep,show start+1+i=start+(i+1) by omega,image (i+1) (by simpa using hi)] <;> rfl
    have fit : start+1+bs.length=start+(b::bs).length := by simp; omega
    obtain ⟨done,pos,keep,aVal,one'⟩ := ih p (start+1) (2*accum+b.toNat) hp ip
      (by rw [wp,width]) (by rw [bp,addr]) up rp vp (by simp at lenFit; omega)
      (by rwa [fit]) (by rwa [fit]) nextImage
    dsimp only
    rw [show 14*(b::bs).length+2=2+(7+(5+(14*bs.length+2))) by simp; omega,run_add,run_add,run_add]
    change (run scanCountCode ω p (14*bs.length+2)).pc=29 ∧ _
    exact ⟨done,pos.trans fit,keep.trans kp,
      aVal.trans (congrArg (BitVec.ofNat w) (binary_horner_cons accum b bs)),one'⟩

theorem scan_count_header {w : ℕ} (ω : ℕ→BitVec w) (c : Config w) (base start count : ℕ)
    (pc : c.pc=0) (ix : (c.mem 1).toNat=start) (width : (c.mem 2).toNat=w)
    (address : (c.mem 3).toNat=base) (hb : 13≤ base) (big : 2<2^w)
    (countFits : count<2^w)
    (offsetFit : start+(countHeader count).length<2^w)
    (heapFit : base+(start+(countHeader count).length)/w<2^w)
    (image : HeaderImage c base start (countHeader count)) :
    let d := Nat.clog 2 (count+2)
    let z := run scanCountCode ω c (15+26*d)
    z.pc=29 ∧ (z.mem 1).toNat=start+(countHeader count).length ∧
      (z.mem 10).toNat=d ∧ (z.mem 12).toNat=count ∧ z.mem 8=1 := by
  let d := Nat.clog 2 (count+2)
  let bits := natBits d count
  have len : bits.length=d := by simp [bits,natBits]
  have hlen : (countHeader count).length=2*d+1 := countHeader_len count
  rw [hlen] at offsetFit heapFit
  have off : start+2*d+1<2^w := by omega
  have heap : base+(start+2*d+1)/w<2^w := by rwa [Nat.add_assoc]
  let q := run scanCountCode ω c 2
  have init : q.pc=2 ∧ q.mem 1=c.mem 1 ∧ q.mem 2=c.mem 2 ∧ q.mem 3=c.mem 3 ∧
      q.mem 10=0 ∧ q.mem 12=0 := by
    simp [q,run,Function.iterate_succ_apply',step,scanCountCode,Config.assign,pc]
  obtain ⟨hq,iq,wq,bq,kq,zq⟩ := init
  have headerEq : countHeader count=List.replicate d true ++ false::bits := by
    simp [countHeader,d,bits,List.append_assoc]
  have image' : HeaderImage q base start (List.replicate d true ++ false::bits) := by
    rw [←headerEq]
    intro i hi
    exact (lemma92PackedRecordNavigation_sameRead ω c 2 base _ hb).trans (image i hi)
  let r := run scanCountCode ω q (12*d+11)
  obtain ⟨loc,pos,k,remaining,z,one⟩ := lemma92PackedRecordNavigation_unaryLoop ω q base start d hq
    (by rw [iq,ix]) (by rw [wq,width]) (by rw [bq,address]) hb kq zq big off heap bits image'
  have remaining' : (r.mem 11).toNat=bits.length := remaining.trans len.symm
  have binaryStart : HeaderImage r base (start+d+1) bits := by
    intro i hi
    have within : d+(1+i)<(List.replicate d true ++ false::bits).length := by simp; omega
    rw [lemma92PackedRecordNavigation_sameRead ω q (12*d+11) base _ hb,show start+d+1+i=start+(d+(1+i)) by omega,
      image' _ within,List.getElem?_append_right (by simp)]
    simp [Nat.add_comm 1 i]
  have endOffset : start+d+1+bits.length=start+(countHeader count).length := by rw [len,hlen]; omega
  have wR : (r.mem 2).toNat=w := by
    rw [(lemma92PackedRecordNavigation_scanCount_frame ω q (12*d+11)).2.2.2.1 2 (by decide),wq,width]
  have bR : (r.mem 3).toNat=base := by
    rw [(lemma92PackedRecordNavigation_scanCount_frame ω q (12*d+11)).2.2.2.1 3 (by decide),bq,address]
  have capBits : count<2^d :=
    (show count< count+2 by omega).trans_le (Nat.le_pow_clog (by decide) _)
  obtain ⟨endPc,endIx,stable,decoded,unit⟩ := lemma92PackedRecordNavigation_binaryLoop ω r base (start+d+1) 0 bits loc pos wR bR hb one
    remaining' z big (by rw [len]; omega) (by rw [len]; omega)
    (by rw [len,show start+d+1+d=start+2*d+1 by omega]; exact heap) binaryStart
  dsimp only
  rw [show 15+26*d=2+((12*d+11)+(14*bits.length+2)) by rw [len]; omega,run_add,run_add]
  refine ⟨endPc,endIx.trans endOffset,(congrArg BitVec.toNat stable).trans k,?_,unit⟩
  rw [decoded]
  have value : (BitVec.ofBoolListBE (natBits d count)).toNat=count :=
    decode_reversed_test_bits capBits
  simp [bits,value,BitVec.toNat_ofNat,Nat.mod_eq_of_lt countFits]

theorem inline_scan_count_header {w entry : ℕ} {Q : Program}
    (code : AtBoundary Q scanCountCode entry 29) (ω : ℕ→BitVec w) (c : Config w)
    (base start count : ℕ) (pc : c.pc=entry) (ix : (c.mem 1).toNat=start)
    (width : (c.mem 2).toNat=w) (address : (c.mem 3).toNat=base) (hb : 13≤ base) (big : 2<2^w)
    (countFits : count<2^w) (offsetFit : start+(countHeader count).length<2^w)
    (heapFit : base+(start+(countHeader count).length)/w<2^w)
    (image : HeaderImage c base start (countHeader count)) :
    ∃ t≤15+26*Nat.clog 2 (count+2),
      let z := run Q ω c t
      z.pc=entry+29 ∧ (z.mem 1).toNat=start+(countHeader count).length ∧
      (z.mem 10).toNat=Nat.clog 2 (count+2) ∧ (z.mem 12).toNat=count ∧ z.mem 8=1 ∧
      z.input=c.input ∧ z.output=c.output ∧ z.coinPos=c.coinPos ∧
      (∀ a∉scanCountCells,z.mem a=c.mem a) ∧
      ∀ j≤ t,(run Q ω c j).written⊆c.written∪scanCountCells := by
  let localInitial := {c with pc:=0}
  have lift : atBase entry localInitial=c := by simp [atBase,localInitial,←pc]
  let steps := 15+26*Nat.clog 2 (count+2)
  let result := run scanCountCode ω localInitial steps
  obtain ⟨halt,position,size,value,unit⟩ := scan_count_header ω localInitial base start count rfl
    ix width address hb big countFits offsetFit heapFit image
  have code' : AtBoundary Q scanCountCode entry scanCountCode.length := code
  have endPc : result.pc=scanCountCode.length := halt
  obtain ⟨t,bound,resultAt,trace⟩ := inline_to_end code' ω localInitial result steps rfl endPc
  rw [lift] at resultAt trace
  obtain ⟨input,output,coins,fixed,_⟩ := lemma92PackedRecordNavigation_scanCount_frame ω localInitial steps
  refine ⟨t,bound,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩
  · rw [resultAt]; exact congrArg (entry+·) halt
  · rw [resultAt]; exact position
  · rw [resultAt]; exact size
  · rw [resultAt]; exact value
  · rw [resultAt]; exact unit
  · rw [resultAt]; exact input
  · rw [resultAt]; exact output
  · rw [resultAt]; exact coins
  · rw [resultAt]; exact fixed
  · intro j hj; rw [trace j hj]; exact scan_count_space ω localInitial j

end ExactPatternStream.PackedRAM
end

/- Stage.PackedRecordScan -/
section
namespace ExactPatternStream.ImplementationProof

theorem record_heap_length (records : List (ℕ × List Bool)) :
    (recordHeap records).length=(records.map (fun r => (countHeader r.1).length+r.2.length)).sum := by
  induction records with
  | nil => rfl
  | cons hd records ih =>
    rcases hd with ⟨c,xs⟩
    simp [recordHeap,ih,Nat.add_assoc]

end ExactPatternStream.ImplementationProof
end

/- Stage.CounterRecordSlotFields -/
section
namespace ExactPatternStream.CounterProof
open DynBrooks PackedRAM ImplementationProof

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

end ExactPatternStream.CounterProof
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

/- Stage.CountPayloadRAM -/
section
namespace ExactPatternStream.ImplementationProof
open DynBrooks MachineProof

theorem packed_rate_word_fit (n bits E : ℕ) (hn : 3 ≤ n)
    (rate : (bits:ℝ) ≤ E*Real.logb 2 n*Real.logb 2 (Real.logb 2 n)) :
    bits < 2^((ell E+2)*ell n) := by
  let L := ell n
  let x := Real.logb 2 n
  let y := Real.logb 2 x
  have two : (1:ℝ) < 2 := by norm_num
  have large : (1:ℝ) < n := by exact_mod_cast (by omega : 1 < n)
  have nx : 0 < x := Real.logb_pos two large
  have powLog : Real.logb 2 ((2:ℝ)^L) = (L:ℝ) := by
    rw [Real.logb_pow,Real.logb_self_eq_one two,mul_one]
  have nPow : (n:ℝ) ≤ (2:ℝ)^L := by exact_mod_cast (MainProof.lt_pow_ell n).le
  have lPow : (L:ℝ) ≤ (2:ℝ)^L := by exact_mod_cast (Nat.lt_two_pow_self (n:=L)).le
  have hx : x ≤ (L:ℝ) :=
    (Real.logb_le_logb_of_le two (lt_trans (by norm_num) large) nPow).trans_eq powLog
  have hy : y ≤ (L:ℝ) :=
    (Real.logb_le_logb_of_le two nx (hx.trans lPow)).trans_eq powLog
  have size : bits ≤ E*(L*L) := by
    have hp : x*y ≤ (L:ℝ)*L := (mul_le_mul_of_nonneg_left hy nx.le).trans
      (mul_le_mul_of_nonneg_right hx (by positivity))
    have bound : (bits:ℝ) ≤ (E:ℝ)*((L:ℝ)*L) :=
      rate.trans ((mul_assoc (E:ℝ) x y).le.trans (mul_le_mul_of_nonneg_left hp (by positivity)))
    exact_mod_cast bound
  have exp : ell E+L+L ≤ (ell E+2)*L := by
    have h := Nat.mul_le_mul_left (ell E) (MainProof.ell_pos n)
    change ell E*1 ≤ ell E*L at h
    rw [mul_one] at h
    rw [Nat.add_mul,two_mul]
    omega
  calc
    bits ≤ E*(L*L) := size
    _ ≤ E*(2^L*2^L) := Nat.mul_le_mul_left _ (Nat.mul_le_mul Nat.lt_two_pow_self.le Nat.lt_two_pow_self.le)
    _ < 2^(ell E)*(2^L*2^L) := Nat.mul_lt_mul_of_pos_right (MainProof.lt_pow_ell E) (by positivity)
    _ = 2^(ell E+L+L) := by rw [pow_add,pow_add,mul_assoc]
    _ ≤ 2^((ell E+2)*L) := Nat.pow_le_pow_right (by decide) exp

theorem count_records_offsets_fit (k : ℕ) :
    ∃ cw : ℕ, ∀ {σ n : ℕ} (P T : List (Fin σ)) (ω : Seeds σ P.length),
      3 ≤ n → 1 ≤ P.length → P.length ≤ n → σ ≤ n^k →
      ∀ j ≤ topIndex (seededBuild P T ω),
        (∑ i ∈ Finset.range j,
          ((countHeader (lvl (seededBuild P T ω) i).c).length+
            countPayloadBits σ P.length n i (lvl (seededBuild P T ω) i).c)) <
          2^(cw*ell n) := by
  obtain ⟨E,rate⟩ := count_records_rate k
  refine ⟨ell E+2,?_⟩
  intro σ n P T ω hn hm hmn alphabet j hj
  exact packed_rate_word_fit n _ E hn (rate P T ω hn hm hmn alphabet j hj)

end ExactPatternStream.ImplementationProof
end

/- Stage.PackedLayout -/
section
namespace ExactPatternStream.PackedRAM
open DynBrooks MachineProof

theorem startBit_succ (width : ℕ → ℕ) (i : ℕ) :
    startBit width (i+1)=startBit width i+width i := Finset.sum_range_succ ..

theorem startBit_mono (width : ℕ → ℕ) : Monotone (startBit width) := by
  apply monotone_nat_of_le_succ
  intro i
  rw [startBit_succ]; omega

end ExactPatternStream.PackedRAM
end

/- Stage.PackedRecordHeapSeek -/
section
namespace ExactPatternStream.PackedRAM
open DynBrooks ImplementationProof

theorem record_heap_append (xs ys : List (ℕ×List Bool)) :
    recordHeap (xs++ys)=recordHeap xs++recordHeap ys := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    obtain ⟨c,bits⟩ := x
    simp only [List.cons_append,recordHeap,ih,List.append_assoc]

private theorem lemma92PackedRecordHeapSeek_range_sum (f : ℕ→ℕ) (i : ℕ) :
    ((List.range i).map f).sum=startBit f i := by
  induction i with
  | zero => simp [startBit]
  | succ i ih =>
    rw [List.range_succ,List.map_append,List.sum_append,ih,startBit_succ]
    simp

theorem count_record_heap_length (σ m n height : ℕ)
    (counts : ℕ→ℕ) (payload : ℕ→List Bool)
    (sizes : ∀ i< height,(payload i).length=countPayloadBits σ m n i (counts i)) :
    (countRecordHeap height counts payload).length=startBit (countRecordBits σ m n counts) height := by
  unfold countRecordHeap
  rw [record_heap_length,List.map_map]
  have widths : (List.range height).map
      ((fun row : ℕ×List Bool=>(countHeader row.1).length+row.2.length)
        ∘ (fun i=>(counts i,payload i))) =
      (List.range height).map (countRecordBits σ m n counts) := by
    apply List.map_congr_left
    intro i hi
    exact congrArg ((countHeader (counts i)).length+·) (sizes i (List.mem_range.mp hi))
  rw [widths,lemma92PackedRecordHeapSeek_range_sum]

theorem count_record_heap_decompose (σ m n height : ℕ)
    (counts : ℕ→ℕ) (payload : ℕ→List Bool)
    (sizes : ∀ j< height,(payload j).length=countPayloadBits σ m n j (counts j))
    (target : ℕ) (valid : target< height) :
    let rows := (List.range height).map (fun i => (counts i,payload i))
    let pre := recordHeap (rows.take target)
    let post := recordHeap (rows.drop (target+1))
    pre.length=startBit (countRecordBits σ m n counts) target ∧
      countRecordHeap height counts payload=pre++(countHeader (counts target)++(payload target++post)) := by
  let frame := fun i => (counts i,payload i)
  let rows := (List.range height).map frame
  have inside : target< rows.length := by simpa [rows] using valid
  let pre := recordHeap (rows.take target)
  let post := recordHeap (rows.drop (target+1))
  have atIdx : rows[target]=frame target := by simp [rows]
  have prefixRows : rows.take target=(List.range target).map frame := by
    simp [rows,← List.map_take,Nat.min_eq_left valid.le]
  refine ⟨?_,?_⟩
  · change (recordHeap (rows.take target)).length=_
    rw [prefixRows]
    exact count_record_heap_length σ m n target counts payload
      (fun i hi=> sizes i (hi.trans valid))
  · change countRecordHeap height counts payload=pre++(countHeader (counts target)++(payload target++post))
    calc
      countRecordHeap height counts payload=recordHeap (rows.take target++rows.drop target) :=
        congrArg recordHeap (List.take_append_drop target rows).symm
      _=_ := by
        rw [record_heap_append,List.drop_eq_getElem_cons inside,atIdx]
        rfl

theorem count_record_heap_slices {w : ℕ} (c : Config w) (base σ m n height : ℕ)
    (counts : ℕ→ℕ) (payload : ℕ→List Bool)
    (sizes : ∀ j< height,(payload j).length=countPayloadBits σ m n j (counts j))
    (image : HeaderImage c base 0 (countRecordHeap height counts payload)) :
    ∀ j< height,
      HeaderImage c base (startBit (countRecordBits σ m n counts) j) (countHeader (counts j)) ∧
      HeaderImage c base (startBit (countRecordBits σ m n counts) j+(countHeader (counts j)).length)
        (payload j) := by
  intro j hj
  let rows := (List.range height).map (fun i => (counts i,payload i))
  let pre := recordHeap (rows.take j)
  let post := payload j ++ recordHeap (rows.drop (j+1))
  obtain ⟨length,split⟩ := count_record_heap_decompose σ m n height counts payload sizes j hj
  change pre.length=startBit (countRecordBits σ m n counts) j at length
  change countRecordHeap height counts payload=pre++(countHeader (counts j)++post) at split
  have packed := split ▸ image
  have decoded := header_image_of_append c base 0 pre post (counts j) packed
  refine ⟨by simpa only [length,Nat.zero_add] using decoded,?_⟩
  intro i hi
  have shift : pre.length+((countHeader (counts j)).length+i) <
      (pre++(countHeader (counts j)++post)).length := by
    simp only [List.length_append,post]
    omega
  have first : pre.length≤ pre.length+((countHeader (counts j)).length+i) :=
    Nat.le_add_right _ _
  have second : (countHeader (counts j)).length≤(countHeader (counts j)).length+i :=
    Nat.le_add_right _ _
  rw [←length,Nat.add_assoc,show pre.length+((countHeader (counts j)).length+i)=
    0+(pre.length+((countHeader (counts j)).length+i)) by rw [Nat.zero_add],
    packed _ shift,List.getElem?_append_right first,Nat.add_sub_cancel_left,
    List.getElem?_append_right second,Nat.add_sub_cancel_left,List.getElem?_append_left hi]

end ExactPatternStream.PackedRAM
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

theorem packed_raw_label (w σ m a : ℕ) (ha : a < σ) :
    packedLabelWord w σ m 0 (.raw a) = BitVec.ofNat w a := by
  have fit : a < 2^levelBits σ m 0 :=
    ha.trans_le ((Nat.le_add_right σ 2).trans (Nat.le_pow_clog (by decide) (σ+2)))
  apply BitVec.eq_of_toNat_eq
  rw [packedLabelWord,BitVec.toNat_setWidth,BitVec.toNat_ofNat]
  change (BitVec.ofBoolListBE ((List.range (levelBits σ m 0)).reverse.map fun j => a.testBit j)).toNat % 2^w = a % 2^w
  rw [PackedRAM.decode_reversed_test_bits fit]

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

/- Stage.PackedRecordMutation -/
section
namespace ExactPatternStream.PackedRAM
open DynBrooks ImplementationProof

theorem count_record_heap_snoc (height : ℕ) (counts : ℕ→ℕ) (payload : ℕ→List Bool) :
    countRecordHeap (height+1) counts payload =
      countRecordHeap height counts payload++(countHeader (counts height)++payload height) := by
  unfold countRecordHeap
  rw [List.range_succ,List.map_append,record_heap_append]
  simp [recordHeap]

end ExactPatternStream.PackedRAM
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

end ExactPatternStream.CompletenessProof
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

/- Stage.ClogRAM -/
section
namespace ExactPatternStream.MachineProof
open DynBrooks

theorem signed_compare {w : ℕ} (x y : BitVec w)
    (hx : 2*x.toNat<2^w) (hy : 2*y.toNat<2^w) :
    (x-y).msb=decide (x.toNat< y.toNat) := by
  by_cases lt : x.toNat< y.toNat
  · rw [decide_eq_true lt,BitVec.msb_eq_true_iff_two_mul_ge,BitVec.toNat_sub,
      Nat.mod_eq_of_lt (by omega)]
    omega
  · rw [decide_eq_false lt,BitVec.msb_eq_false_iff_two_mul_lt,
      BitVec.toNat_sub_of_not_usubOverflow (by simpa [BitVec.usubOverflow] using lt)]
    omega

end ExactPatternStream.MachineProof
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

/- Stage.SeedFirstAddressBounds -/
section
namespace ExactPatternStream.ImplementationProof.SeedRow

theorem first_record_address_bounds {k n m σ j w : ℕ} (hm : 1≤ m) (mn : m≤ n) (npos : 3≤ n)
    (alph : 1≤ σ) (alphabet : σ≤ n^k) (trigger : j≤ m)
    (word : (2048*(k+1))*ell n≤ w) :
    0< w ∧ 544<2^w ∧ 2≤ m+σ ∧ 4*(m+σ)<2^w ∧ 4*(j+2)<2^w ∧
    512+68*(8*Nat.clog 2 (m+σ))+1<2^w ∧ 2*Nat.clog 2 (j+2)+1<2^w := by
  let e:=ell n
  let a:=(k+1)*e
  have ep : 1≤ e := le_max_left _ _
  have ea : e≤ a := Nat.le_mul_of_pos_left _ (by omega)
  have spacious : 2048*a≤ w := by simpa only [a,e,Nat.mul_assoc] using word
  have nBound : n+1≤2^e :=
    (Nat.le_pow_clog (by decide : 1<2) _).trans (Nat.pow_le_pow_right (by decide) (le_max_right _ _))
  have mBound : m≤2^a := (mn.trans (by omega : n≤2^e)).trans (Nat.pow_le_pow_right (by decide) ea)
  have σBound : σ≤2^a := calc
    σ ≤ (2^e)^k := alphabet.trans (Nat.pow_le_pow_left (by omega : n≤2^e) _)
    _ = 2^(e*k) := by rw [pow_mul]
    _ ≤ 2^a := Nat.pow_le_pow_right (by decide) (by dsimp [a];rw [Nat.mul_comm e k,Nat.succ_mul];omega)
  have b4 : 16*(2^a)≤2^w := calc
    _ = 2^(a+4) := by rw [pow_add];omega
    _ ≤ _ := Nat.pow_le_pow_right (by decide) (by omega)
  have powPos : 0<2^a := Nat.two_pow_pos _
  have mlog : Nat.clog 2 (m+σ)≤ a+1 := Nat.clog_le_of_le_pow (by rw [pow_succ];omega)
  have jlog : Nat.clog 2 (j+2)≤ a+2 := Nat.clog_le_of_le_pow (by rw [pow_add];omega)
  have wlt : w<2^w := Nat.lt_two_pow_self
  exact ⟨by omega,by omega,by omega,by omega,by omega,by omega,by omega⟩

end ExactPatternStream.ImplementationProof.SeedRow
end

/- Stage.CallerRegisterBank -/
section
namespace ExactPatternStream.MachineProof
open DynBrooks

theorem copyBank_cells (src dst n a : ℕ) :
    a ∈ regCells (copyBank src dst n) ↔ dst ≤ a ∧ a < dst+n := by
  induction n with
  | zero => simp [regCells,copyBank]
  | succ n ih =>
    have step : regCells (copyBank src dst (n+1))=insert (dst+n) (regCells (copyBank src dst n)) := by
      ext j
      simp [regCells,copyBank,or_comm]
    rw [step,Finset.mem_insert,ih]
    omega

theorem copyBank_image {w src dst n : ℕ} (mem : ℕ → BitVec w)
    (apart : src+n ≤ dst ∨ dst+n ≤ src) :
    (∀ i < n, regEval (copyBank src dst n) mem (dst+i)=mem (src+i)) ∧
    ∀ a, a < dst ∨ dst+n ≤ a → regEval (copyBank src dst n) mem a=mem a := by
  induction n with
  | zero => simp [copyBank,regEval]
  | succ n ih =>
    obtain ⟨copied,other⟩ := ih (by omega)
    have last : regEval (copyBank src dst n) mem (src+n)=mem (src+n) := other _ (by omega)
    have update : regEval (copyBank src dst (n+1)) mem =
        Function.update (regEval (copyBank src dst n) mem) (dst+n) (mem (src+n)) := by
      simp [copyBank,regEval,List.foldl_append,Assignment.apply,RegOp.eval,regEval] at last ⊢
      rw [last]
    rw [update]
    constructor
    · intro i hi
      by_cases e : i=n
      · subst i; simp
      · rw [Function.update_of_ne (by omega : dst+i≠dst+n)]
        exact copied i (by omega)
    · intro a ha
      rw [Function.update_of_ne (by omega : a≠dst+n)]
      exact other a (by omega)

end ExactPatternStream.MachineProof
end

/- Stage.TrainingInputRAM -/
section
namespace ExactPatternStream.MachineProof
open DynBrooks

theorem training_input_read {w : ℕ} (Q : Program) (ω : ℕ → BitVec w) (c : Config w)
    (code : ∀ i < trainingInputCode.length,Q[c.pc+i]?=trainingInputCode[i]?)
    (symbol : ℕ) (tail : List ℕ) (input : c.input=(symbol+1)::tail)
    (unit : c.mem 8=1) (fit : symbol+1 < 2^w) :
    let d := run Q ω c trainingInputCode.length
    d.pc=c.pc+2 ∧ d.input=tail ∧ d.output=c.output ∧ d.coinPos=c.coinPos ∧
    d.mem 0=BitVec.ofNat w symbol ∧ (d.mem 18).toNat=symbol+1 ∧
    d.written=insert 0 (insert 18 c.written) ∧
    (∀ j, j ≠ 0 → j ≠ 18 → d.mem j=c.mem j) := by
  have atRead : Q[c.pc]?=some (.read 18) := by simpa [trainingInputCode] using code 0 (by decide)
  have atSub : Q[c.pc+1]?=some (.sub 0 18 8) := code 1 (by decide)
  let a := {c.assign 18 (BitVec.ofNat w (symbol+1)) with input := tail}
  let b := a.assign 0 (BitVec.ofNat w symbol)
  have first : step Q ω c=a := by simp [step,atRead,input,a]
  have sub : BitVec.ofNat w (symbol+1) - BitVec.ofNat w 1 = BitVec.ofNat w symbol := by
    simpa only [Nat.add_sub_cancel] using
      BitVec.ofNat_sub_ofNat_of_le (w:=w) (symbol+1) 1 (by omega) (by omega)
  have apc : a.pc=c.pc+1 := rfl
  have second : step Q ω a=b := by
    rw [step,apc,atSub]
    change a.assign 0 _ = b
    have digit : a.mem 18=BitVec.ofNat w (symbol+1) := by simp [a,Config.assign]
    have one : a.mem 8=BitVec.ofNat w 1 := by simpa [a,Config.assign] using unit
    rw [digit,one,sub]
  have run2 : run Q ω c trainingInputCode.length=b := by
    change run Q ω c (1+1)=_
    rw [run_succ,run_succ,run_zero,first,second]
  rw [run2]
  refine ⟨by simp [a,b,Config.assign,Nat.add_assoc],rfl,rfl,rfl,?_,?_,rfl,?_⟩
  · simp [a,b,Config.assign]
  · simp [a,b,Config.assign,BitVec.toNat_ofNat,Nat.mod_eq_of_lt fit]
  · intro j h0 h18
    simp [a,b,Config.assign,Function.update_of_ne h0,Function.update_of_ne h18]

end ExactPatternStream.MachineProof
end

/- Stage.TrainedNodeWidth -/
section
namespace ExactPatternStream.ImplementationProof
open ExactPatternStream SoundProof CompletenessProof ResidualProof

theorem trained_width_product {σ : ℕ} (P T : List (Fin σ)) (ω : Seeds σ P.length)
    (i : ℕ) (hi : i≤ topIndex (seededBuild P T ω)) :
    let B := seededBuild P T ω
    (lvl B i).w=∏ j ∈ Finset.range i,(lvl B j).g := by
  let B := seededBuild P T ω
  change i≤ topIndex B at hi
  change (lvl B i).w=∏ j ∈ Finset.range i,(lvl B j).g
  induction i with
  | zero =>
    change (lvl (build (seededF ω) (rawStr P) (rawStr T)) 0).w=_
    unfold build; rw [buildFrom]; dsimp only
    split_ifs <;> simp [lvl,lastLevel]
  | succ i ih =>
    have adj := adjacent (seededF ω) (rawStr P) (rawStr T) i (by omega : i< topIndex B)
    have next : (lvl B (i+1)).w=(lvl B i).w*(lvl B i).g := (parent_facts _ _ _ adj).width
    rw [Finset.prod_range_succ,next,ih (by omega)]

theorem trained_width_fits {σ : ℕ} (P T : List (Fin σ)) (ω : Seeds σ P.length)
    (hmn : P.length≤ T.length) (i : ℕ) (hi : i≤ topIndex (seededBuild P T ω)) :
    (lvl (seededBuild P T ω) i).w<2^(4*ell T.length) := by
  let B := seededBuild P T ω
  let n := T.length
  change i≤ topIndex B at hi
  change (lvl B i).w<2^(4*ell n)
  have entire : (∏ j ∈ Finset.range (topIndex B),(lvl B j).g)≤(P.length+1)^3 := by
    simpa [B,seededBuild,rawStr,Level.g] using group_sizes_product (seededF ω) (rawStr P) (rawStr T)
  have prefix_bound : (Finset.range i).prod (fun j=>(lvl B j).g) ≤
      (Finset.range (topIndex B)).prod (fun j=>(lvl B j).g) :=
    Finset.prod_le_prod_of_subset_of_one_le' (Finset.range_mono hi) (fun j _ _ => by simp [Level.g])
  have word : n+1 ≤ 2^ell n :=
    (Nat.le_pow_clog (by decide : 1<2) _).trans (Nat.pow_le_pow_right (by decide) (le_max_right _ _))
  have high : ell n>0 := lt_of_lt_of_le (by decide : 0<1) (le_max_left _ _)
  calc
    _ = ∏ j ∈ Finset.range i,(lvl B j).g := trained_width_product P T ω i hi
    _ ≤ (P.length+1)^3 := prefix_bound.trans entire
    _ ≤ (2^ell n)^3 := Nat.pow_le_pow_left ((Nat.add_le_add_right hmn 1).trans word) _
    _ < 2^(4*ell n) := by
      rw [←pow_mul]; apply Nat.pow_lt_pow_right (by decide : 1<2); omega

theorem trained_count_field_fits {σ : ℕ} (P T : List (Fin σ)) (ω : Seeds σ P.length)
    (hmn : P.length≤ T.length) (i : ℕ) (hi : i< topIndex (seededBuild P T ω)) :
    Nat.clog 2 ((lvl (seededBuild P T ω) i).c+2)≤4*ell T.length := by
  let B := seededBuild P T ω
  have pos : 0<(∏ j ∈ Finset.range i,(lvl B j).g) :=
    Finset.prod_pos fun j _ => by simp [Level.g]
  have small := trained_width_fits P T ω hmn (i+1) hi
  rw [trained_width_product P T ω (i+1) hi,Finset.prod_range_succ] at small
  have cg : (lvl B i).g ≤ (∏ j ∈ Finset.range i,(lvl B j).g)*(lvl B i).g :=
    Nat.le_mul_of_pos_left _ pos
  exact Nat.clog_le_of_le_pow ((cg.trans_lt small).le)

end ExactPatternStream.ImplementationProof
end

/- Stage.TrainingPromotionFit -/
section
namespace ExactPatternStream.ImplementationProof
open DynBrooks SoundProof

theorem promotion_word_fit {σ w : ℕ} (P T : List (Fin σ)) (ω : Seeds σ P.length)
    (hmn : P.length ≤ T.length) (word : 4 * ell T.length ≤ w)
    (i : ℕ) (hi : i < topIndex (seededBuild P T ω)) :
    let L := lvl (seededBuild P T ω) i
    L.c + 2 < 2^w ∧ L.w * (L.c + 2) < 2^w ∧
      (BitVec.ofNat w (L.w * (L.c + 2))).toNat = (lvl (seededBuild P T ω) (i+1)).w := by
  let B := seededBuild P T ω
  let L := lvl B i
  have adj := adjacent (seededF ω) (rawStr P) (rawStr T) i hi
  have next : (lvl B (i+1)).w = L.w * (L.c+2) := (parent_facts _ _ _ adj).width
  have small := (trained_width_fits P T ω hmn (i+1) hi).trans_le
    (Nat.pow_le_pow_right (show 0 < 2 by decide) word)
  change (lvl B (i+1)).w < 2^w at small
  rw [next] at small
  have pos : 0 < L.w := by
    change 0 < (lvl B i).w
    rw [trained_width_product P T ω i hi.le]
    exact Finset.prod_pos fun j _ => by simp [Level.g]
  refine ⟨(Nat.le_mul_of_pos_left _ pos).trans_lt small, small, ?_⟩
  change (BitVec.ofNat w (L.w * (L.c + 2))).toNat = (lvl B (i+1)).w
  rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt small]
  exact next.symm

end ExactPatternStream.ImplementationProof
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

/- Stage.TextLaneResetLayout -/
section
namespace ExactPatternStream.MachineProof
open DynBrooks ImplementationProof PackedRAM CounterProof

theorem text_payload_length (σ m n i c : ℕ) :
    let h:=countHashBits σ m i c
    let u:=levelBits σ m i
    let g:=Nat.clog 2 (c+2)
    let t:=(g+1)*slotBits (kCnt σ m) n+5
    countPayloadBits σ m n i c=2*h+2*u+(3*g+1)+t := by
  intro h u g t
  have v : Nat.clog 2 (2*(c+2))=g+1 := by
    rw [Nat.clog_of_two_le (by decide) (by omega : 2≤2*(c+2))]
    rw [show (2*(c+2)+2-1)/2=c+2 by omega]
  simp only [countPayloadBits,v]
  dsimp only [t,u,g,h]; omega

theorem prepare_text_reset {Q : Program} {w σ m n i c base start : ℕ} (ω : ℕ→BitVec w) (a : Config w)
    (site : ∀ k< resetLayoutOps.length,Q[a.pc+k]?=resetLayoutOps[k]?.map Assignment.instr)
    (ptr : (a.mem 1).toNat=start) (word : (a.mem 2).toNat=w) (heap : (a.mem 3).toNat=base)
    (unit : a.mem 8=1) (depth : (a.mem 10).toNat=Nat.clog 2 (c+2)) (count : (a.mem 12).toNat=c)
    (level : (a.mem 14).toNat=i)
    (scale : a.mem 34=BitVec.ofNat w (340*hashB σ m))
    (root : a.mem 35=BitVec.ofNat w (if i=0 then bigL σ m else 0))
    (bits : a.mem 36=BitVec.ofNat w (levelBits σ m i)) (slot : a.mem 37=BitVec.ofNat w (slotBits (kCnt σ m) n))
    (hw : 0< w) (endFits : start+countPayloadBits σ m n i c<2^w) :
    let z:=run Q ω a 23
    let h:=countHashBits σ m i c
    let u:=levelBits σ m i
    let g:=Nat.clog 2 (c+2)
    let tail:=(g+1)*slotBits (kCnt σ m) n+5
    z.pc=a.pc+23 ∧ ResetRecordOperands z base start h u g tail i c ∧
    (z.mem 50).toNat=start+countPayloadBits σ m n i c ∧
    z.input=a.input ∧ z.output=a.output ∧ z.coinPos=a.coinPos ∧
    (∀ r, r<38 ∨ 51≤ r → z.mem r=a.mem r) ∧
    z.written⊆a.written∪Finset.range 51 := by
  intro z h u g tail
  obtain ⟨pc,mem,zi,zo,zc,zw⟩:=reg_circuit Q ω resetLayoutOps a site
  change z.mem=regEval resetLayoutOps a.mem at mem
  let W:=BitVec.ofNat w
  have cast {r v : ℕ} (hr : (a.mem r).toNat=v) : a.mem r=W v:=by rw [←hr];simp [W]
  have len : countPayloadBits σ m n i c=2*h+2*u+(3*g+1)+tail := text_payload_length .. 
  have endWord : start+2*h+2*u+(3*g+1)+tail<2^w:=by omega
  let t:=slotBits (kCnt σ m) n
  let rootTerm:=if i=0 then bigL σ m else 0
  let triple:=a.mem 10+a.mem 10+a.mem 10
  let doubleHash:=a.mem 34*(triple+a.mem 35)
  let origin:=a.mem 1+doubleHash+a.mem 36+a.mem 36
  let sh:=doubleHash >>> (a.mem 8).toNat
  let tailPos:=origin+triple+a.mem 8
  let tailSize:=(a.mem 10+a.mem 8)*a.mem 37+(a.mem 8+a.mem 8+(a.mem 8+a.mem 8)+a.mem 8)
  have exactRegs : z.mem 40=a.mem 1+sh ∧ z.mem 41=sh ∧ z.mem 42=tailPos ∧ z.mem 43=tailSize ∧
      z.mem 44=a.mem 2 ∧ z.mem 45=a.mem 3 ∧ z.mem 46=origin ∧ z.mem 47=a.mem 10 ∧
      z.mem 48=a.mem 14 ∧ z.mem 49=a.mem 12 ∧ z.mem 50=tailPos+tailSize := by
    rw [mem]
    simp [resetLayoutOps,regEval,Assignment.apply,RegOp.eval,triple,doubleHash,origin,sh,tailPos,tailSize]
  have tri : triple=W (3*g) := by dsimp [triple];rw [cast depth];simp only [W,←BitVec.ofNat_add];congr 1;omega
  have dh : doubleHash=W (2*h) := by
    dsimp only [doubleHash];rw [scale,tri,root]
    dsimp only [h,countHashBits,g,W];rw [←BitVec.ofNat_add,←BitVec.ofNat_mul]
    congr 1;ring
  have half : sh=W h := by
    dsimp only [sh];rw [dh,unit,show (1:BitVec w).toNat=1 from BitVec.toNat_one hw]
    apply BitVec.eq_of_toNat_eq
    simp [W,BitVec.toNat_ushiftRight,Nat.mod_eq_of_lt (by omega : 2*h<2^w),Nat.shiftRight_eq_div_pow,
      Nat.mod_eq_of_lt (by omega : h<2^w)]
  have po : origin=W (start+2*h+2*u) := by
    dsimp only [origin];rw [cast ptr,dh,bits];simp only [W,←BitVec.ofNat_add];congr 1;dsimp only [u];omega
  have tp : tailPos=W (start+2*h+2*u+(3*g+1)) := by
    dsimp only [tailPos];rw [po,tri,unit];simp only [W,show (1:BitVec w)=BitVec.ofNat w 1 from rfl,←BitVec.ofNat_add];congr 1
  have ts : tailSize=W tail := by
    dsimp only [tailSize];rw [cast depth,unit,slot]
    simp only [W,show (1:BitVec w)=BitVec.ofNat w 1 from rfl,←BitVec.ofNat_add,←BitVec.ofNat_mul];rfl
  obtain ⟨v40,v41,v42,v43,v44,v45,v46,v47,v48,v49,v50⟩:=exactRegs
  have val (x : ℕ) (hx : x<2^w) : (W x).toNat=x := by simp [W,BitVec.toNat_ofNat,Nat.mod_eq_of_lt hx]
  refine ⟨pc,⟨?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩,?_,zi,zo,zc,?_,?_⟩
  · rw [v40,cast ptr,half,show W start+W h=W (start+h) from (BitVec.ofNat_add ..).symm,val _ (by omega)]
  · rw [v41,half,val _ (by omega)]
  · rw [v42,tp,val _ (by omega)]
  · rw [v43,ts,val _ (by omega)]
  · exact (congrArg BitVec.toNat v44).trans word
  · exact (congrArg BitVec.toNat v45).trans heap
  · rw [v46,po,val _ (by omega)]
  · exact (congrArg BitVec.toNat v47).trans depth
  · exact (congrArg BitVec.toNat v48).trans level
  · exact v49.trans (cast count)
  · rw [v50,tp,ts,show W (start+2*h+2*u+(3*g+1))+W tail=W (start+2*h+2*u+(3*g+1)+tail) from (BitVec.ofNat_add ..).symm,
      val _ endWord,len];omega
  · intro r hr;rw [mem];apply regEval_preserves
    intro hit
    have bounded : regCells resetLayoutOps⊆Finset.Icc 38 50:=by decide
    have := Finset.mem_Icc.mp (bounded hit);omega
  · rw [show z.written=a.written∪regCells resetLayoutOps from zw]
    exact Finset.union_subset_union_right (by decide)
end ExactPatternStream.MachineProof
end

/- Stage.TextPassReadRow -/
section
namespace ExactPatternStream.MachineProof
open DynBrooks ImplementationProof PackedRAM CounterProof

private theorem lemma92TextPassReadRow_pre_value {w : ℕ} (m : ℕ→BitVec w) (i j : ℕ) (h : (i,j)∈lemma92TextPassReadRow_preMoves) :
    regEval readTextRowStart m i=m j := by
  simp only [lemma92TextPassReadRow_preMoves,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with h|h|h|h|h|h|h|h <;> cases h <;>
    simp [readTextRowStart,regEval,Assignment.apply,RegOp.eval]

private theorem lemma92TextPassReadRow_post_value {w : ℕ} (m : ℕ→BitVec w) (i j : ℕ) (h : (i,j)∈lemma92TextPassReadRow_postMoves) :
    regEval readTextRowReturn m i=m j := by
  simp only [lemma92TextPassReadRow_postMoves,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with h|h|h|h|h|h|h|h|h|h|h|h|h|h <;> cases h <;>
    simp [readTextRowReturn,regEval,Assignment.apply,RegOp.eval]

set_option maxRecDepth 5000 in
theorem text_read_row {w σ m n i c base height start width entry : ℕ} {Q : Program}
    (site : TextRowAt Q entry) (ω : ℕ→BitVec w) (z : Config w) (pc : z.pc=entry)
    (C : TextScanConstants σ m n base height z.mem) (ptr : TextScanPointer σ m i start width z.mem)
    (header : HeaderImage z base start (countHeader c)) (safe : 289≤ base) (big : 2<2^w)
    (countFit : c+2<2^w) (prodFit : (c+2)*width<2^w)
    (heapFit : base+(start+(countHeader c).length)/w<2^w)
    (offFit : start+(countHeader c).length+countPayloadBits σ m n i c<2^w) :
    let payload:=start+(countHeader c).length
    let depth:=Nat.clog 2 (c+2)
    let bank:=payload+2*countHashBits σ m i c+2*levelBits σ m i+(3*depth+1)
    ∃ t, let d:=run Q ω z t
      d.pc=entry+77 ∧ TextParsedRow σ m i c base payload (z.mem 242) d.mem ∧
      PadParameters w (kCnt σ m) base bank (slotBits (kCnt σ m) n) depth d ∧
      (d.mem 33).toNat=c+2 ∧ (d.mem 240).toNat=payload+countPayloadBits σ m n i c ∧
      (d.mem 241).toNat=(c+2)*width ∧ d.input=z.input ∧ d.output=z.output ∧ d.coinPos=z.coinPos ∧
      (∀ j, 51≤ j → j≠240 → j≠241 → d.mem j=z.mem j) ∧
      ∀ k≤ t,(run Q ω z k).written⊆z.written∪textReadCells := by
  intro payload depth bank
  let b:=run Q ω z 8
  obtain ⟨bp,bm,bi,bo,bc,bw⟩:=reg_circuit Q ω readTextRowStart z (pc ▸ site.start)
  change b.mem=regEval readTextRowStart z.mem at bm
  change b.written=z.written∪regCells readTextRowStart at bw
  have bp' : b.pc=entry+8:=bp.trans (congrArg (·+8) pc)
  have pre (i j : ℕ) (h : (i,j)∈lemma92TextPassReadRow_preMoves) : b.mem i=z.mem j := by rw [bm]; exact lemma92TextPassReadRow_pre_value _ _ _ h
  have preN (i j : ℕ) (h : (i,j)∈lemma92TextPassReadRow_preMoves) := congrArg BitVec.toNat (pre i j h)
  have highB (j : ℕ) (h : 38≤ j) : b.mem j=z.mem j := by
    rw [bm]; apply regEval_preserves
    intro bad; have := Finset.mem_range.mp ((by decide : regCells readTextRowStart⊆Finset.range 38) bad); omega
  have image : HeaderImage b base start (countHeader c) := by
    intro j hj
    have eqn : readBit b.mem base (start+j)=readBit z.mem base (start+j) := by
      unfold readBit
      rw [highB _ ((by omega : 38≤ base).trans (Nat.le_add_right ..))]
    exact eqn.trans (header j hj)
  obtain ⟨s,_,sp,s1,s10,s12,s8,si,so,sc,skeep,sw⟩ := inline_scan_count_header site.scan ω b base start c bp'
    ((preN 1 240 (by decide)).trans ptr.address) ((preN 2 238 (by decide)).trans C.word)
    ((preN 3 239 (by decide)).trans C.heap) (by omega) big (by omega) (by omega) heapFit image
  let d:=run Q ω b s
  have here : d.pc=entry+37 := sp
  have sf (j : ℕ) (h : j∉scanCountCells) : d.mem j=b.mem j := skeep j h
  have old (i j : ℕ) (h : (i,j)∈lemma92TextPassReadRow_preMoves) (keep : i∉scanCountCells) :
      d.mem i=z.mem j := (sf i keep).trans (pre i j h)
  have sn (i j : ℕ) (h : (i,j)∈lemma92TextPassReadRow_preMoves) (keep : i∉scanCountCells) :=
    congrArg BitVec.toNat (old i j h keep)
  have slot : d.mem 37=BitVec.ofNat w (slotBits (kCnt σ m) n) := by
    rw [old 37 244 (by decide) (by decide),←C.slots]; simp
  have scale : d.mem 34=BitVec.ofNat w (340*hashB σ m) := (old 34 245 (by decide) (by decide)).trans C.scale
  have root : d.mem 35=BitVec.ofNat w (if i=0 then bigL σ m else 0) := (old 35 253 (by decide) (by decide)).trans ptr.root
  have bits : d.mem 36=BitVec.ofNat w (levelBits σ m i) := (old 36 254 (by decide) (by decide)).trans ptr.label
  have widthW := (sn 2 238 (by decide) (by decide)).trans C.word
  have baseW := (sn 3 239 (by decide) (by decide)).trans C.heap
  have levelW := (sn 14 236 (by decide) (by decide)).trans ptr.index
  have hw : 0< w := by by_contra! h; simp_all
  obtain ⟨ep,layout,next,ei,eo,ec,ekeep,ew⟩:=prepare_text_reset ω d
    (here ▸ site.size) s1 widthW baseW s8 s10 s12 levelW scale root bits slot hw offFit
  let e:=run Q ω d 23
  have ep' : e.pc=entry+60 := ep.trans (congrArg (·+23) here)
  have unchanged (j : ℕ) (h : 51≤ j) : e.mem j=z.mem j := by
    rw [ekeep j (Or.inr h),sf j (fun bad=> by
      have := Finset.mem_range.mp ((by decide : scanCountCells⊆Finset.range 13) bad)
      omega),highB j (by omega)]
  have num (j : ℕ) (h : 51≤ j) := congrArg BitVec.toNat (unchanged j h)
  let f:=run Q ω e 17
  obtain ⟨fp,fm,fi,fo,fc,fw⟩:=reg_circuit Q ω readTextRowReturn e (ep' ▸ site.restore)
  change f.mem=regEval readTextRowReturn e.mem at fm
  change f.written=e.written∪regCells readTextRowReturn at fw
  have post (i j : ℕ) (h : (i,j)∈lemma92TextPassReadRow_postMoves) : f.mem i=e.mem j := by rw [fm]; exact lemma92TextPassReadRow_post_value _ _ _ h
  have afterN (i j : ℕ) (h : (i,j)∈lemma92TextPassReadRow_postMoves) := congrArg BitVec.toNat (post i j h)
  have high (i j : ℕ) (h : (i,j)∈lemma92TextPassReadRow_postMoves) (hj : 51≤ j) := (post i j h).trans (unchanged j hj)
  have highN (i j : ℕ) (h : (i,j)∈lemma92TextPassReadRow_postMoves) (hj : 51≤ j) := congrArg BitVec.toNat (high i j h hj)
  have preserved (j : ℕ) (lo : j<38) (sk : j∉regCells readTextRowReturn) : f.mem j=d.mem j := by
    rw [fm,regEval_preserves _ _ _ sk,ekeep j (Or.inl lo)]
  have presN (j : ℕ) (lo : j<38) (sk : j∉regCells readTextRowReturn) :=
    congrArg BitVec.toNat (preserved j lo sk)
  have loaded : TextParsedRow σ m i c base payload (z.mem 242) f.mem :=
    ⟨(presN 1 (by decide) (by decide)).trans s1,(presN 2 (by decide) (by decide)).trans widthW,
     (presN 3 (by decide) (by decide)).trans baseW,(preserved 8 (by decide) (by decide)).trans s8,
     (presN 10 (by decide) (by decide)).trans s10,(presN 12 (by decide) (by decide)).trans s12,
     (presN 14 (by decide) (by decide)).trans levelW,(highN 32 246 (by decide) (by decide)).trans C.prime,
     (preserved 34 (by decide) (by decide)).trans scale,(preserved 35 (by decide) (by decide)).trans root,
     (preserved 36 (by decide) (by decide)).trans bits,high 37 242 (by decide) (by decide),
     (highN 38 248 (by decide) (by decide)).trans C.exponent,(highN 39 247 (by decide) (by decide)).trans C.alphabet,
     (highN 40 236 (by decide) (by decide)).trans ptr.index,(highN 42 249 (by decide) (by decide)).trans C.radix⟩
  have ez (i : ℕ) (h : i<38) : e.mem i=d.mem i := ekeep _ (Or.inl h)
  have pad : PadParameters w (kCnt σ m) base bank (slotBits (kCnt σ m) n) depth f :=
    ⟨(afterN 30 42 (by decide)).trans layout.tailStart,
     (afterN 31 10 (by decide)).trans ((congrArg BitVec.toNat (ez 10 (by decide))).trans s10),
     (highN 23 249 (by decide) (by decide)).trans C.radix,(highN 25 238 (by decide) (by decide)).trans C.word,
     (highN 26 239 (by decide) (by decide)).trans C.heap,(highN 27 244 (by decide) (by decide)).trans C.slots,
     (highN 28 256 (by decide) (by decide)).trans C.precision⟩
  have regs : f.mem 33=e.mem 12+e.mem 8+e.mem 8 ∧ f.mem 241=(e.mem 12+e.mem 8+e.mem 8)*e.mem 231 := by rw [fm]; exact ⟨rfl,rfl⟩
  have arity : e.mem 12+e.mem 8+e.mem 8=BitVec.ofNat w (c+2) := by
    rw [ez 12 (by decide),ez 8 (by decide),show d.mem 12=BitVec.ofNat w c by rw [←s12];simp [d],s8]
    change BitVec.ofNat w c+BitVec.ofNat w 1+BitVec.ofNat w 1=_
    rw [←BitVec.ofNat_add,←BitVec.ofNat_add]
  have nextWidth : (f.mem 241).toNat=(c+2)*width := by rw [regs.2,arity,BitVec.toNat_mul,
    BitVec.toNat_ofNat,Nat.mod_eq_of_lt countFit,num 231 (by decide),ptr.nodeWidth,Nat.mod_eq_of_lt prodFit]
  have total : run Q ω z (((8+s)+23)+17)=f := by rw [run_add,run_add,run_add]
  refine ⟨((8+s)+23)+17,?_⟩
  dsimp only; rw [total]
  refine ⟨fp.trans (congrArg (·+17) ep'),loaded,pad,?_,(afterN 240 50 (by decide)).trans next,nextWidth,
    fi.trans (ei.trans (si.trans bi)),fo.trans (eo.trans (so.trans bo)),fc.trans (ec.trans (sc.trans bc)),?_,?_⟩
  · rw [regs.1,arity,BitVec.toNat_ofNat,Nat.mod_eq_of_lt countFit]
  · intro j hj h₀ h₁
    rw [fm,regEval_preserves _ _ _ (fun bad=> by
      have h := (by decide : regCells readTextRowReturn⊆textReadCells) bad
      simp [textReadCells,h₀,h₁,Nat.not_lt.mpr hj] at h),unchanged j hj]
  · intro k hk
    apply (run_written_mono Q ω z hk).trans
    rw [total]
    let R:=z.written∪textReadCells
    have inc {A : Finset ℕ} (h : A⊆textReadCells) : A⊆R := h.trans Finset.subset_union_right
    have lowB : b.written⊆R := by rw [bw]; exact Finset.union_subset Finset.subset_union_left (inc (by decide))
    have lowD : d.written⊆R := (sw s le_rfl).trans (Finset.union_subset lowB (inc (by decide)))
    have lowE : e.written⊆R := ew.trans (Finset.union_subset lowD (inc (by decide)))
    rw [fw]; exact Finset.union_subset lowE (inc (by decide))

end ExactPatternStream.MachineProof
end

/- Stage.TextPassForward -/
section
namespace ExactPatternStream.MachineProof
open DynBrooks ImplementationProof PackedRAM

theorem text_forward_gate {w entry : ℕ} {Q : Program} {row : ℕ→Program}
    (site : TextForwardAt Q entry row) (ω : ℕ→BitVec w) (z : Config w) (pc : z.pc=entry)
    (carry : Bool) (sign : (z.mem 234).msb=carry)
    (i h : ℕ) (index : (z.mem 236).toNat=i) (height : (z.mem 235).toNat=h)
    (le : i≤ h) (fits : 2*h<2^w) :
    ∃ t, let d:=run Q ω z t
      d.pc=(if carry && decide (i< h) then entry+5 else textForwardStop entry row) ∧
      d.input=z.input ∧ d.output=z.output ∧ d.coinPos=z.coinPos ∧
      (∀ j, j≠233 → d.mem j=z.mem j) ∧ d.written⊆insert 233 z.written := by
  have f₀ : Q[entry]?=some (.bltz 234 (entry+2)) := by simpa [textForwardGate] using site.gate 0 (by decide)
  have f₁ : Q[entry+1]?=some (.jmp (textForwardStop entry row)) := site.gate 1 (by decide)
  have f₂ : Q[entry+2]?=some (.sub 233 236 235) := site.gate 2 (by decide)
  have f₃ : Q[entry+3]?=some (.bltz 233 (entry+5)) := site.gate 3 (by decide)
  have f₄ : Q[entry+4]?=some (.jmp (textForwardStop entry row)) := site.gate 4 (by decide)
  have cmp : (z.mem 236-z.mem 235).msb=decide (i< h) := by
    rw [signed_compare _ _ (by omega) (by omega),index,height]
  cases carry with
  | false =>
    refine ⟨2,?_⟩
    simp [run,Function.iterate_succ_apply',step,pc,f₀,f₁,sign,Finset.subset_insert]
  | true =>
    by_cases active : i< h
    · refine ⟨3,?_⟩
      simp [run,Function.iterate_succ_apply',step,pc,f₀,f₂,f₃,sign,cmp,active,Config.assign]
      intro j hj; simp [Function.update_of_ne,hj]
    · refine ⟨4,?_⟩
      simp [run,Function.iterate_succ_apply',step,pc,f₀,f₂,f₃,f₄,sign,cmp,active,Config.assign]
      intro j hj; simp [Function.update_of_ne,hj]

theorem text_forward_advance {w entry i h : ℕ} {Q : Program} {row : ℕ→Program}
    (site : TextForwardAt Q entry row) (ω : ℕ→BitVec w) (z : Config w)
    (pc : z.pc=entry+82+(row (entry+82)).length)
    (next : Bool) (flag : z.mem 22=bitWord w next) (unit : z.mem 237=1)
    (pos : (z.mem 236).toNat=i) (act : i< h) (fits : 2*h<2^w) :
    let d:=run Q ω z 9
    d.pc=entry ∧ d.mem 242=z.mem 37 ∧ d.mem 243=z.mem 44 ∧ (d.mem 234).msb=next ∧
    (d.mem 236).toNat=i+1 ∧ d.mem 231=z.mem 241 ∧ d.mem 253=0 ∧ d.mem 254=z.mem 252 ∧
    d.input=z.input ∧ d.output=z.output ∧ d.coinPos=z.coinPos ∧
    (∀ j∉regCells textForwardNext,d.mem j=z.mem j) ∧ d.written=z.written∪regCells textForwardNext := by
  let b:=run Q ω z 8
  obtain ⟨bp,bm,bi,bo,bc,bw⟩:=reg_circuit Q ω textForwardNext z (pc ▸ site.advance)
  change b.mem=regEval textForwardNext z.mem at bm
  have loc : b.pc=entry+82+(row (entry+82)).length+8 := bp.trans (congrArg (·+8) pc)
  have endStep : step Q ω b={b with pc:=entry} := by simp [step,loc,site.jump]
  have hw : 0< w := by by_contra! h0; simp_all
  have flagBit : (0-bitWord w next).msb=next := by
    cases next <;> simp [bitWord,BitVec.msb_eq_true_iff_two_mul_ge,BitVec.toNat_sub,
      BitVec.toNat_one hw,Nat.mod_eq_of_lt (by omega : 2^w-1<2^w)] <;> omega
  have inc : (z.mem 236+1).toNat=i+1 := by rw [BitVec.toNat_add,pos,show (1:BitVec w).toNat=1 from BitVec.toNat_one hw,Nat.mod_eq_of_lt (by omega)]
  have vals : b.mem 242=z.mem 37 ∧ b.mem 243=z.mem 44 ∧ b.mem 234=0-z.mem 22 ∧
      b.mem 236=z.mem 236+1 ∧ b.mem 231=z.mem 241 ∧ b.mem 253=0 ∧ b.mem 254=z.mem 252 := by
    rw [bm]; simp [textForwardNext,regEval,Assignment.apply,RegOp.eval,unit]
  obtain ⟨v₁,v₂,v₃,v₄,v₅,v₆,v₇⟩:=vals
  dsimp only
  rw [show 9=8+1 from rfl,run_succ,show run Q ω z 8=b from rfl,endStep]
  refine ⟨rfl,v₁,v₂,?_,?_,v₅,v₆,v₇,bi,bo,bc,?_,bw⟩
  · change (b.mem 234).msb=next; rw [v₃,flag,flagBit]
  · change (b.mem 236).toNat=i+1; rw [v₄,inc]
  · intro j hj; change b.mem j=_; rw [bm,regEval_preserves _ _ j hj]

end ExactPatternStream.MachineProof
end

/- Stage.TextPassScanTypes -/
section
namespace ExactPatternStream.MachineProof
open DynBrooks ImplementationProof PackedRAM CounterProof SoundProof OnlineReport

theorem TextScanConstants.congrMem {w σ m n base h : ℕ} {a b : ℕ→BitVec w}
    (C : TextScanConstants σ m n base h a) (eqn : ∀ j∈textConstantRegs,b j=a j) :
    TextScanConstants σ m n base h b := by
  exact ⟨(congrArg BitVec.toNat (eqn 235 (by decide))).trans C.heightWord,
    (eqn 237 (by decide)).trans C.unit,
    (congrArg BitVec.toNat (eqn 238 (by decide))).trans C.word,
    (congrArg BitVec.toNat (eqn 239 (by decide))).trans C.heap,
    (congrArg BitVec.toNat (eqn 244 (by decide))).trans C.slots,
    (congrArg BitVec.toNat (eqn 256 (by decide))).trans C.precision,
    (eqn 245 (by decide)).trans C.scale,
    (congrArg BitVec.toNat (eqn 246 (by decide))).trans C.prime,
    (congrArg BitVec.toNat (eqn 247 (by decide))).trans C.alphabet,
    (congrArg BitVec.toNat (eqn 248 (by decide))).trans C.exponent,
    (congrArg BitVec.toNat (eqn 249 (by decide))).trans C.radix,
    (eqn 250 (by decide)).trans C.rootTerm,
    (eqn 251 (by decide)).trans C.rootBits,
    (eqn 252 (by decide)).trans C.upperBits⟩

theorem TextPassFrame.trans {w base : ℕ} {arena : Finset ℕ} {a b c : Config w}
    (ab : TextPassFrame base arena a b) (bc : TextPassFrame base arena b c) :
    TextPassFrame base arena a c :=
  ⟨bc.input.trans ab.input,bc.output.trans ab.output,bc.coins.trans ab.coins,
   bc.space.trans (Finset.union_subset ab.space Finset.subset_union_right),
   fun j hj=>(bc.caller j hj).trans (ab.caller j hj)⟩

end ExactPatternStream.MachineProof
end

/- Stage.TextPassForwardStep -/
section
namespace ExactPatternStream.MachineProof
open DynBrooks ImplementationProof PackedRAM CounterProof SoundProof OnlineReport

theorem ForwardLive.gate {w σ m n base h limit i total : ℕ} {counts widths : ℕ→ℕ}
    {carry : Option Label} {z d : Config w} (a : ForwardLive σ m n base h limit counts widths i carry total z)
    (same : ∀ j, j≠233 → d.mem j=z.mem j) : ForwardLive σ m n base h limit counts widths i carry total d := by
  have num (j : ℕ) (hj : j≠233) := congrArg BitVec.toNat (same j hj)
  refine ⟨a.constants.congrMem (fun j hj=> same j (fun e=> by subst j; revert hj; decide)),
    ⟨(num 236 (by decide)).trans a.cursor.index,(num 240 (by decide)).trans a.cursor.address,
     (num 231 (by decide)).trans a.cursor.nodeWidth,(same 253 (by decide)).trans a.cursor.root,
     (same 254 (by decide)).trans a.cursor.label⟩,?_,(num 230 (by decide)).trans a.amount,
     (num 232 (by decide)).trans a.limitWord⟩
  exact ⟨(congrArg BitVec.msb (same 234 (by decide))).trans a.label.flag,
    fun y hy=>(same 242 (by decide)).trans (a.label.value y hy),
    fun y hy=>(same 243 (by decide)).trans (a.label.alpha y hy),a.label.legal⟩

set_option maxRecDepth 5000 in
theorem text_forward_record_between {S : Type} {w σ m n base h limit entry : ℕ} {Q : Program} {row : ℕ→Program}
    (site : TextForwardAt Q entry row) (ω : ℕ→BitVec w) (counts widths : ℕ→ℕ)
    (bank target : TextBank S w) (arena : Finset ℕ) (low : Finset.range 257⊆arena)
    (layout : TextBankLayout σ m n base h w counts widths bank)
    (targetLayout : TextBankLayout σ m n base h w counts widths target)
    (safe : 289≤ base) (big : 2<2^w) (fits : 2*h<2^w)
    (ls : List (FlatStage LeafItem S)) (f : FlatStage LeafItem S) (fs : List (FlatStage LeafItem S))
    (x : Label) (tot : ℕ) (bound : tot≤ limit) (z : Config w)
    (evaluator : TextRowEvaluatorBetween Q ω σ m n base h limit (entry+82) (entry+82+(row (entry+82)).length)
      counts widths bank target arena ls f fs x tot)
    (pc : z.pc=entry+5) (len : ls.length+(f::fs).length=h)
    (live : ForwardLive σ m n base h limit counts widths ls.length (some x) tot z)
    (image : bank (ls++f::fs) z.mem) :
    let out:=f.update f.state x
    let amount:=min limit (tot+out.2.1*padWidth f.item)
    ∃ b, Reach Q ω z b ∧ b.pc=entry ∧
      ForwardLive σ m n base h limit counts widths (ls.length+1) out.2.2 amount b ∧
      target (ls++{f with state:=out.1}::fs) b.mem ∧ TextPassFrame base arena z b := by
  intro out amount
  let i:=ls.length
  let recBits:=countRecordBits σ m n counts
  let start:=startBit recBits i
  let payload:=start+(countHeader (counts i)).length
  have active : i< h := by simp only [List.length_cons] at len; dsimp [i]; omega
  have nextIx : payload+countPayloadBits σ m n i (counts i)=startBit recBits (i+1) := by
    rw [startBit_succ]; simp only [payload,start,recBits,countRecordBits,Nat.add_assoc]
  have upper : startBit recBits (i+1)≤ startBit recBits h := startBit_mono recBits active
  have endFit : payload+countPayloadBits σ m n i (counts i)<2^w := nextIx ▸ upper.trans_lt layout.bitFit
  have pBound : payload≤ startBit recBits h := (Nat.le_add_right ..).trans (nextIx ▸ upper)
  have addr : base+payload/w<2^w := (Nat.add_le_add_left (Nat.div_le_div_right pBound) base).trans_lt layout.arenaFit
  have product : (counts i+2)*widths i<2^w := (layout.widthNext i active) ▸ layout.widthFit i active
  obtain ⟨t,dp,parsed,pad,arity,address,nextWidth,di,do',dc,highD,dspace⟩:=
    text_read_row site.scanner ω z pc live.constants live.cursor (layout.header ls f fs z image)
      safe big (layout.countFit i active) product addr endFit
  let d:=run Q ω z t
  have dpc : d.pc=entry+82 := dp
  have dBank : bank (ls++f::fs) d.mem := layout.same image (fun j hj=> highD j (by omega) (by omega) (by omega))
  have high (j : ℕ) (lo : 51≤ j) (n₀ : j≠240) (n₁ : j≠241) := congrArg BitVec.toNat (highD j lo n₀ n₁)
  have inLabel := live.label.value x rfl
  rw [inLabel] at parsed
  obtain ⟨e,runE,ep,im,total,flag,result,saved,eframe⟩:=evaluator d dpc len dBank
    (live.label.legal x rfl) parsed pad arity ((high _ (by decide) (by decide) (by decide)).trans live.amount)
    ((high _ (by decide) (by decide) (by decide)).trans live.cursor.nodeWidth)
    ((high _ (by decide) (by decide) (by decide)).trans live.limitWord) bound
  have survive (j : ℕ) (a : 235≤ j) (b : j≤256) (c : j≠240) (g : j≠241) :
      e.mem j=z.mem j := (saved j (Or.inr a) b).trans (highD j (by omega) c g)
  have c₁ : TextScanConstants σ m n base h e.mem := live.constants.congrMem (fun j hj=> by
    have bounds : ∀ k∈textConstantRegs, 235≤ k ∧ k≤256 ∧ k≠240 ∧ k≠241 := by decide
    obtain ⟨a,b,c,g⟩:=bounds j hj
    exact survive j a b c g)
  have index : (e.mem 236).toNat=i := (congrArg BitVec.toNat (survive _ (by decide) (by decide) (by decide) (by decide))).trans live.cursor.index
  obtain ⟨bp,carryW,carryA,sign,ix,width,zero,lab,bi,bo,bc,keep,bspace⟩ :=
    text_forward_advance site ω e ep out.2.2.isSome flag c₁.unit index active fits
  let b:=run Q ω e 9
  have c₂ : TextScanConstants σ m n base h b.mem := c₁.congrMem (fun j hj=>
    keep j (Finset.disjoint_left.mp (by decide : Disjoint textConstantRegs (regCells textForwardNext)) hj))
  have ptr : TextScanPointer σ m (i+1) (startBit recBits (i+1)) (widths (i+1)) b.mem := by
    refine ⟨ix,?_,?_,?_,?_⟩
    · rw [keep 240 (by decide),saved 240 (by decide) (by decide)]; exact address.trans nextIx
    · rw [width,saved 241 (by decide) (by decide),layout.widthNext i active]; exact nextWidth
    · simp only [Nat.succ_ne_zero,if_false]; exact zero
    · rw [lab,c₁.upperBits]; simp [levelBits]
  have carry : TextCarry σ m (i+1) out.2.2 b.mem :=
    ⟨sign,fun y hy=> carryW.trans (result y hy).1,fun y hy=> carryA.trans (result y hy).2.1,
     fun y hy=>(result y hy).2.2⟩
  have fitQ : (b.mem 232).toNat=limit := by
    rw [keep 232 (by decide),saved 232 (by decide) (by decide),highD 232 (by decide) (by decide) (by decide)]
    exact live.limitWord
  have size : (b.mem 230).toNat=amount := by rw [keep 230 (by decide),total]; dsimp [amount,out]; rw [layout.width ls f fs z image]
  have used : regCells textForwardNext⊆Finset.range 257 := by decide
  have bBank := targetLayout.same im (fun j hj => keep j (fun bad=> by have := Finset.mem_range.mp (used bad); omega))
  have charge : textReadCells⊆Finset.range 257 := by decide
  have df : TextPassFrame base arena z d := ⟨di,do',dc,(dspace t le_rfl).trans (Finset.union_subset_union_right (charge.trans low)),by
    intro j hj; unfold textProtected at hj; exact highD j (by omega) (by omega) (by omega)⟩
  have bf : TextPassFrame base arena e b := ⟨bi,bo,bc,by rw [bspace]; exact Finset.union_subset_union_right (used.trans low),by
    intro j hj; apply keep
    have dis : ∀ k∈regCells textForwardNext, 230≤ k ∧ k≤254 := by decide
    intro bad; obtain ⟨lo,hi⟩:=dis j bad; unfold textProtected at hj; omega⟩
  exact ⟨b,(show Reach Q ω z d from ⟨t,rfl⟩).trans (runE.trans ⟨9,rfl⟩),bp,
    ⟨c₂,ptr,carry,size,fitQ⟩,bBank,df.trans (eframe.trans bf)⟩

end ExactPatternStream.MachineProof
end

/- Stage.TextPassForwardRun -/
section
namespace ExactPatternStream.MachineProof
open DynBrooks ImplementationProof PackedRAM CounterProof SoundProof OnlineReport

set_option maxRecDepth 5000 in

theorem text_forward_run_between {S : Type} {w σ m n base h limit entry : ℕ} {Q : Program} {row : ℕ→Program}
    (site : TextForwardAt Q entry row) (ω : ℕ→BitVec w) (counts widths : ℕ→ℕ)
    (bank : ℕ→TextBank S w) (arena : Finset ℕ) (low : Finset.range 257⊆arena)
    (layout : ∀ j, TextBankLayout σ m n base h w counts widths (bank j))
    (visit : List (FlatStage LeafItem S) → List (FlatStage LeafItem S) → Option Label → ℕ → Prop)
    (advance : ∀ ls f fs x tot,visit ls (f::fs) (some x) tot →
      let out:=f.update f.state x
      visit (ls++[{f with state:=out.1}]) fs out.2.2 (min limit (tot+out.2.1*padWidth f.item)))
    (stopEarly : ∀ ls f fs tot mem,visit ls (f::fs) none tot →
      bank ls.length (ls++f::fs) mem → bank h (ls++f::fs) mem)
    (evaluator : ∀ ls f fs x tot, visit ls (f::fs) (some x) tot →
      TextRowEvaluatorBetween Q ω σ m n base h limit (entry+82) (entry+82+(row (entry+82)).length)
        counts widths (bank ls.length) (bank (ls.length+1)) arena ls f fs x tot)
    (safe : 289≤ base) (big : 2<2^w) (fits : 2*h<2^w)
    (ls fs : List (FlatStage LeafItem S)) (x : Option Label) (tot : ℕ) (bound : tot≤ limit)
    (z : Config w) (pc : z.pc=entry) (len : ls.length+fs.length=h)
    (live : ForwardLive σ m n base h limit counts widths ls.length x tot z)
    (image : bank ls.length (ls++fs) z.mem) (reachable : visit ls fs x tot) :
    let pkt:=textPacket limit fs x tot
    ∃ d, Reach Q ω z d ∧ d.pc=textForwardStop entry row ∧
      bank h (ls++pkt.1) d.mem ∧ (d.mem 230).toNat=pkt.2.1 ∧
      TextCarry σ m h pkt.2.2 d.mem ∧ TextScanConstants σ m n base h d.mem ∧
      TextPassFrame base arena z d := by
  induction fs generalizing ls x tot z with
  | nil =>
    have last : ls.length=h := by simpa using len
    obtain ⟨t,ep,ei,eo,ec,keep,space⟩ := text_forward_gate site ω z pc x.isSome live.label.flag
      ls.length h live.cursor.index live.constants.heightWord last.le fits
    let e:=run Q ω z t
    have stop : e.pc=textForwardStop entry row := ep.trans (by simp [last])
    have bankE : bank h (ls++[]) e.mem := last ▸ (layout ls.length).same image (fun j hj=> keep j (by omega))
    have stateE := live.gate keep
    have frame : TextPassFrame base arena z e := ⟨ei,eo,ec,space.trans (Finset.insert_subset
      (Finset.mem_union_right _ (low (by decide))) Finset.subset_union_left),
      fun j hj=> keep j (by unfold textProtected at hj;omega)⟩
    cases x with
    | none => exact ⟨e,⟨t,rfl⟩,stop,bankE,stateE.amount,last ▸ stateE.label,stateE.constants,frame⟩
    | some a => exact ⟨e,⟨t,rfl⟩,stop,bankE,stateE.amount,last ▸ stateE.label,stateE.constants,frame⟩
  | cons f fs ih =>
    have act : ls.length< h := by simp only [List.length_cons] at len; omega
    obtain ⟨t,ep,ei,eo,ec,keep,sp⟩ := text_forward_gate site ω z pc x.isSome live.label.flag
      ls.length h live.cursor.index live.constants.heightWord act.le fits
    let e:=run Q ω z t
    have eBank : bank ls.length (ls++f::fs) e.mem := (layout ls.length).same image (fun j hj=> keep j (by omega))
    have eLive := live.gate keep
    have frame : TextPassFrame base arena z e := ⟨ei,eo,ec,sp.trans (Finset.insert_subset
      (Finset.mem_union_right _ (low (by decide))) Finset.subset_union_left),
      fun j hj=> keep j (by unfold textProtected at hj;omega)⟩
    cases x with
    | none =>
      have flag : TextCarry σ m h none e.mem := ⟨eLive.label.flag,by simp,by simp,by simp⟩
      exact ⟨e,⟨t,rfl⟩,ep,stopEarly ls f fs tot e.mem reachable eBank,eLive.amount,flag,eLive.constants,frame⟩
    | some x =>
      have loc : e.pc=entry+5 := ep.trans (by simp [act])
      obtain ⟨b,runB,bp,bLive,bBank,bFrame⟩:=text_forward_record_between site ω counts widths (bank ls.length) (bank (ls.length+1)) arena low
        (layout ls.length) (layout (ls.length+1)) safe big fits ls f fs x tot bound e (evaluator ls f fs x tot reachable) loc len eLive eBank
      let out:=f.update f.state x
      let amount:=min limit (tot+out.2.1*padWidth f.item)
      let first:=ls++[{f with state:=out.1}]
      have firstLen : first.length=ls.length+1 := by simp [first]
      have sum : first.length+fs.length=h := by rw [firstLen]; simp only [List.length_cons] at len;omega
      have next : ForwardLive σ m n base h limit counts widths first.length out.2.2 amount b := firstLen ▸ bLive
      have stored : bank first.length (first++fs) b.mem := by
        rw [firstLen];simpa only [first,List.append_assoc,List.singleton_append] using bBank
      obtain ⟨d,go,atStop,post,words,carry,constants,lastFrame⟩:=ih first out.2.2 amount (Nat.min_le_left ..) b bp sum next stored (advance ls f fs x tot reachable)
      refine ⟨d,(show Reach Q ω z e from ⟨t,rfl⟩).trans (runB.trans go),atStop,?_,words,carry,constants,
        frame.trans (bFrame.trans lastFrame)⟩
      simpa only [first,List.append_assoc,List.singleton_append,textPacket,amount,out] using post

end ExactPatternStream.MachineProof
end

/- Stage.TextLaneStackRate -/
section
namespace ExactPatternStream.ImplementationProof
open DynBrooks MachineProof PackedRAM SeedRow

private theorem lemma92TextLaneStackRate_height_le_record_end (σ m n : ℕ) (counts : ℕ→ℕ) (height : ℕ) :
    height≤ startBit (countRecordBits σ m n counts) height := by
  induction height with
  | zero => omega
  | succ j ih =>
    rw [startBit_succ]
    have pos : 0< countRecordBits σ m n counts j:=by simp only [countRecordBits,countPayloadBits];omega
    omega

theorem text_reset_word_bounds (k : ℕ) : ∃ W : ℕ, ∀ {σ w : ℕ} (P T : List (Fin σ))
    (seed : Seeds σ P.length),1≤ P.length → P.length≤ T.length → 3≤ T.length → σ≤ T.length^k →
    W*ell T.length≤ w → ∀ h,h≤ topIndex (seededBuild P T seed) →
    let counts:=trainedCounts (seededBuild P T seed)
    let bits:=trainedHeapBits σ P.length T.length (seededBuild P T seed) h
    2<2^w ∧ 2*h<2^w ∧ (∀ i< h,counts i<2^w) ∧ (∀ i< h,3*Nat.clog 2 (counts i+2)+1≤ w) ∧
      2*bits<2^w ∧ promotionHeapBase w σ P.length+bits/w+1<2^w := by
  obtain ⟨A,offsets⟩:=count_records_offsets_fit k
  let M:=max A (2048*(k+1))
  refine ⟨M+2,?_⟩
  intro σ w P T seed hm mn hn alphabet wide h live counts bits
  let n:=T.length
  let u:=M*ell n
  have epos:=MainProof.ell_pos n
  have uWide : u+2≤ w:=by change (M+2)*ell n≤ w at wide;rw [Nat.add_mul] at wide;dsimp [u];omega
  have spare : 4*(2^u)≤2^w:=by
    have p:=Nat.pow_le_pow_right (by decide : 0<2) uWide
    rw [pow_add] at p;omega
  have whole : bits<2^u:=(offsets P T seed hn hm mn alphabet h live).trans_le
    (Nat.pow_le_pow_right (by decide) (Nat.mul_le_mul_right _ (le_max_left ..)))
  have hp : h≤ bits:=lemma92TextLaneStackRate_height_le_record_end σ P.length n counts h
  have σpos : 1≤ σ:=lt_of_le_of_lt (Nat.zero_le _) (P[0]'hm).isLt
  have first:=(first_record_address_bounds (j:=0) hm mn hn σpos alphabet (Nat.zero_le _)
    (Nat.mul_le_mul_right (ell n) (le_max_right A (2048*(k+1))))).2.2.2.2.2.1
  change 512+68*bigL σ P.length+1<2^u at first
  have wide' : 2048*ell n≤ w:=
    (Nat.mul_le_mul_right _ (show 2048≤ M from (by omega : 2048≤2048*(k+1)).trans (le_max_right ..))).trans (by omega)
  have small (i : ℕ) (hi : i< h) : Nat.clog 2 (counts i+2)≤4*ell n:=
    trained_count_field_fits P T seed mn i (hi.trans_le live)
  refine ⟨by omega,by omega,?_,fun i hi=> by have q:=small i hi;omega,by omega,?_⟩
  · intro i hi
    have q:=small i hi
    have p:=(Nat.le_pow_clog (by decide : 1<2) (counts i+2)).trans
      (Nat.pow_le_pow_right (by decide) (show Nat.clog 2 (counts i+2)≤ w by omega))
    omega
  · unfold promotionHeapBase recordsBaseAfterSeeds
    have a:=Nat.div_le_self (68*bigL σ P.length) (w/(2*hashQ (hashB σ P.length)))
    have b:=Nat.div_le_self bits w
    omega

end ExactPatternStream.ImplementationProof
end

/- Stage.TextPassPacked -/
section
namespace ExactPatternStream.MachineProof
open DynBrooks ImplementationProof PackedRAM CounterProof SoundProof OnlineReport

theorem text_bits_frame {w base start : ℕ} {a b : ℕ→BitVec w} {bits : List Bool}
    (old : textBitsAt a base start bits) (same : ∀ j,base≤ j → b j=a j) :
    textBitsAt b base start bits := by
  intro i hi
  calc
    readBit b base (start+i)=readBit a base (start+i) := by
      simp only [readBit,same _ (Nat.le_add_right ..)]
    _=_ := old i hi

theorem text_row_at {α : Type} (ls : List α) (f : α) (fs : List α) : (ls++f::fs)[ls.length]?=some f := by
  simp [List.getElem?_append_right]

theorem packed_text_layout {S : Type} {w σ m n base h : ℕ}
    (counts widths : ℕ→ℕ) (meaning : ℕ→FlatStage LeafItem S→List Bool→Prop)
    (next : ∀ i< h,widths (i+1)=(counts i+2)*widths i)
    (countsFit : ∀ i< h,counts i+2<2^w) (widthsFit : ∀ i< h,widths (i+1)<2^w)
    (endFit : startBit (countRecordBits σ m n counts) h<2^w)
    (addrFit : base+startBit (countRecordBits σ m n counts) h/w<2^w) :
    TextBankLayout σ m n base h w counts widths (TextPackedRows σ m n base h counts widths meaning) := by
  refine ⟨?_,?_,?_,next,countsFit,widthsFit,endFit,addrFit⟩
  · rintro fs a b ⟨height,rows⟩ same
    refine ⟨height,?_⟩
    intro i f hf
    obtain ⟨wid,head,bits,size,rel,body⟩:=rows i f hf
    exact ⟨wid,text_bits_frame head same,bits,size,rel,text_bits_frame body same⟩
  · intro ls f fs d bank
    exact (bank.2 ls.length f (text_row_at ..)).header
  · intro ls f fs d bank
    exact (bank.2 ls.length f (text_row_at ..)).width

theorem packed_text_from_heap {S : Type} {w σ m n base h : ℕ} (d : Config w)
    (counts widths : ℕ→ℕ) (meaning : ℕ→FlatStage LeafItem S→List Bool→Prop)
    (fs : List (FlatStage LeafItem S)) (payload : ℕ→List Bool) (len : fs.length=h)
    (sizes : ∀ i< h,(payload i).length=countPayloadBits σ m n i (counts i))
    (rows : ∀ i f, fs[i]?=some f → padWidth f.item=widths i ∧ meaning i f (payload i))
    (heap : HeaderImage d base 0 (countRecordHeap h counts payload)) :
    TextPackedRows σ m n base h counts widths meaning fs d.mem := by
  refine ⟨len,?_⟩
  intro i f hf
  have hi : i< h := by rw [←len];exact (List.getElem?_eq_some_iff.mp hf).1
  obtain ⟨head,body⟩:=count_record_heap_slices d base σ m n h counts payload sizes heap i hi
  exact ⟨(rows i f hf).1,head,payload i,sizes i hi,(rows i f hf).2,body⟩

theorem trained_text_bank_layout {S : Type} (k : ℕ) : ∃ W : ℕ, ∀ {σ w : ℕ} (P T : List (Fin σ))
    (seed : Seeds σ P.length),1≤ P.length → P.length≤ T.length → 3≤ T.length → σ≤ T.length^k →
    W*ell T.length≤ w → ∀ h,h≤ topIndex (seededBuild P T seed) →
    let B:=seededBuild P T seed
    let counts:=trainedCounts B
    let widths:=fun i=>(lvl B i).w
    let base:=promotionHeapBase w σ P.length
    widths 0=1 ∧ 2<2^w ∧ 2*h<2^w ∧
      ∀ meaning : ℕ→FlatStage LeafItem S→List Bool→Prop, TextBankLayout σ P.length T.length base h w
        counts widths (TextPackedRows σ P.length T.length base h counts widths meaning) := by
  obtain ⟨W,fit⟩:=text_reset_word_bounds k
  refine ⟨max W 4,?_⟩
  intro σ w P T seed hm mn hn alphabet wide h height B counts widths base
  have room := fit P T seed hm mn hn alphabet ((Nat.mul_le_mul_right _ (le_max_left ..)).trans wide) h height
  obtain ⟨big,fitH,_,_,endFit,addrFit⟩:=room
  have four : 4*ell T.length≤ w := (Nat.mul_le_mul_right _ (le_max_right ..)).trans wide
  have first := trained_width_product P T seed 0 (Nat.zero_le _)
  refine ⟨by simpa [widths,B] using first,big,fitH,?_⟩
  intro meaning
  apply packed_text_layout
  · intro i hi
    have adj:=adjacent (seededF seed) (rawStr P) (rawStr T) i (hi.trans_le height)
    change (lvl B (i+1)).w=((lvl B i).c+2)*(lvl B i).w
    rw [Nat.mul_comm]
    exact adj.next.width
  · intro i hi
    exact (promotion_word_fit P T seed mn four i (hi.trans_le height)).1
  · intro i hi
    exact (trained_width_fits P T seed mn (i+1) (hi.trans_le height)).trans_le
      (Nat.pow_le_pow_right (by decide) four)
  · change startBit (countRecordBits σ P.length T.length counts) h<2^w
    change 2*startBit (countRecordBits σ P.length T.length counts) h<2^w at endFit
    omega
  · exact (Nat.lt_succ_self _).trans addrFit

end ExactPatternStream.MachineProof
end

/- Stage.TextPassMixed -/
section
namespace ExactPatternStream.MachineProof
open DynBrooks ImplementationProof PackedRAM CounterProof SoundProof OnlineReport

theorem packed_text_map {S : Type} {w σ m n base h : ℕ} {counts widths : ℕ→ℕ}
    {before after : TextRowMeaning S} {fs : List (FlatStage LeafItem S)} {mem : ℕ→BitVec w}
    (state : TextPackedRows σ m n base h counts widths before fs mem)
    (rel : ∀ j f,fs[j]?=some f → ∀ bits,before j f bits → after j f bits) :
    TextPackedRows σ m n base h counts widths after fs mem := by
  refine ⟨state.1,?_⟩
  intro j f atRow
  obtain ⟨width,head,bits,size,rr,body⟩:=state.2 j f atRow
  exact ⟨width,head,bits,size,rel j f atRow bits rr,body⟩

theorem mixed_text_zero {S : Type} (before after : TextRowMeaning S) : mixedTextMeaning before after 0=before := by
  funext j
  simp [mixedTextMeaning]

theorem packed_mixed_to_new {S : Type} {w σ m n base h : ℕ} {counts widths : ℕ→ℕ}
    {before after : TextRowMeaning S} {fs : List (FlatStage LeafItem S)} {mem : ℕ→BitVec w}
    (state : TextPackedRows σ m n base h counts widths (mixedTextMeaning before after h) fs mem) :
    TextPackedRows σ m n base h counts widths after fs mem := by
  apply packed_text_map state
  intro j f atRow
  have inside : j< h := (List.getElem?_eq_some_iff.mp atRow).1.trans_eq state.1
  simp [mixedTextMeaning,inside]

theorem packed_mixed_stop {S : Type} {w σ m n base h : ℕ} {counts widths : ℕ→ℕ}
    {before after : TextRowMeaning S} {ls rest : List (FlatStage LeafItem S)} {mem : ℕ→BitVec w}
    (state : TextPackedRows σ m n base h counts widths (mixedTextMeaning before after ls.length) (ls++rest) mem)
    (same : ∀ j f, (ls++rest)[j]?=some f → ls.length≤ j → ∀ bits,before j f bits → after j f bits) :
    TextPackedRows σ m n base h counts widths (mixedTextMeaning before after h) (ls++rest) mem := by
  apply packed_text_map state
  intro j f atRow bits old
  have upper : j< h := (List.getElem?_eq_some_iff.mp atRow).1.trans_eq state.1
  simp only [mixedTextMeaning,upper,if_true]
  by_cases earlier : j< ls.length
  · simpa only [mixedTextMeaning,earlier,if_true] using old
  · apply same j f atRow (by omega) bits
    simpa only [mixedTextMeaning,earlier,if_false] using old

end ExactPatternStream.MachineProof
end

/- Stage.PatternPassScanSetup -/
section
namespace ExactPatternStream.ImplementationProof
open DynBrooks MachineProof PackedRAM CounterProof SoundProof OnlineReport

set_option maxHeartbeats 1700000
set_option maxRecDepth 7500

theorem pattern_scan_values {σ w j : ℕ} {P T : List (Fin σ)} {seed : Seeds σ P.length} {c : Config w}
    {payload : ℕ→List Bool} {initial : ℕ→ℕ} (data : PatternPassStorage P T seed j c payload initial)
    (pos : 0< j) (room : levelBits σ P.length j≤ w) (x : Fin σ)
    (raw : c.mem 0=BitVec.ofNat w x.val) (unit : c.mem 8=1) :
    let z:=regEval patternScanSetup c.mem
    let m:=P.length
    let n:=T.length
    TextScanConstants σ m n (promotionHeapBase w σ m) j z ∧
      TextScanPointer σ m 0 0 1 z ∧ TextCarry σ m 0 (some (.raw x.val)) z ∧
      (z 230).toNat=0 ∧ (z 232).toNat=(2^w-1)/2 := by
  intro z m n
  let v:=regEval patternScanRowStart c.mem
  have simple (r : ℕ) (out : r∉regCells patternScanScalars) : z r=v r:=by
    change regEval (patternScanRowStart++patternScanScalars) c.mem r=_
    rw [regEval,List.foldl_append]
    exact regEval_preserves _ _ _ out
  have upper : levelBits σ m j=2+hashB σ m+(kCnt σ m+1+expBits σ m):=by simp [levelBits,bCnt,pos.ne']
  have lower : kCnt σ m+1< w:=by rw [upper] at room;omega
  have hw : 0< w:=by omega
  have one : (1:BitVec w).toNat=1:=BitVec.toNat_one hw
  have fit : 2^(kCnt σ m+1)<2^w:=Nat.pow_lt_pow_right (by decide) lower
  have maxw : w<2^w:=Nat.lt_two_pow_self
  have form (r : ℕ) : c.mem r=BitVec.ofNat w (c.mem r).toNat:=by simp
  have hhash : c.mem 141=BitVec.ofNat w (hashB σ m):=by rw [←data.hash];simp
  have lab : c.mem 330=BitVec.ofNat w (2+hashB σ m+(kCnt σ m+1+expBits σ m)):=by rw [←upper,←data.label];simp
  have names : (v 8=c.mem 8) ∧ (v 141=c.mem 141) ∧ (v 330=c.mem 330) ∧ (v 338=c.mem 338):=by
    repeat' apply And.intro
    all_goals apply regEval_preserves <;> decide
  have s : z 245=BitVec.ofNat w (340*hashB σ m) ∧ (z 248).toNat=expBits σ m ∧ (z 249).toNat=2^(kCnt σ m+1):=by
    change regEval patternScanScalars v 245=_ ∧ (regEval patternScanScalars v 248).toNat=_ ∧ (regEval patternScanScalars v 249).toNat=_
    let N:=2+hashB σ m+(kCnt σ m+1+expBits σ m)
    have hN : N<2^w:=by change 2+hashB σ m+_ < _;rw [←upper];exact room.trans_lt maxw
    have prec : kCnt σ m+1<2^w:=(Nat.le_of_lt lower).trans_lt maxw
    have expFit : expBits σ m<2^w:=by dsimp only [N] at hN;omega
    have expW : BitVec.ofNat w (2+hashB σ m+(kCnt σ m+1+expBits σ m))-BitVec.ofNat w 3-
        BitVec.ofNat w (hashB σ m)-BitVec.ofNat w (kCnt σ m)=BitVec.ofNat w (expBits σ m):=by
      rw [show 2+hashB σ m+(kCnt σ m+1+expBits σ m)=expBits σ m+kCnt σ m+hashB σ m+3 by omega]
      simp only [BitVec.ofNat_add,BitVec.add_sub_cancel]
    have kp : c.mem 338=BitVec.ofNat w (kCnt σ m):=data.precision
    simp only [patternScanScalars,regEval,List.foldl_cons,List.foldl_nil,Assignment.apply,RegOp.eval]
    simp [names.1,names.2.1,names.2.2.1,names.2.2.2,unit,hhash,lab,kp,
      show (1:BitVec w)=BitVec.ofNat w 1 from rfl,BitVec.ofNat_add_ofNat,BitVec.ofNat_mul_ofNat,
      expW,BitVec.toNat_ofNat,Nat.mod_eq_of_lt,prec,expFit,fit,
      BitVec.toNat_shiftLeft,Nat.shiftLeft_eq,one] <;> try omega
  have oneNeg : (-1#w).msb=true:=by simp [BitVec.neg_one_eq_allOnes,BitVec.msb_allOnes hw]
  have upper' : levelBits σ m j=levelBits σ m 1:=by simp [levelBits,pos.ne']
  obtain ⟨scale,exponent,radix⟩:=s
  have root := data.rootBits
  have term := data.rootTerm
  have small : kCnt σ m<2^w:=(by omega : kCnt σ m≤ w).trans_lt maxw
  have upperWord : c.mem 330=BitVec.ofNat w (levelBits σ m 1):=by rw [←upper',←data.label];simp
  refine ⟨⟨?_,?_,?_,?_,?_,?_,scale,?_,?_,exponent,radix,?_,?_,?_⟩,⟨?_,?_,?_,?_,?_⟩,⟨?_,?_,?_,?_⟩,?_,?_⟩
  all_goals first | (intro y hy;cases hy;exact .raw x.isLt) | skip
  all_goals try (intro y hy;cases hy)
  all_goals simp [simple 230 (by decide),simple 231 (by decide),simple 232 (by decide),simple 234 (by decide),simple 235 (by decide),simple 236 (by decide),simple 237 (by decide),simple 238 (by decide),simple 239 (by decide),simple 240 (by decide),simple 242 (by decide),simple 243 (by decide),simple 244 (by decide),simple 246 (by decide),simple 247 (by decide),simple 250 (by decide),simple 251 (by decide),simple 252 (by decide),simple 253 (by decide),simple 254 (by decide),simple 256 (by decide),v,patternScanRowStart,regEval,Assignment.apply,RegOp.eval,
    data.level,data.word,data.base,data.slot,data.precision,data.prime,data.alphabet,root,term,upperWord,
    unit,one,raw,oneNeg,packed_raw_label _ _ _ _ x.isLt,alphaOf,MachineProof.bitWord,promotionHeapBase,m,n,
    BitVec.toNat_ofNat,Nat.mod_eq_of_lt small,BitVec.toNat_ushiftRight,Nat.shiftRight_eq_div_pow,
    BitVec.neg_one_eq_allOnes,BitVec.msb_allOnes hw,hw,Nat.mod_eq_of_lt (Nat.one_lt_two_pow_iff.mpr hw.ne')]

end ExactPatternStream.ImplementationProof
end

/- Stage.PatternPassScanFrame -/
section
namespace ExactPatternStream.ImplementationProof
open DynBrooks MachineProof PackedRAM

theorem pattern_save_image {w : ℕ} (m : ℕ→BitVec w) :
    ∀ i,patternSavedField i → regEval patternScanSave m (patternSavedSlot i)=m i:=by
  intro i hi
  let s:=regEval (copyBank 0 368 19) m
  have bank:=copyBank_image (src:=0) (dst:=368) (n:=19) m (Or.inl (by decide))
  have atSave (r : ℕ) : regEval patternScanSave m r =
    (Function.update (Function.update (Function.update s 387 (s 32)) 388 (s 75)) 389 (s 141)) r:=by
    simp [patternScanSave,s,regEval,List.foldl_append,Assignment.apply,RegOp.eval]
  rw [atSave]
  rcases hi with h|rfl|rfl|rfl
  · simp only [patternSavedSlot,if_pos h]
    rw [Function.update_of_ne (by omega : 368+i≠389),Function.update_of_ne (by omega : 368+i≠388),
      Function.update_of_ne (by omega : 368+i≠387)]
    exact (bank.1 i h).trans (by rw [Nat.zero_add])
  all_goals simp [patternSavedSlot,s,bank.2 _ (Or.inl (by decide : 32<368)),
    bank.2 _ (Or.inl (by decide : 75<368)),bank.2 _ (Or.inl (by decide : 141<368))]

theorem pattern_restore_image {w : ℕ} (m : ℕ→BitVec w) :
    ∀ i,patternSavedField i → regEval patternScanRestore m i=m (patternSavedSlot i):=by
  intro i hi
  let s:=regEval (copyBank 368 0 19) m
  have bank:=copyBank_image (src:=368) (dst:=0) (n:=19) m (Or.inr (by decide))
  have atRestore (r : ℕ) : regEval patternScanRestore m r =
    (Function.update (Function.update (Function.update s 32 (s 387)) 75 (s 388)) 141 (s 389)) r:=by
    simp [patternScanRestore,s,regEval,List.foldl_append,Assignment.apply,RegOp.eval]
  rw [atRestore]
  rcases hi with h|rfl|rfl|rfl
  · simp only [patternSavedSlot,if_pos h]
    rw [Function.update_of_ne (by omega : i≠141),Function.update_of_ne (by omega : i≠75),
      Function.update_of_ne (by omega : i≠32)]
    exact (by simpa only [Nat.zero_add] using bank.1 i h)
  all_goals simp [patternSavedSlot,s,bank.2 _ (Or.inr (by decide : 0+19≤387)),
    bank.2 _ (Or.inr (by decide : 0+19≤388)),bank.2 _ (Or.inr (by decide : 0+19≤389))]

theorem pattern_saved_protected (i base : ℕ) (hi : patternSavedField i) :
    textProtected base (patternSavedSlot i) ∧ 368≤ patternSavedSlot i ∧ patternSavedSlot i < 390:=by
  unfold patternSavedSlot textProtected patternSavedField at *
  split_ifs <;> omega

theorem pattern_save_outside (i : ℕ) (h : i < 368 ∨ 390≤ i) : i∉regCells patternScanSave:=by
  simp only [patternScanSave,regCells,List.map_append,List.toFinset_append,Finset.mem_union,not_or]
  refine ⟨?_,?_⟩
  · change i∉regCells (copyBank 0 368 19)
    rw [copyBank_cells];omega
  · simp;omega

theorem pattern_restore_outside (i : ℕ) (h : ¬patternSavedField i) : i∉regCells patternScanRestore:=by
  simp only [patternScanRestore,regCells,List.map_append,List.toFinset_append,Finset.mem_union,not_or]
  refine ⟨?_,?_⟩
  · change i∉regCells (copyBank 368 0 19)
    rw [copyBank_cells];unfold patternSavedField at h;omega
  · unfold patternSavedField at h;simp;omega

theorem pattern_setup_outside (i : ℕ) (hi : i < 230 ∨ 256< i) : i∉regCells patternScanSetup:=by
  simp [regCells,patternScanSetup,patternScanScalars,patternScanRowStart];omega

end ExactPatternStream.ImplementationProof
end

/- Stage.PatternPassHeapBank -/
section
namespace ExactPatternStream.ImplementationProof
open DynBrooks MachineProof PackedRAM CounterProof SoundProof OnlineReport

namespace PatternHeapContents
variable {σ w h : ℕ} {P T : List (Fin σ)} {seed : Seeds σ P.length}

theorem ofStorage {c : Config w} {payload : ℕ→List Bool} {initial : ℕ→ℕ}
    (d : PatternPassStorage P T seed h c payload initial) : PatternHeapContents P T seed h payload c.mem:=by
  have img:=d.image
  have blank:=d.fresh
  rw [d.base] at img blank
  rw [d.firstFree] at blank
  exact ⟨d.lengths,img,blank⟩

theorem restore {a b : Config w} {previous current : ℕ→List Bool} {initial : ℕ→ℕ}
    (old : PatternPassStorage P T seed h a previous initial) (new : PatternHeapContents P T seed h current b.mem)
    (same : ∀ i, patternSavedField i ∨ 160≤ i ∧ i < 230 ∨ 257≤ i ∧ i < 368 ∨ 390≤ i ∧ i < 408 ∨
        456≤ i ∧ i < promotionHeapBase w σ P.length → b.mem i=a.mem i) :
    PatternPassStorage P T seed h b current initial:=by
  have low (i : ℕ) (hr : i=14 ∨ i=75 ∨ i=141 ∨ i=171 ∨ i=192 ∨ i=193 ∨ i=194 ∨ i=202 ∨ i=203 ∨ i=205 ∨ 327≤ i ∧ i≤339) :
      b.mem i=a.mem i:=same i (by unfold patternSavedField;omega)
  have base : (b.mem 328).toNat=promotionHeapBase w σ P.length:=(congrArg BitVec.toNat (low 328 (by decide))).trans old.base
  have end' : (b.mem 329).toNat=trainedHeapBits σ P.length T.length (seededBuild P T seed) h:=(congrArg BitVec.toNat (low 329 (by decide))).trans old.firstFree
  have pack : b.mem 194=a.mem 194:=low 194 (by decide)
  refine ⟨(congrArg BitVec.toNat (low 327 (by decide))).trans old.word,base,end',
    (congrArg BitVec.toNat (low 330 (by decide))).trans old.label,(congrArg BitVec.toNat (low 331 (by decide))).trans old.slot,
    (congrArg BitVec.toNat (low 14 (by decide))).trans old.level,(congrArg BitVec.toNat (low 171 (by decide))).trans old.alphabet,
    (congrArg BitVec.toNat (low 141 (by decide))).trans old.hash,(congrArg BitVec.toNat (low 75 (by decide))).trans old.size,
    (congrArg BitVec.toNat (low 192 (by decide))).trans old.prime,(congrArg BitVec.toNat (low 193 (by decide))).trans old.block,
    (congrArg BitVec.toNat pack).trans old.pack,(low 337 (by decide)).trans old.rootBits,(low 338 (by decide)).trans old.precision,
    (low 339 (by decide)).trans old.rootTerm,new.sizes,?_,?_,?_⟩
  · rw [base];exact new.image
  · rw [base,end'];exact new.fresh
  · have saved:=old.sampler
    rw [old.base] at saved
    rw [base,pack]
    exact ⟨(congrArg BitVec.toNat (low 202 (by decide))).trans saved.addr,(congrArg BitVec.toNat (low 203 (by decide))).trans saved.free,
      (congrArg BitVec.toNat (low 205 (by decide))).trans saved.active,fun i lo hi=>(congrArg BitVec.toNat (same i (by omega))).trans (saved.memory i lo hi)⟩

end PatternHeapContents
end ExactPatternStream.ImplementationProof
end

/- Stage.PatternPassPackedRows -/
section
namespace ExactPatternStream.ImplementationProof
open DynBrooks MachineProof PackedRAM CounterProof SoundProof OnlineReport

theorem pattern_packed_from_store {S : Type} {w σ h : ℕ} {P T : List (Fin σ)} {seed : Seeds σ P.length}
    (c : Config w) (payload : ℕ→List Bool) (initial : ℕ→ℕ) (data : PatternPassStorage P T seed h c payload initial)
    (fs : List (FlatStage LeafItem S)) (height : fs.length=h) (meaning : ℕ→FlatStage LeafItem S→List Bool→Prop)
    (rows : ∀ i f,fs[i]?=some f → padWidth f.item=(lvl (seededBuild P T seed) i).w ∧ meaning i f (payload i)) :
    PatternPackedRows P T seed h meaning fs c.mem:=by
  have heap:=PatternHeapContents.ofStorage data
  exact ⟨packed_text_from_heap c _ _ meaning fs payload height heap.sizes rows heap.image,heap.fresh⟩

theorem pattern_packed_contents {S : Type} {w σ h : ℕ} {P T : List (Fin σ)} {seed : Seeds σ P.length}
    (c : Config w) (fs : List (FlatStage LeafItem S)) (meaning : ℕ→FlatStage LeafItem S→List Bool→Prop)
    (packed : PatternPackedRows P T seed h meaning fs c.mem) :
    ∃ payload,PatternHeapContents P T seed h payload c.mem ∧
      ∀ i f,fs[i]?=some f → padWidth f.item=(lvl (seededBuild P T seed) i).w ∧ meaning i f (payload i):=by
  let B:=seededBuild P T seed
  let counts:=trainedCounts B
  let width:=countRecordBits σ P.length T.length counts
  let base:=promotionHeapBase w σ P.length
  obtain ⟨⟨len,bank⟩,empty⟩:=packed
  have get (i : ℕ) : ∃ row : List Bool,∀ f,fs[i]?=some f →
      row.length=countPayloadBits σ P.length T.length i (counts i) ∧ meaning i f row ∧
      HeaderImage c base (trainedPayloadStart σ P.length T.length B i) row:=by
    cases el : fs[i]? with
    | none => exact ⟨[],by intro f eq;cases eq⟩
    | some f =>
      obtain ⟨row,size,rel,body⟩:=(bank i f el).payload
      refine ⟨row,?_⟩
      intro g eq
      obtain rfl:=Option.some.inj eq
      exact ⟨size,rel,body⟩
  choose row spec using get
  have sel (i : ℕ) (valid : i< h) : ∃ f,fs[i]?=some f:=by
    have lt : i< fs.length:=len ▸ valid
    exact ⟨fs[i],List.getElem?_eq_getElem lt⟩
  have sizes (i : ℕ) (hi : i< h) : (row i).length=countPayloadBits σ P.length T.length i (counts i):=by
    obtain ⟨f,hf⟩:=sel i hi
    exact (spec i f hf).1
  have join (i : ℕ) (hi : i≤ h) : HeaderImage c base 0 (countRecordHeap i counts row):=by
    induction i with
    | zero => intro u hu;cases hu
    | succ i ih =>
      have valid : i< h:=by omega
      obtain ⟨f,hf⟩:=sel i valid
      rw [count_record_heap_snoc,header_image_append_iff]
      refine ⟨ih (by omega),?_⟩
      rw [Nat.zero_add,count_record_heap_length σ P.length T.length i counts row (fun u hu=> sizes u (hu.trans valid)),
        header_image_append_iff]
      exact ⟨(bank i f hf).header,(spec i f hf).2.2⟩
  exact ⟨row,⟨sizes,join h le_rfl,empty⟩,fun i f hf=>⟨(bank i f hf).width,(spec i f hf).2.1⟩⟩

theorem pattern_packed_layout {S : Type} (k : ℕ) : ∃ W : ℕ,∀ {σ w : ℕ} (P T : List (Fin σ))
    (seed : Seeds σ P.length),1≤ P.length → P.length≤ T.length → 3≤ T.length → σ≤ T.length^k →
    W*ell T.length≤ w → ∀ h,h≤ topIndex (seededBuild P T seed) →
    let B:=seededBuild P T seed
    let counts:=trainedCounts B
    let widths:=fun i=>(lvl B i).w
    let base:=promotionHeapBase w σ P.length
    widths 0=1 ∧ 2<2^w ∧ 2*h<2^w ∧
      ∀ meaning : ℕ→FlatStage LeafItem S→List Bool→Prop,TextBankLayout σ P.length T.length base h w
        counts widths (PatternPackedRows P T seed h meaning):=by
  obtain ⟨W,fit⟩:=trained_text_bank_layout (S:=S) k
  refine ⟨W,?_⟩
  intro σ w P T seed hm mn hn alphabet wide h live B counts widths base
  obtain ⟨first,big,height,shape⟩:=fit P T seed hm mn hn alphabet wide h live
  refine ⟨first,big,height,?_⟩
  intro meaning
  let lay:=shape meaning
  refine ⟨?_,fun ls f fs c bank=> lay.header ls f fs c bank.1,
    fun ls f fs c bank=> lay.width ls f fs c bank.1,lay.widthNext,lay.countFit,lay.widthFit,lay.bitFit,lay.arenaFit⟩
  intro fs a b bank eq
  refine ⟨lay.same bank.1 eq,?_⟩
  intro u hu
  change readBit b base u=false
  rw [readBit,eq _ (Nat.le_add_right ..)]
  exact bank.2 u hu

end ExactPatternStream.ImplementationProof
end

/- Stage.PatternPassPublicScan -/
section
namespace ExactPatternStream.ImplementationProof
open DynBrooks MachineProof PackedRAM CounterProof SoundProof OnlineReport

set_option maxRecDepth 6500
set_option maxHeartbeats 1600000

theorem public_pattern_raw_word {σ : ℕ} (P T : List (Fin σ)) (j : ℕ) (live : j< P.length) :
    (streamWords P T).getD j 0=P[j].val+1:=by
  simp only [streamWords,List.getD_eq_getElem?_getD,List.getElem?_map,List.getElem?_append_left live,
    List.getElem?_eq_getElem live,Option.map_some,Option.getD_some]

end ExactPatternStream.ImplementationProof
end

/- Stage.PatternScanBetween -/
section
namespace ExactPatternStream.ImplementationProof
open DynBrooks MachineProof PackedRAM CounterProof SoundProof OnlineReport

set_option maxRecDepth 5500
set_option maxHeartbeats 1100000

theorem pattern_scan_run_between {S : Type} {σ w j e : ℕ} {P T : List (Fin σ)} {seed : Seeds σ P.length}
    {Q : Program} {row : ℕ→Program} (site : PatternSweepAt Q e row) (ω : Tape w)
    (c : Config w) (pc : c.pc=e) (x : Fin σ) (unit : c.mem 8=1) (raw : c.mem 0=BitVec.ofNat w x.val)
    (payload : ℕ→List Bool) (initial : ℕ→ℕ) (data : PatternPassStorage P T seed j c payload initial)
    (pos : 0< j) (room : levelBits σ P.length j≤ w) (fits : 2*j<2^w)
    (fs : List (FlatStage LeafItem S)) (height : fs.length=j)
    (counts widths : ℕ→ℕ) (first : widths 0=1) (bank : ℕ→TextBank S w) (arena : Finset ℕ)
    (low : Finset.range 390⊆arena) (image : bank 0 fs c.mem)
    (layout : ∀ cut,TextBankLayout σ P.length T.length (promotionHeapBase w σ P.length) j w counts widths (bank cut))
    (stopEarly : ∀ ls f rest tot mem,TextVisit ((2^w-1)/2) fs (.raw x.val) ls (f::rest) none tot →
      bank ls.length (ls++f::rest) mem → bank j (ls++f::rest) mem)
    (evaluator : ∀ ls f rest a tot, TextVisit ((2^w-1)/2) fs (.raw x.val) ls (f::rest) (some a) tot →
      let p:=patternScanEntry e+82
      TextRowEvaluatorBetween Q ω σ P.length T.length (promotionHeapBase w σ P.length) j ((2^w-1)/2) p (p+(row p).length)
        counts widths (bank ls.length) (bank (ls.length+1)) arena ls f rest a tot) :
    let pkt:=textPacket ((2^w-1)/2) fs (some (.raw x.val)) 0
    ∃ z,Reach Q ω c z ∧ z.pc=patternScanReceiver e row ∧ bank j pkt.1 z.mem ∧
      (z.mem 230).toNat=pkt.2.1 ∧ TextCarry σ P.length j pkt.2.2 z.mem ∧
      z.input=c.input ∧ z.output=c.output ∧ z.coinPos=c.coinPos ∧ z.written⊆c.written∪arena ∧
      ∀ i, patternSavedField i ∨ 160≤ i ∧ i < 230 ∨ 257≤ i ∧ i < 368 ∨ 390≤ i ∧ i < 408 ∨
        456≤ i ∧ i < promotionHeapBase w σ P.length → z.mem i=c.mem i := by
  intro pkt
  let base:=promotionHeapBase w σ P.length
  have baseHigh : 512≤ base:=(Nat.le_add_right _ _).trans (Nat.le_succ _)
  let a:=run Q ω c patternScanSave.length
  obtain ⟨pa,ma,ai,ao,ac,aw⟩:=reg_circuit Q ω patternScanSave c (pc ▸ site.save)
  change a.mem=regEval patternScanSave c.mem at ma
  have af (i : ℕ) (h : i < 368 ∨ 390≤ i) : a.mem i=c.mem i:=by rw [ma];exact regEval_preserves _ _ _ (pattern_save_outside i h)
  have saved (i : ℕ) (hi : patternSavedField i) : a.mem (patternSavedSlot i)=c.mem i:=by rw [ma];exact pattern_save_image _ i hi
  have store:=data.frame_exact (fun r hr=> af r (by omega))
  have pa' : a.pc=e+patternScanSave.length:=pa.trans (congrArg (·+patternScanSave.length) pc)
  let b:=run Q ω a patternScanSetup.length
  obtain ⟨pb,mb,bi,bo,bc,bw⟩:=reg_circuit Q ω patternScanSetup a (pa' ▸ site.setup)
  change b.mem=regEval patternScanSetup a.mem at mb
  have bf (i : ℕ) (h : i < 230 ∨ 256< i) : b.mem i=a.mem i:=by rw [mb];exact regEval_preserves _ _ _ (pattern_setup_outside i h)
  have sc:=pattern_scan_values store pos room x ((af 0 (by decide)).trans raw) ((af 8 (by decide)).trans unit)
  change TextScanConstants _ _ _ _ _ (regEval patternScanSetup a.mem) ∧ _ at sc
  rw [←mb] at sc
  obtain ⟨constant,cursor,carry,amount,cutoff⟩:=sc
  have live : ForwardLive σ P.length T.length base j ((2^w-1)/2) counts widths 0 (some (.raw x.val)) 0 b:=
    ⟨constant,by simpa only [first,startBit,Finset.range_zero,Finset.sum_empty] using cursor,carry,amount,cutoff⟩
  have atB : b.pc=patternScanEntry e:=pb.trans (congrArg (·+patternScanSetup.length) pa')
  have imageB : bank 0 fs b.mem:=(layout 0).same image (fun i hi=>(bf i (by change base≤ i at hi;omega)).trans (af i (by change base≤ i at hi;omega)))
  obtain ⟨d,bd,pd,id,amt,child,_,frame⟩:=text_forward_run_between site.scan ω counts widths bank arena
    ((Finset.range_mono (by decide : 257≤390)).trans low) layout (TextVisit ((2^w-1)/2) fs (.raw x.val))
    (fun _ _ _ _ _ h=> h.next) stopEarly evaluator (by change 289≤ base;omega) (by omega) fits [] fs (some (.raw x.val)) 0
    (Nat.zero_le _) b atB (by simpa using height) live imageB .start
  let z:=run Q ω d patternScanRestore.length
  obtain ⟨pz,mz,zi,zo,zc,zw⟩:=reg_circuit Q ω patternScanRestore d (pd ▸ site.restore)
  change z.mem=regEval patternScanRestore d.mem at mz
  have zf (i : ℕ) (hi : ¬patternSavedField i) : z.mem i=d.mem i:=by rw [mz];exact regEval_preserves _ _ _ (pattern_restore_outside i hi)
  have reaches : Reach Q ω c z:=(Reach.trans (⟨_,rfl⟩:Reach Q ω c a) (⟨_,rfl⟩:Reach Q ω a b)).trans (bd.trans ⟨_,rfl⟩)
  have charge (s : List Assignment) (small : ∀ i,390≤ i → i∉regCells s) : regCells s⊆arena:=by
    intro i hi;apply low;rw [Finset.mem_range];by_contra! h;exact small i h hi
  have ca : a.written⊆c.written∪arena:=by rw [show a.written=_ from aw];exact Finset.union_subset_union_right (charge _ (fun i hi=> pattern_save_outside i (Or.inr hi)))
  have cb : b.written⊆c.written∪arena:=by rw [show b.written=_ from bw];exact Finset.union_subset ca ((charge _ (fun i hi=> pattern_setup_outside i (by omega))).trans Finset.subset_union_right)
  have cd : d.written⊆c.written∪arena:=frame.space.trans (Finset.union_subset cb Finset.subset_union_right)
  have cz : z.written⊆c.written∪arena:=by rw [show z.written=_ from zw];exact Finset.union_subset cd ((charge _ (fun i hi=> pattern_restore_outside i (by unfold patternSavedField;omega))).trans Finset.subset_union_right)
  refine ⟨z,reaches,pz.trans (congrArg (·+patternScanRestore.length) pd),(layout j).same id (fun i hi=> zf i (by change base≤ i at hi;unfold patternSavedField;omega)),
    (congrArg BitVec.toNat (zf 230 (by unfold patternSavedField;decide))).trans amt,⟨(congrArg BitVec.msb (zf 234 (by unfold patternSavedField;decide))).trans child.flag,
      fun y hy=>(zf 242 (by unfold patternSavedField;decide)).trans (child.value y hy),fun y hy=>(zf 243 (by unfold patternSavedField;decide)).trans (child.alpha y hy),child.legal⟩,
    zi.trans (frame.input.trans (bi.trans ai)),zo.trans (frame.output.trans (bo.trans ao)),
    zc.trans (frame.coins.trans (bc.trans ac)),cz,?_⟩
  intro i hi
  rcases hi with h|h
  · have pr:=pattern_saved_protected i base h
    rw [mz,pattern_restore_image _ i h,frame.caller _ pr.1,bf _ (by omega)]
    exact saved i h
  · exact (zf i (by unfold patternSavedField;omega)).trans ((frame.caller i (by unfold textProtected;omega)).trans ((bf i (by omega)).trans (af i (by omega))))

end ExactPatternStream.ImplementationProof
end

/- Stage.PatternPublicScanBetween -/
section
namespace ExactPatternStream.ImplementationProof
open DynBrooks MachineProof PackedRAM CounterProof SoundProof OnlineReport

set_option maxRecDepth 6500
set_option maxHeartbeats 1600000

theorem public_pattern_scan_from_read_between (k : ℕ) : ∃ C : ℕ,∀ {σ w e j h p : ℕ} {Q : Program}
    (P T : List (Fin σ)) (seed : Seeds σ P.length) (hm : 1≤ P.length) (mn : P.length≤ T.length) (twice : T.length≤2*P.length)
    (hn : 3≤ T.length) (alpha : σ≤ T.length^k) (wide : C*ell T.length≤ w)
    (atWord : j< P.length) (pos : 0< h) (live : h≤ topIndex (seededBuild P T seed)) (row : ℕ→Program)
    (read : ∀ i< trainingInputCode.length,Q[e+i]?=trainingInputCode[i]?)
    (site : PatternSweepAt Q (e+2) row) (ω : ℕ→BitVec w) (c : Config w) (pc : c.pc=e)
    (fs : PatternBank LaneMemory) (height : fs.length=h) (q : Probe) (d : ℕ×ZMod p) (active : q.locked=false)
    (payload : ℕ→List Bool) (initial : ℕ→ℕ) (before after : TextRowMeaning LaneMemory),
    let m:=P.length
    let n:=T.length
    let B:=seededBuild P T seed
    let widths:=fun i=>(lvl B i).w
    let counts:=trainedCounts B
    let bank:=fun cut=> PatternPackedRows P T seed h (mixedTextMeaning before after cut) (w:=w)
    let arena:=trainedParentArena w σ m n B h
    let x:=P[j]
    let pkt:=textPacket ((2^w-1)/2) fs (some (.raw x.val)) 0
    let f:=feed c [(streamWords P T).getD j 0]
    let enc:=packedLabelWord w σ m h
    PatternPassStorage P T seed h c payload initial → TrainingSinkRep enc (q,d,false) c →
    c.mem 8=1 → c.written⊆arena →
    (∀ i f,fs[i]?=some f → padWidth f.item=widths i ∧ before i f (payload i)) →
    (∀ ls stage rest tot,TextVisit ((2^w-1)/2) fs (.raw x.val) ls (stage::rest) none tot →
      ∀ i f,(ls++stage::rest)[i]?=some f → ls.length ≤ i → ∀ bits,before i f bits → after i f bits) →
    (∀ ls stage rest a tot,TextVisit ((2^w-1)/2) fs (.raw x.val) ls (stage::rest) (some a) tot →
      let pcRow:=patternScanEntry (e+2)+82
      TextRowEvaluatorBetween Q ω σ m n (promotionHeapBase w σ m) h ((2^w-1)/2) pcRow (pcRow+(row pcRow).length)
        counts widths (bank ls.length) (bank (ls.length+1)) arena ls stage rest a tot) →
    ∃ t,let z:=run Q ω f t
      z.pc=patternScanReceiver (e+2) row ∧ z.input=[] ∧ z.output=c.output ∧ z.coinPos=c.coinPos ∧
      TrainingSinkRep enc (q,d,false) z ∧ (z.mem 230).toNat=pkt.2.1 ∧ TextCarry σ m h pkt.2.2 z.mem ∧
      (z.mem 18).toNat=x.val+1 ∧
      (∃ new,PatternPassStorage P T seed h z new initial ∧
        ∀ i st,pkt.1[i]?=some st → padWidth st.item=widths i ∧ after i st (new i)) ∧
      (∀ r,r=8 ∨ r=13 ∨ r=14 ∨ r=15 ∨ r=16 ∨ r=17 ∨ r=32 ∨ r=170 ∨ r=172 → z.mem r=c.mem r) ∧
      ∀ v≤ t,(run Q ω f v).written⊆arena:=by
  obtain ⟨W,layout⟩:=pattern_packed_layout (S:=LaneMemory) k
  let C:=max W (2*(64*(k+1)+33))
  refine ⟨C,?_⟩
  intro σ w e j h p Q P T seed hm mn twice hn alpha wide atWord pos live row read site ω c pc fs height q d active payload initial before after m n B widths counts bank arena x pkt f enc data rep unit used fields stopEarly child
  have A : W*ell n≤ w:=(Nat.mul_le_mul_right _ (le_max_left ..)).trans wide
  have D : 2*(64*(k+1)+33)*ell n≤ w:=(Nat.mul_le_mul_right _ (le_max_right ..)).trans wide
  have labelFit : levelBits σ m h≤ w:=(seeded_label_word_fits k n m σ h mn hn twice (lt_of_le_of_lt (Nat.zero_le _) (P[0]'hm).isLt) alpha).trans D
  have symbolFit:=(seeded_input_word_fits k n m σ mn hn alpha x).2.trans_le (Nat.pow_le_pow_right (by decide) D)
  obtain ⟨first,_,bound,build⟩:=layout P T seed hm mn hn alpha A h live
  let sh:=fun cut=> build (mixedTextMeaning before after cut)
  have low : Finset.range 390⊆arena:=(Finset.range_mono (by decide : 390≤512)).trans (Finset.subset_union_left.trans Finset.subset_union_left)
  let b:=run Q ω f 2
  have feedInput : f.input=[x.val+1]:=by change [(streamWords P T).getD j 0]=_;rw [public_pattern_raw_word P T j atWord]
  obtain ⟨bp,be,bo,bc,raw,word,bw,bf⟩:=training_input_read Q ω f (pc ▸ read) x.val [] feedInput unit symbolFit
  change ∀ r,r≠0 → r≠18 → b.mem r=c.mem r at bf
  have storeB : PatternPassStorage P T seed h b payload initial:=data.frame (fun r hr=> bf r (by omega) (by omega))
  have bankB : bank 0 fs b.mem:=by
    simpa only [bank,mixed_text_zero] using pattern_packed_from_store b payload initial storeB fs height before fields
  obtain ⟨z,bz,zp,image,total,carry,ze,zo,zc,zw,zf⟩:=pattern_scan_run_between site ω b
    (bp.trans (congrArg (·+2) pc)) x ((bf 8 (by decide) (by decide)).trans unit) raw payload initial storeB pos labelFit bound
    fs height counts widths first bank arena low bankB sh
    (fun ls f rest tot mem visit image=>⟨packed_mixed_stop image.1 (stopEarly ls f rest tot visit),image.2⟩) child
  have keep (r : ℕ) (small : r<19 ∨ r=32 ∨ r=170 ∨ r=172) : z.mem r=b.mem r:=zf r (by unfold patternSavedField;omega)
  have back (r : ℕ) (small : 0< r ∧ r<18 ∨ r=32 ∨ r=170 ∨ r=172) : z.mem r=c.mem r:=(keep r (by omega)).trans (bf r (by omega) (by omega))
  have top : TrainingSinkRep enc (q,d,false) z:=by
    refine ⟨?_,(congrArg BitVec.toNat (back 4 (by decide))).trans rep.digestLength,
      (congrArg BitVec.toNat (back 5 (by decide))).trans rep.digestValue,(back 10 (by decide)).trans rep.locked⟩
    have model:=rep.probe
    cases q with
    | first => exact model
    | fixed h u t v => simp [Probe.locked] at active
    | counting h u t | symbol h => simpa only [trainingProbeRep,back 6 (by decide),back 3 (by decide),back 1 (by decide),back 2 (by decide)] using model
  obtain ⟨new,heap,rel⟩:=pattern_packed_contents z pkt.1 after ⟨packed_mixed_to_new image.1,image.2⟩
  have next:=PatternHeapContents.restore storeB heap zf
  obtain ⟨t,whole⟩:=Reach.trans (⟨2,rfl⟩:Reach Q ω f b) bz
  have cb : b.written⊆arena:=by
    rw [show b.written=insert 0 (insert 18 c.written) from bw]
    exact Finset.insert_subset (low (by decide)) (Finset.insert_subset (low (by decide)) used)
  refine ⟨t,?_⟩
  dsimp only
  rw [whole]
  exact ⟨zp,ze.trans be,zo.trans bo,zc.trans bc,top,total,carry,(congrArg BitVec.toNat (keep 18 (by decide))).trans word,
    ⟨new,next,rel⟩,fun r hr=> back r (by omega),
    fun v hv=>(run_written_mono Q ω f hv).trans (whole.symm ▸ (zw.trans (Finset.union_subset cb le_rfl)))⟩

end ExactPatternStream.ImplementationProof
end

open ExactPatternStream
open ExactPatternStream.ImplementationProof
open DynBrooks MachineProof PackedRAM CounterProof SoundProof OnlineReport

theorem solution (k : ℕ) : ∃ C : ℕ,∀ {σ w e j h p : ℕ} {Q : Program}
    (P T : List (Fin σ)) (seed : Seeds σ P.length) (hm : 1≤ P.length) (mn : P.length≤ T.length) (twice : T.length≤2*P.length)
    (hn : 3≤ T.length) (alpha : σ≤ T.length^k) (wide : C*ell T.length≤ w)
    (atWord : j< P.length) (pos : 0< h) (live : h≤ topIndex (seededBuild P T seed)) (row : ℕ→Program)
    (read : ∀ i< trainingInputCode.length,Q[e+i]?=trainingInputCode[i]?)
    (site : PatternSweepAt Q (e+2) row) (ω : ℕ→BitVec w) (c : Config w) (pc : c.pc=e)
    (fs : PatternBank LaneMemory) (height : fs.length=h) (q : Probe) (d : ℕ×ZMod p) (active : q.locked=false)
    (payload : ℕ→List Bool) (initial : ℕ→ℕ) (before after : TextRowMeaning LaneMemory),
    let m:=P.length
    let n:=T.length
    let B:=seededBuild P T seed
    let widths:=fun i=>(lvl B i).w
    let counts:=trainedCounts B
    let bank:=fun cut=> PatternPackedRows P T seed h (mixedTextMeaning before after cut) (w:=w)
    let arena:=trainedParentArena w σ m n B h
    let x:=P[j]
    let pkt:=textPacket ((2^w-1)/2) fs (some (.raw x.val)) 0
    let f:=feed c [(streamWords P T).getD j 0]
    let enc:=packedLabelWord w σ m h
    PatternPassStorage P T seed h c payload initial → TrainingSinkRep enc (q,d,false) c →
    c.mem 8=1 → c.written⊆arena →
    (∀ i f,fs[i]?=some f → padWidth f.item=widths i ∧ before i f (payload i)) →
    (∀ ls stage rest tot,TextVisit ((2^w-1)/2) fs (.raw x.val) ls (stage::rest) none tot →
      ∀ i f,(ls++stage::rest)[i]?=some f → ls.length ≤ i → ∀ bits,before i f bits → after i f bits) →
    (∀ ls stage rest a tot,TextVisit ((2^w-1)/2) fs (.raw x.val) ls (stage::rest) (some a) tot →
      let pcRow:=patternScanEntry (e+2)+82
      TextRowEvaluatorBetween Q ω σ m n (promotionHeapBase w σ m) h ((2^w-1)/2) pcRow (pcRow+(row pcRow).length)
        counts widths (bank ls.length) (bank (ls.length+1)) arena ls stage rest a tot) →
    ∃ t,let z:=run Q ω f t
      z.pc=patternScanReceiver (e+2) row ∧ z.input=[] ∧ z.output=c.output ∧ z.coinPos=c.coinPos ∧
      TrainingSinkRep enc (q,d,false) z ∧ (z.mem 230).toNat=pkt.2.1 ∧ TextCarry σ m h pkt.2.2 z.mem ∧
      (z.mem 18).toNat=x.val+1 ∧
      (∃ new,PatternPassStorage P T seed h z new initial ∧
        ∀ i st,pkt.1[i]?=some st → padWidth st.item=widths i ∧ after i st (new i)) ∧
      (∀ r,r=8 ∨ r=13 ∨ r=14 ∨ r=15 ∨ r=16 ∨ r=17 ∨ r=32 ∨ r=170 ∨ r=172 → z.mem r=c.mem r) ∧
      ∀ v≤ t,(run Q ω f v).written⊆arena :=
  @ExactPatternStream.ImplementationProof.public_pattern_scan_from_read_between k
