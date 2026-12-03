-- Prove2me | solution 1 for ExactPatternStream.ImplementationProof.pattern_last_dispatch
-- status  : ACCEPTED   (prove)
-- author  : @cecece
-- created : 2026-12-02T21:38:18.386159+00:00
-- url     : https://prove2.me/submissions/d254fa05-614d-4c2b-af7c-419012c2b0b3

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

theorem run_succ_first (c : Config w) (t : ℕ) :
    run Q ω c (t+1) = run Q ω (step Q ω c) t := Function.iterate_succ_apply _ _ _

theorem run_add (c : Config w) (a b : ℕ) : run Q ω c (a+b) = run Q ω (run Q ω c a) b := by
  rw [Nat.add_comm, run, Function.iterate_add_apply]
  rfl

theorem step_of_completed {c : Config w} (h : IsCompleted Q c) : step Q ω c = c := by
  obtain ⟨⟨a, ha⟩, hin⟩ := h
  simp [step, ha, hin]

theorem run_of_completed {c : Config w} (h : IsCompleted Q c) (t : ℕ) : run Q ω c t = c := by
  induction t with
  | zero => rfl
  | succ t ih => rw [run_succ, ih, step_of_completed Q ω h]

theorem completed_unique (c : Config w) {a b : ℕ}
    (ha : IsCompleted Q (run Q ω c a)) (hb : IsCompleted Q (run Q ω c b)) :
    run Q ω c a = run Q ω c b := by
  have h (u v : ℕ) (hu : IsCompleted Q (run Q ω c u)) (huv : u ≤ v) :
      run Q ω c v = run Q ω c u := by
    obtain ⟨d,rfl⟩ := Nat.exists_eq_add_of_le huv
    rw [run_add, run_of_completed Q ω hu]
  rcases le_total a b with hab | hba
  · exact (h a b ha hab).symm
  · exact h b a hb hba

theorem complete_iff (c d : Config w) :
    complete Q ω c = some d ↔ IsCompleted Q d ∧ ∃ t, run Q ω c t = d := by
  classical
  unfold complete
  split
  · rename_i h
    constructor
    · intro he
      have hd := Option.some.inj he
      exact ⟨hd ▸ Nat.find_spec h, Nat.find h, hd⟩
    · rintro ⟨hd,t,ht⟩
      congr 1
      exact (completed_unique Q ω c (Nat.find_spec h) (ht ▸ hd)).trans ht
  · rename_i h
    constructor
    · intro hnone; contradiction
    · rintro ⟨hd,t,ht⟩
      exact (h ⟨t, ht ▸ hd⟩).elim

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

theorem one_word_cost : ∃ H : ℕ, ∀ n : ℕ, 3≤ n →
    (ell n : ℝ) ≤ H * Real.logb 2 n * Real.logb 2 (Real.logb 2 n) := by
  have h2 : (1:ℝ)<2 := by norm_num
  have h3 : (1:ℝ)< Real.logb 2 3 := by
    rw [← Real.logb_self_eq_one h2]
    apply Real.logb_lt_logb h2 <;> norm_num
  let r := Real.logb 2 (Real.logb 2 3)
  have hr : 0 < r := Real.logb_pos h2 h3
  obtain ⟨H,hH⟩ := exists_nat_ge (2/r)
  refine ⟨H,?_⟩
  intro n hn
  have hlarge : Real.logb 2 3 ≤ Real.logb 2 n :=
    Real.logb_le_logb_of_le h2 (by norm_num) (by exact_mod_cast hn)
  have hlarge' : r ≤ Real.logb 2 (Real.logb 2 n) :=
    Real.logb_le_logb_of_le h2 (by linarith) hlarge
  have hHigh : 2 ≤ (H:ℝ)*r := (div_le_iff₀ hr).mp hH
  have hclog : ell n ≤ Nat.log 2 n + 1 :=
    max_le (by omega) (Nat.clog_le_of_le_pow (Nat.lt_pow_succ_log_self (by decide) n))
  have hcast : (ell n : ℝ) ≤ (Nat.log 2 n : ℝ)+1 := by exact_mod_cast hclog
  have hlog : (Nat.log 2 n : ℝ) ≤ Real.logb 2 n := by simpa using Real.natLog_le_logb n 2
  have hl0 : 0 ≤ Real.logb 2 n := by linarith
  calc
    (ell n:ℝ) ≤ 2*Real.logb 2 n := by linarith
    _ ≤ ((H:ℝ)*r)*Real.logb 2 n := mul_le_mul_of_nonneg_right hHigh hl0
    _ = ((H:ℝ)*Real.logb 2 n)*r := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left hlarge' (mul_nonneg (by positivity) hl0)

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

theorem inline_to_halt {P Q : Program} {b s w : ℕ} (contains : AtBoundary P Q b s)
    (length : Q.length=s+1) (atExit : Q[s]?=some .halt)
    (ω : ℕ → BitVec w) (c d : Config w) (reach : Reach Q ω c d) (exitPC : d.pc=s) :
    ∃ k, run P ω (atBase b c) k=atBase b d ∧
      ∀ j≤ k, run P ω (atBase b c) j=atBase b (run Q ω c j) := by
  obtain ⟨t,atT⟩:=reach
  obtain ⟨k,_,done,trace⟩:=inline_to_boundary contains length.le (.inr atExit) ω c d t atT exitPC
  exact ⟨k,done,trace⟩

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

/- Stage.LabelWordBits -/
section
namespace ExactPatternStream.MachineProof

theorem label_word_read_bit {w : Nat} (bits : List Bool) (fit : bits.length ≤ w)
    (j : Nat) (index : j < bits.length) :
    (((BitVec.ofBoolListBE bits).setWidth w >>> (bits.length-1-j)) &&& 1).toNat =
      (bits.getD j false).toNat := by
  let v := (BitVec.ofBoolListBE bits).setWidth w
  have shift : bits.length-1-j < bits.length := by omega
  have back : bits.length-1-(bits.length-1-j) = j := by omega
  have hw : 0 < w := by omega
  have hwShift : bits.length-1-j < w := Nat.lt_of_lt_of_le shift fit
  have low : v.getLsbD (bits.length-1-j) = bits.getD j false := by
    simp only [v,BitVec.getLsbD_setWidth,BitVec.getLsbD_ofBoolListBE,
      decide_eq_true hwShift,decide_eq_true shift,back,Bool.true_and]
  change ((v >>> (bits.length-1-j)) &&& (1#w)).toNat = _
  rw [BitVec.and_one_eq_setWidth_ofBool_getLsbD,BitVec.toNat_setWidth_of_le hw,
    BitVec.toNat_ofBool,BitVec.getLsbD_ushiftRight]
  simpa only [Nat.add_zero] using congrArg Bool.toNat low

end ExactPatternStream.MachineProof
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

theorem packed_label_shift_mask {w σ m i : ℕ} {x : Label} (legal : Coded σ m i x)
    (fit : levelBits σ m i ≤ w) (j : ℕ) (hj : j < levelBits σ m i) :
    (((packedLabelWord w σ m i x) >>> (levelBits σ m i-1-j)) &&& 1).toNat =
      ((codeLabel σ m i x).getD j false).toNat := by
  simpa only [packedLabelWord,code_width legal] using
    label_word_read_bit (codeLabel σ m i x) ((code_width legal).trans_le fit) j
      (hj.trans_eq (code_width legal).symm)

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

/- Stage.SeedVector -/
section
namespace ExactPatternStream.ImplementationProof
open MainProof

theorem seed_moduli_fit (k n m σ : ℕ) (hmn : m ≤ n) (hn : 3 ≤ n) (hσ : σ ≤ n^k) :
    let w := (64*(k+2)+2)*ell n
    hashPrime (hashB σ m) < 2^w ∧ (residualPrime n m σ : ℕ) < 2^w := by
  dsimp only
  let e := ell n
  have ep : 1≤ e := ell_pos n
  have nle : n≤2^e := (lt_pow_ell n).le
  have pos : 1≤ n := by omega
  have mle : m≤ n^(k+1) := hmn.trans (Nat.le_self_pow (by omega) n)
  have sle : σ≤ n^(k+1) := hσ.trans (Nat.pow_le_pow_right pos (by omega))
  have clog : Nat.clog 2 (m+σ) ≤ 1+e*(k+1) := by
    apply Nat.clog_le_of_le_pow
    calc
      m+σ ≤ 2*n^(k+1) := by omega
      _ ≤ 2*(2^e)^(k+1) := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left nle _)
      _ = _ := by rw [pow_add 2 1 (e*(k+1)),pow_one,pow_mul]
  have large : bigL σ m ≤ 8*(1+e*(k+1)) := Nat.mul_le_mul_left _ clog
  have logSelf : Nat.clog 2 (bigL σ m) ≤ bigL σ m :=
    Nat.clog_le_of_le_pow (Nat.lt_two_pow_self.le)
  have qle : hashQ (hashB σ m) ≤ 8*bigL σ m := by unfold hashQ hashB; omega
  let X := 2^(hashQ (hashB σ m)-1)
  obtain ⟨r,hr,hlo,hhi⟩:=Nat.exists_prime_lt_and_le_two_mul X (by dsimp [X]; positivity)
  have hash : hashPrime (hashB σ m) ≤ 2^(hashQ (hashB σ m)+1) := calc
    _ ≤ r := Nat.find_min' _ ⟨hlo.le,hr⟩
    _ ≤ 2*X := hhi
    _ ≤ _ := by rw [pow_succ']; exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by decide) (Nat.sub_le _ _))
  have res : (residualPrime n m σ : ℕ) ≤ 2^(4*bigL σ m+1) := by
    simpa [residualPrime,pow_succ'] using (firstPrimeAbove_spec (x:=2^(4*bigL σ m)) (by positivity)).2.2
  have cap : 8*bigL σ m+1 < (64*(k+2)+2)*e := by nlinarith
  dsimp [e] at cap
  exact ⟨hash.trans_lt (Nat.pow_lt_pow_right (by decide) (by omega)),
    res.trans_lt (Nat.pow_lt_pow_right (by decide) (by omega))⟩

end ExactPatternStream.ImplementationProof
end

/- Stage.SeedRow -/
section
namespace ExactPatternStream.ImplementationProof.SeedRow

theorem word_groups (p q w k : ℕ) (positive : 0< q) (width : 2*q≤ w) (primeSize : p≤2^q) :
    let g:=w/(2*q)
    0< g ∧ 2*g<2^w ∧ (p*p)^g≤2^w ∧ (k/g+1)*w≤4*q*k+w := by
  let g:=w/(2*q)
  have q2 : 0<2*q := by omega
  have gp : 1≤ g := (Nat.le_div_iff_mul_le q2).mpr (by simpa using width)
  have limit : g*(2*q)≤ w := Nat.div_mul_le_self _ _
  have bound : w≤(4*q)*g := calc
    _ = w%(2*q)+(2*q)*g := (Nat.mod_add_div _ _).symm
    _ ≤ 2*q+(2*q)*g := Nat.add_le_add_right (Nat.mod_lt _ q2).le _
    _ ≤ _ := by nlinarith [Nat.mul_le_mul_left (2*q) gp]
  have two : 2*g≤ w := by nlinarith [Nat.mul_le_mul_left (2*g) (show 1≤ q from positive)]
  refine ⟨gp,two.trans_lt Nat.lt_two_pow_self,?_,?_⟩
  · calc
      (p*p)^g ≤ ((2^q)*(2^q))^g := Nat.pow_le_pow_left (Nat.mul_le_mul primeSize primeSize) _
      _ = (2:ℕ)^((q+q)*g) := by rw [←pow_add,←pow_mul]
      _ ≤ _ := Nat.pow_le_pow_right (by decide) (by nlinarith)
  · change (k/g+1)*w≤ _
    rw [Nat.add_mul,one_mul]
    apply Nat.add_le_add_right
    calc
      k/g*w ≤ k/g*((4*q)*g) := Nat.mul_le_mul_left _ bound
      _ = (4*q)*(k/g*g) := by ring
      _ ≤ _ := Nat.mul_le_mul_left _ (Nat.div_mul_le_self _ _)

end ExactPatternStream.ImplementationProof.SeedRow
end

/- Stage.SplitPackedCharge -/
section
namespace ExactPatternStream.PackedRAM
open DynBrooks

theorem packed_area_card (base bits w : ℕ) :
    (packedArea base bits w).card = (bits+w-1)/w := by
  rw [packedArea,Finset.card_image_of_injective _ (fun _ _ h => Nat.add_left_cancel h),Finset.card_range]

theorem split_packed_charge {w registers seedBase seeds recordsBase records : ℕ}
    {c : Config w}
    (written : c.written ⊆ (Finset.range registers ∪ packedArea seedBase seeds w) ∪
      packedArea recordsBase records w) :
    spaceBits w c ≤ seeds+records+(registers+2)*w := by
  have card := Finset.card_le_card written
  have totals : c.written.card ≤ registers+(seeds+w-1)/w+(records+w-1)/w := by
    refine card.trans ((Finset.card_union_le _ _).trans ?_)
    rw [packed_area_card]
    apply Nat.add_le_add_right
    simpa [packed_area_card] using Finset.card_union_le (Finset.range registers) (packedArea seedBase seeds w)
  have weighted := Nat.mul_le_mul_left w totals
  rw [Nat.mul_add,Nat.mul_add] at weighted
  have seedProduct : w*((seeds+w-1)/w) ≤ seeds+w-1 := by
    simpa only [Nat.mul_comm] using Nat.div_mul_le_self (seeds+w-1) w
  have recordProduct : w*((records+w-1)/w) ≤ records+w-1 := by
    simpa only [Nat.mul_comm] using Nat.div_mul_le_self (records+w-1) w
  have seedBits : w*((seeds+w-1)/w) ≤ seeds+w :=
    seedProduct.trans (Nat.sub_le ..)
  have recordBits : w*((records+w-1)/w) ≤ records+w :=
    recordProduct.trans (Nat.sub_le ..)
  change w*c.written.card ≤ _
  rw [Nat.add_mul,Nat.mul_comm registers w,Nat.two_mul]
  omega

end ExactPatternStream.PackedRAM
end

/- Stage.PackedArena -/
section
namespace ExactPatternStream.PackedRAM
open DynBrooks

theorem packed_area_interval {base bits w a : ℕ} :
    a∈packedArea base bits w ↔ base≤ a ∧ a< base+(bits+w-1)/w := by
  constructor
  · intro mem
    obtain ⟨j,hj,rfl⟩ := Finset.mem_image.mp mem
    have pos := Finset.mem_range.mp hj
    omega
  · intro h
    apply Finset.mem_image.mpr
    refine ⟨a-base,Finset.mem_range.mpr (by omega),?_⟩
    omega

theorem record_guard_write {base bits w offset : ℕ} (pos : 0< w) (within : offset≤ bits) :
    base+offset/w ∈ guardedRecordArea base bits w ∧
    base+offset/w+1 ∈ guardedRecordArea base bits w := by
  have cmp : offset/w ≤ (bits+w-1)/w := Nat.div_le_div_right (by omega)
  have words : (bits+2*w+w-1)/w = (bits+w-1)/w+2 := by
    rw [show bits+2*w+w-1=(bits+w-1)+2*w by omega,Nat.add_mul_div_right _ _ pos]
  have first : base ≤ base+offset/w := Nat.le_add_right _ _
  constructor
  · exact packed_area_interval.mpr ⟨first,by rw [words]; omega⟩
  · exact packed_area_interval.mpr ⟨first.trans (Nat.le_succ _),by rw [words]; omega⟩

theorem guarded_arena_charge {w registers seedBase seeds recBase recBits : ℕ} {c : Config w}
    (written : c.written ⊆ (Finset.range registers ∪ packedArea seedBase seeds w) ∪
      guardedRecordArea recBase recBits w) :
    spaceBits w c ≤ seeds+recBits+(registers+4)*w := by
  have charge := split_packed_charge written
  calc
    _ ≤ seeds+(recBits+2*w)+(registers+2)*w := charge
    _ = _ := by ring

end ExactPatternStream.PackedRAM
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

theorem count_record_heap_writeback {w : ℕ} (c d : Config w) (base σ m n height : ℕ)
    (counts : ℕ→ℕ) (payload : ℕ→List Bool)
    (sizes : ∀ i< height,(payload i).length=countPayloadBits σ m n i (counts i))
    (old : HeaderImage c base 0 (countRecordHeap height counts payload))
    (target : ℕ) (valid : target< height) (replacement : List Bool)
    (fit : replacement.length=(payload target).length)
    (atTarget : HeaderImage d base
      (startBit (countRecordBits σ m n counts) target+(countHeader (counts target)).length) replacement)
    (unchanged : ∀ i : ℕ,
      let start := startBit (countRecordBits σ m n counts) target+(countHeader (counts target)).length
      i < start ∨ start+replacement.length ≤ i → readBit d.mem base i=readBit c.mem base i) :
    HeaderImage d base 0 (countRecordHeap height counts (Function.update payload target replacement)) := by
  let rows := (List.range height).map (fun i => (counts i,payload i))
  let pre := recordHeap (rows.take target)
  let post := recordHeap (rows.drop (target+1))
  let before := pre++countHeader (counts target)
  have lengthRows : rows.length=height := by simp [rows]
  obtain ⟨preLen,previous⟩ := count_record_heap_decompose σ m n height counts payload sizes target valid
  have first : before.length =
      startBit (countRecordBits σ m n counts) target+(countHeader (counts target)).length := by
    simp only [before,List.length_append]
    exact congrArg (·+(countHeader (counts target)).length) preLen
  have oldShape : countRecordHeap height counts payload=before++((payload target)++post) := by
    simpa only [before,List.append_assoc] using previous
  have nextRows : (List.range height).map (fun i => (counts i,Function.update payload target replacement i)) =
      rows.set target (counts target,replacement) := by
    apply List.ext_getElem
    · simp [lengthRows]
    · intro i h _
      by_cases same : i=target
      · subst i
        simp [Function.update,rows]
      · simp [Function.update_of_ne same,rows,List.getElem_set_ne (Ne.symm same)]
  have newShape : countRecordHeap height counts (Function.update payload target replacement)=
      before++(replacement++post) := by
    unfold countRecordHeap
    rw [nextRows,List.set_eq_take_append_cons_drop,if_pos (by rwa [lengthRows]),record_heap_append]
    change pre++(countHeader (counts target)++(replacement++post))=_
    simp only [before,List.append_assoc]
  rw [newShape]
  have old' : HeaderImage c base 0 (before++(payload target++post)) := oldShape ▸ old
  have new' : HeaderImage d base before.length replacement := by rw [first]; exact atTarget
  intro i hi
  have length : (before++(replacement++post)).length=(before++(payload target++post)).length := by
    simp only [List.length_append,fit]
  have reads (o : i< before.length ∨ before.length+replacement.length ≤ i) :
      readBit d.mem base (0+i)=(before++(payload target++post))[i]?.getD false := by
    rw [Nat.zero_add,unchanged i (by rwa [←first])]
    simpa only [Nat.zero_add] using old' i (length ▸ hi)
  by_cases prec : i< before.length
  · rw [reads (.inl prec),List.getElem?_append_left prec,List.getElem?_append_left prec]
  · have start : before.length ≤ i := by omega
    rw [List.getElem?_append_right start]
    by_cases inside : i< before.length+replacement.length
    · have hi' : i-before.length< replacement.length := by omega
      rw [List.getElem?_append_left hi']
      have atBit := new' (i-before.length) hi'
      simpa only [Nat.add_sub_of_le start,Nat.zero_add] using atBit
    · rw [reads (.inr (by omega)),List.getElem?_append_right start,
        List.getElem?_append_right (by omega : (payload target).length ≤ i-before.length),
        List.getElem?_append_right (by omega : replacement.length ≤ i-before.length),fit]

end ExactPatternStream.PackedRAM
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

/- Stage.OnlineReportHash -/
section
namespace ExactPatternStream.OnlineReport

private theorem lemma92OnlineReportHash_sum_range_list {R : Type*} [AddCommMonoid R] (f : ℕ → R) (n : ℕ) :
    ((List.range n).map f).sum = ∑ i ∈ Finset.range n, f i := by
  induction n with
  | zero => simp
  | succ n ih => simp [List.range_succ, Finset.sum_range_succ, ih]

theorem fingerprint_append_one {p : ℕ} (a : ZMod p) (X : List Leaf) (x : Leaf) :
    fR a (X ++ [x]) = ((fR a X).1 + 1, (fR a X).2 * a + fpEnc p x) := by
  apply Prod.ext
  · simp [fR]
  · simp only [fR, List.length_append, List.length_cons, List.length_nil, Nat.zero_add,
      lemma92OnlineReportHash_sum_range_list, Finset.sum_range_succ, Finset.sum_mul]
    congr 1
    · apply Finset.sum_congr rfl
      intro i hi
      have h := Finset.mem_range.mp hi
      have e : X.length - i = (X.length - 1 - i) + 1 := by omega
      simp only [List.getD_eq_getElem?_getD,List.getElem?_append_left h,Nat.add_sub_cancel,e,pow_succ,mul_assoc]
    · simp [List.getD_eq_getElem?_getD]

theorem fingerprint_append_padding {p : ℕ} (a : ZMod p) (X : List Leaf) (n : ℕ) :
    fR a (X ++ List.replicate n .hash) = ((fR a X).1+n,(fR a X).2*a^n) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [List.replicate_succ',←List.append_assoc,fingerprint_append_one,ih]
    simp [fpEnc,pow_succ,mul_assoc,Nat.add_assoc]

theorem appendItem_correct {p : ℕ} (a : ZMod p) (X : List Leaf) (item : LeafItem) :
    appendItem a (fR a X) item = fR a (X++item.expand) := by
  cases item with
  | one x => exact (fingerprint_append_one a X x).symm
  | padding n => exact (fingerprint_append_padding a X n).symm

theorem pattern_register {p : ℕ} (a : ZMod p) (events : List (Option LeafItem)) (X : List Leaf) :
    events.foldl (patternStep a) (fR a X) = fR a (events.foldl suffixStep X) := by
  induction events generalizing X with
  | nil => rfl
  | cons event rest ih =>
    cases event with
    | none => simpa [patternStep,suffixStep,show fR a []=(0,0) from rfl] using ih []
    | some item => simp [patternStep,suffixStep,appendItem_correct,ih]

end ExactPatternStream.OnlineReport
end

/- Stage.CompletenessEnds -/
section
namespace ExactPatternStream.CompletenessProof
open ExactPatternStream ResidualProof

theorem top_cons (a : Level) (B : List Level) (h : B ≠ []) :
    lvl (a::B) (topIndex (a::B))=lvl B (topIndex B) := by
  cases B with
  | nil => contradiction
  | cons b bs => simp [lvl,topIndex,List.getD]

private theorem lemma92CompletenessEnds_stops_aux (F : GroupHash) (fuel i w : ℕ) (P : List ParseTree)
    (AP : List Bool) (T : List ParseTree) (AT : List Bool) (RP RT sP sT : List ParseTree)
    (hf : P.length ≤ fuel) : lemma92CompletenessEnds_Stops (buildFrom F fuel i w P AP T AT RP RT sP sT) := by
  induction fuel generalizing i w P AP T AT RP RT sP sT with
  | zero =>
    have hP : P=[] := List.length_eq_zero_iff.mp (by omega)
    subst P; rfl
  | succ f ih =>
    rw [buildFrom]
    dsimp only
    split_ifs with h₁ h₂
    · simpa [lemma92CompletenessEnds_Stops,topIndex,lvl,lastLevel,Level.mi,labels,List.getD] using
        (show 0=P.length-1 by simp only [labels,List.length_map] at h₁; omega)
    · simpa [lemma92CompletenessEnds_Stops,topIndex,lvl,lastLevel,Level.mi,List.getD,labels] using h₂
    · unfold lemma92CompletenessEnds_Stops
      rw [top_cons _ _ (by apply buildFrom_ne_nil)]
      apply ih
      obtain ⟨hc,hspan,huv⟩ := trigger_parameters (labels P) h₁ h₂
      have h := parent_length F i w _ (runLength (labels P) ((labels P).getD 1 default)) _ P AP huv
      simp only [labels,List.length_map] at hspan
      by_contra! hh
      have ht := Nat.mul_le_mul (by omega : 3≤ runLength (labels P) ((labels P).getD 1 default)+2) hh
      omega

theorem terminal_run (F : GroupHash) (P T : List ℕ) :
    let B := build F P T
    (lvl B (topIndex B)).c=(lvl B (topIndex B)).mi := by
  apply lemma92CompletenessEnds_stops_aux
  simp

end ExactPatternStream.CompletenessProof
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

/- Stage.OnlineReportRun -/
section
namespace ExactPatternStream.OnlineReport
open ImplementationProof CompletenessProof

private theorem lemma92OnlineReportRun_run_prefix (s : List Label) (u : Label) :
    s.take ((s.takeWhile (·=u)).length)=List.replicate ((s.takeWhile (·=u)).length) u := by
  induction s with
  | nil => rfl
  | cons a s ih =>
    by_cases e : a=u
    · subst a; simp [List.replicate_succ,ih]
    · simp [e]

private theorem lemma92OnlineReportRun_all_runs (F : GroupHash) (fuel i w : ℕ) (P : List ParseTree) (A : List Bool)
    (T : List ParseTree) (C : List Bool) (RP RT sP sT : List ParseTree) :
    ∀ L ∈ buildFrom F fuel i w P A T C RP RT sP sT, lemma92OnlineReportRun_PrefixRun L := by
  have run : let s:=labels P; let u:=s.getD 1 default; let c:=runLength s u
      slice s 1 (c+1)=List.replicate c u := by
    dsimp [slice,runLength]
    apply lemma92OnlineReportRun_run_prefix
  induction fuel generalizing i w P A T C RP RT sP sT with
  | zero =>
    intro L h; rcases List.mem_singleton.mp h with rfl
    simp [lemma92OnlineReportRun_PrefixRun,lastLevel,slice]
  | succ fuel ih =>
    rw [buildFrom]; dsimp only
    split_ifs with h₁ h₂
    · intro L h; rcases List.mem_singleton.mp h with rfl
      simp [lemma92OnlineReportRun_PrefixRun,lastLevel,slice]
    · intro L h; rcases List.mem_singleton.mp h with rfl
      exact run
    · intro L h
      rcases List.mem_cons.mp h with rfl|mem
      · exact run
      · apply ih _ _ _ _ _ _ _ _ _ _ _ L mem
        dsimp [slice,runLength]
        apply lemma92OnlineReportRun_run_prefix

theorem top_run_word (F : GroupHash) (P T : List ℕ) :
    let B:=build F P T; let L:=lvl B (topIndex B)
    slice (labels L.P) 1 (L.c+1)=List.replicate L.c (terminalSymbol L) := by
  let B:=build F P T
  have ne : B≠[] := by apply ResidualProof.buildFrom_ne_nil
  have fit : topIndex B < B.length := by
    have := List.length_pos_iff.mpr ne; unfold topIndex; omega
  have mem : lvl B (topIndex B)∈B := by
    simpa [lvl,List.getD_eq_getElem?_getD,List.getElem?_eq_getElem fit] using List.getElem_mem fit
  exact lemma92OnlineReportRun_all_runs F _ _ _ _ _ _ _ _ _ _ _ _ mem

end ExactPatternStream.OnlineReport
end

/- Stage.OnlineReport -/
section
namespace ExactPatternStream.OnlineReport
open CompletenessProof ImplementationProof

theorem pattern_after_reset {p : ℕ} (a : ZMod p) (L : Level) (events : List (Option LeafItem))
    (spells : events.foldl suffixStep []=L.Res) :
    events.foldl (patternStep a) (0,0) = fR a L.Res := by
  simpa [spells,show fR a []=(0,0) from rfl] using pattern_register a events []

end ExactPatternStream.OnlineReport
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

private theorem lemma92OnlineReportTrace_suffix_items (xs : List LeafItem) (pre : List Leaf) :
    (xs.map some).foldl suffixStep pre=pre++xs.flatMap LeafItem.expand := by
  induction xs generalizing pre with
  | nil => simp
  | cons x xs ih => simp [suffixStep,ih,List.append_assoc]

theorem patternEvents_correct {p : ℕ} (a : ZMod p) (L : Level) :
    (patternEvents L).foldl (patternStep a) (0,0)=fR a L.Res := by
  apply pattern_after_reset
  have reset (ts : List ParseTree) :
      (ts.flatMap (fun t => (nodeItems t).map some ++ [none])).foldl suffixStep []=[] := by
    induction ts with
    | nil => rfl
    | cons t ts ih => simp [suffixStep,ih]
  simp [patternEvents,reset,lemma92OnlineReportTrace_suffix_items,expand_forest,Level.Res]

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

private theorem lemma92ClogRAM_pow_clog_cap {x : ℕ} (hx : 0< x) : 2^Nat.clog 2 x≤2*x := by
  cases e : Nat.clog 2 x with
  | zero => simp; omega
  | succ j =>
    have h : j< Nat.clog 2 x := by omega
    have hh:=Nat.pow_lt_of_lt_clog h
    rw [pow_succ]; omega

private theorem lemma92ClogRAM_clog_loop {w x : ℕ} (ω : ℕ → BitVec w) (c : Config w) (pc : c.pc=0)
    (input : (c.mem 0).toNat=x) (hx : 0< x) (cap : 4*x<2^w) (j : ℕ) (hj : j≤ Nat.clog 2 x) :
    lemma92ClogRAM_ClogLoop (run clogCode ω c (3+5*j)) x j := by
  induction j with
  | zero => simp [lemma92ClogRAM_ClogLoop,run,Function.iterate_succ_apply',clogCode,step,Config.assign,pc,input]
  | succ j ih =>
    let q:=run clogCode ω c (3+5*j)
    obtain ⟨pc',num,unit,pow,cnt⟩ := ih (by omega)
    change q.pc=3 at pc'
    change (q.mem 0).toNat=x at num
    change q.mem 1=1 at unit
    change q.mem 2=BitVec.ofNat w (2^j) at pow
    change q.mem 3=BitVec.ofNat w j at cnt
    have small : 2^j< x := Nat.pow_lt_of_lt_clog (by omega : j< Nat.clog 2 x)
    have value : (q.mem 2).toNat=2^j := by rw [pow,BitVec.toNat_ofNat,Nat.mod_eq_of_lt (by omega)]
    have sign : (q.mem 2-q.mem 0).msb=true := by
      rw [signed_compare _ _ (by omega) (by omega),value,num,decide_eq_true small]
    have plus : q.mem 2+q.mem 2=BitVec.ofNat w (2^(j+1)) := by
      rw [pow,←BitVec.ofNat_add,pow_succ,Nat.mul_two]
    have next : q.mem 3+q.mem 1=BitVec.ofNat w (j+1) := by
      rw [cnt,unit,BitVec.ofNat_add]; rfl
    rw [unit] at next
    rw [show 3+5*(j+1)=(3+5*j)+5 by omega,run_add]
    change lemma92ClogRAM_ClogLoop (run clogCode ω q 5) x (j+1)
    simp [lemma92ClogRAM_ClogLoop,run,Function.iterate_succ_apply',clogCode,step,Config.assign,pc',sign,num,plus,unit]
    exact next

theorem clog_machine {w x : ℕ} (ω : ℕ → BitVec w) (c : Config w) (pc : c.pc=0)
    (input : (c.mem 0).toNat=x) (hx : 0< x) (cap : 4*x<2^w) :
    let k:=Nat.clog 2 x
    let d:=run clogCode ω c (3+5*k+3)
    d.pc=9 ∧ d.mem 2=BitVec.ofNat w (2^k) ∧ d.mem 3=BitVec.ofNat w k := by
  let k:=Nat.clog 2 x
  let q:=run clogCode ω c (3+5*k)
  obtain ⟨pc',num,unit,pow,cnt⟩:=lemma92ClogRAM_clog_loop ω c pc input hx cap k le_rfl
  change q.pc=3 at pc'
  change (q.mem 0).toNat=x at num
  change q.mem 2=BitVec.ofNat w (2^k) at pow
  change q.mem 3=BitVec.ofNat w k at cnt
  have lim : 2^k≤2*x := lemma92ClogRAM_pow_clog_cap hx
  have reached : x≤2^k := Nat.le_pow_clog (by decide) x
  have value : (q.mem 2).toNat=2^k := by rw [pow,BitVec.toNat_ofNat,Nat.mod_eq_of_lt (by omega)]
  have sign : (q.mem 2-q.mem 0).msb=false := by
    rw [signed_compare _ _ (by omega) (by omega),value,num,decide_eq_false reached.not_gt]
  dsimp only
  rw [run_add]
  change (run clogCode ω q 3).pc=9 ∧ (run clogCode ω q 3).mem 2=_ ∧ (run clogCode ω q 3).mem 3=_
  simp [run,Function.iterate_succ_apply',clogCode,step,Config.assign,pc',sign]
  exact ⟨by simpa [k] using pow,cnt⟩

theorem clog_writes {w : ℕ} (ω : ℕ → BitVec w) (c : Config w) (t : ℕ) :
    (run clogCode ω c t).written⊆c.written∪Finset.range 5 := by
  apply run_within _ _ _ Finset.subset_union_left
  intro I hi
  simp only [clogCode,List.mem_cons,List.not_mem_nil,or_false] at hi
  rcases hi with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;>
    simp [WritesWithin,Finset.mem_union]

end ExactPatternStream.MachineProof
end

/- Stage.ProjectionSeedClear -/
section
namespace ExactPatternStream.HashProof
open DynBrooks MachineProof PackedRAM

theorem clear_projection_slot {P : Program} {w base off width entry : ℕ}
    (site : SeedClearAt P entry) (ω : ℕ→BitVec w) (c : Config w) (pc : c.pc=entry)
    (pos : (c.mem 20).toNat=off) (word : (c.mem 21).toNat=w) (area : (c.mem 22).toNat=base)
    (stride : (c.mem 23).toNat=width) (hw : 0< w) (wide : width≤ w)
    (safe : 16≤ base) (cap : base+off/w+1<2^w) :
    let e:=run P ω c 31
    e.pc=entry+31 ∧ (∀ j,readBit e.mem base j=if off≤ j ∧ j< off+width then false else readBit c.mem base j) ∧
    e.input=c.input ∧ e.output=c.output ∧ e.coinPos=c.coinPos ∧
    (∀ j,16≤ j → j< base → e.mem j=c.mem j) ∧
    ∀ t≤31,(run P ω c t).written⊆c.written∪putFieldCells base off w := by
  let a:=run P ω c 5
  obtain ⟨atA,mem,ina,outa,coina,wra⟩:=reg_circuit P ω seedClearArgs c (by rw [pc]; exact site.args)
  have loc : a.pc=entry+5 := atA.trans (congrArg (·+5) pc)
  change a.mem=regEval seedClearArgs c.mem at mem
  have args : a.mem 15=0 ∧ (a.mem 1).toNat=off ∧ (a.mem 2).toNat=w ∧ (a.mem 3).toNat=base ∧ (a.mem 4).toNat=width := by
    rw [mem]; simp [seedClearArgs,regEval,Assignment.apply,RegOp.eval,pos,word,area,stride]
  have save (j : ℕ) (hi : 16≤ j) : a.mem j=c.mem j := by
    rw [mem]; apply regEval_preserves
    change j∉({15,1,2,3,4}:Finset ℕ); simp only [Finset.mem_insert,Finset.mem_singleton,not_or]; omega
  obtain ⟨done,ins,outs,coins,bits,keep,writes⟩:=inline_packed_field_store site.store ω a loc hw wide
    args.2.1 args.2.2.1 args.2.2.2.1 args.2.2.2.2 safe cap
  have eqRun : run P ω c 31=run P ω a 26 := by change run P ω c (5+26)=_; rw [run_add]
  have earlier : a.written⊆c.written∪putFieldCells base off w := by
    change (run P ω c seedClearArgs.length).written⊆_; rw [wra]
    exact Finset.union_subset_union_right ((by decide : regCells seedClearArgs⊆Finset.range 16).trans Finset.subset_union_left)
  dsimp only
  rw [eqRun]
  refine ⟨done,?_,ins.trans ina,outs.trans outa,coins.trans coina,?_,?_⟩
  · intro j; rw [bits]; split
    · rw [args.1]; simp
    · unfold readBit; rw [save _ (safe.trans (Nat.le_add_right _ _))]
  · intro j lo hi
    apply (keep j ?_).trans (save j lo)
    have h:=hi.trans_le (Nat.le_add_right base (off/w))
    simp only [putFieldCells,Finset.mem_union,Finset.mem_range,Finset.mem_insert,Finset.mem_singleton,not_or]; omega
  · intro u hu
    exact (run_written_mono P ω c hu).trans (by rw [eqRun]; exact (writes 26 le_rfl).trans (Finset.union_subset earlier Finset.subset_union_right))

end ExactPatternStream.HashProof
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

/- Stage.CounterPackedAlphaFacts -/
section
namespace ExactPatternStream.MachineProof
open SoundProof

private theorem lemma92CounterPackedAlphaFacts_last_digit (pre : List Bool) (a : Bool) :
    (pre++[a]).getD ((pre++[a]).length-1) false = a := by
  simp [List.getD_eq_getElem?_getD]

theorem packed_alpha_source {w σ m i : ℕ} {x : Label} (legal : Coded σ m i x)
    (fit : levelBits σ m i ≤ w) :
    (if i=0 then bitWord w (!(decide (x=.marker i))) else packedLabelWord w σ m i x &&& 1) =
      bitWord w (alphaOf x) := by
  cases i with
  | zero => cases legal <;> simp [alphaOf]
  | succ i =>
    let size := levelBits σ m (i+1)
    have pos : 0 < size := by simp [size,levelBits] <;> omega
    have bit := packed_label_shift_mask legal fit (size-1) (by omega)
    change (((packedLabelWord w σ m (i+1) x) >>> (size-1-(size-1))) &&& 1).toNat = _ at bit
    rw [Nat.sub_self,BitVec.ushiftRight_zero] at bit
    have hlast : (codeLabel σ m (i+1) x).getD (size-1) false = alphaOf x := by
      rw [show size = (codeLabel σ m (i+1) x).length from (code_width legal).symm]
      cases legal with
      | marker =>
        simp only [codeLabel,Nat.succ_ne_zero,if_false,alphaOf,List.replicate_succ']
        exact lemma92CounterPackedAlphaFacts_last_digit (true::List.replicate (hashB σ m+bCnt σ m) false) false
      | @node _ y z a hw hm he =>
        have eqn : codeLabel σ m (i+1) (.node y z a)=(false::(y++codeCnt σ m z))++[a] := by
          simp [codeLabel,List.append_assoc]
        rw [eqn]
        exact lemma92CounterPackedAlphaFacts_last_digit _ _
    rw [hlast] at bit
    simp only [Nat.succ_ne_zero,if_false]
    apply BitVec.eq_of_toNat_eq
    rw [bit]
    have hw : 0 < w := pos.trans_le fit
    cases alphaOf x <;> simp [bitWord,BitVec.toNat_one hw]

end ExactPatternStream.MachineProof
end

/- Stage.FirstCounterMergeValue -/
section
namespace ExactPatternStream.ImplementationProof
open DynBrooks MachineProof PackedRAM CounterProof

theorem parent_register_ops {w e : ℕ} {Q : Program} (ω : ℕ→BitVec w) (c : Config w)
    (pc : c.pc=e) (ops : List Assignment) (site : ∀ i< ops.length,Q[e+i]?=ops[i]?.map Assignment.instr)
    (small : regCells ops⊆firstCounterScratch) :
    let d:=run Q ω c ops.length
    ParentSegment Q ω c d ∧ d.pc=e+ops.length ∧ d.mem=regEval ops c.mem := by
  intro d
  obtain ⟨loc,mem,ins,outs,coins,wr⟩:=reg_circuit Q ω ops c (pc.symm ▸ site)
  refine ⟨⟨⟨ops.length,rfl⟩,ins,outs,coins,?_,?_⟩,loc.trans (congrArg (·+ops.length) pc),mem⟩
  · intro i hi
    rw [show d.mem=_ from mem]
    exact regEval_preserves ops c.mem i (fun h=> hi (small h))
  · rw [show d.written=_ from wr];exact Finset.union_subset_union_right small

end ExactPatternStream.ImplementationProof
end

/- Stage.FirstCounterRun -/
section
namespace ExactPatternStream.ImplementationProof
open DynBrooks MachineProof PackedRAM CounterProof

theorem parent_precision_of_width (σ m : ℕ) (pos : 0 < bigL σ m) :
    hashB σ m/16+2=kCnt σ m := by
  have twice (a : ℕ) (ha : 0 < a) : Nat.clog 2 (2*a)=Nat.clog 2 a+1 := by
    rw [Nat.clog_of_two_le (by decide) (by omega : 2 ≤ 2*a),show (2*a+2-1)/2=a by omega]
  unfold hashB kCnt
  rw [Nat.mul_div_cancel_left _ (by decide : 0<16),show 4*bigL σ m=2*(2*bigL σ m) by omega,
    twice _ (by omega),twice _ pos]

end ExactPatternStream.ImplementationProof
end

/- Stage.TrainedCounterFields -/
section
namespace ExactPatternStream.ImplementationProof
open DynBrooks MachineProof PackedRAM CounterProof SoundProof

theorem counter_exponent_width (n : ℕ) :
    Nat.clog 2 (n+1)=Nat.clog 2 n+n/2^Nat.clog 2 n := by
  let h:=Nat.clog 2 n
  have cover : n≤2^h:=Nat.le_pow_clog (by decide) _
  by_cases exactPower : 2^h=n
  · have pos:=Nat.two_pow_pos h
    have quotient : n/2^h=1:=by rw [←exactPower];exact Nat.div_self pos
    have grows : h< Nat.clog 2 (n+1):=(Nat.clog_lt_clog_succ_iff (by decide : 1<2)).2 exactPower
    have upper : Nat.clog 2 (n+1)≤ h+1:=Nat.clog_le_of_le_pow (by rw [pow_succ];omega)
    change Nat.clog 2 (n+1)=h+n/2^h
    omega
  · have quotient : n/2^h=0:=Nat.div_eq_of_lt (by omega)
    have same : h=Nat.clog 2 (n+1):=(Nat.clog_eq_clog_succ_iff (by decide : 1<2)).2 exactPower
    change Nat.clog 2 (n+1)=h+n/2^h
    omega

theorem trained_counter_fields {w σ m e : ℕ} {Q : Program} (coins : ℕ→BitVec w)
    (c : Config w) (pc : c.pc=e) (site : ∀ j<17,Q[e+j]?=trainedCounterFieldOps[j]?.map Assignment.instr)
    (positive : 0< bigL σ m) (fit : levelBits σ m 1≤ w)
    (hash : (c.mem 141).toNat=hashB σ m) (size : (c.mem 75).toNat=Nat.clog 2 (m+σ)) :
    let d:=run Q coins c 17
    ParentSegment Q coins c d ∧ d.pc=e+17 ∧ PackedCounterFields σ m d ∧
      d.mem 81=c.mem 6 ∧ d.mem 82=c.mem 1 ∧ d.mem 83=c.mem 0 ∧ d.mem 80=c.mem 2 := by
  intro d
  obtain ⟨seg,loc,mem⟩:=parent_register_ops coins c pc trainedCounterFieldOps site (by decide)
  change d.mem=regEval trainedCounterFieldOps c.mem at mem
  let L:=bigL σ m
  let h:=Nat.clog 2 L
  let H:=(c.mem 141 >>> (1+1+(1+1) : BitVec w).toNat)
  let A:=c.mem 75 <<< (1+1+1 : BitVec w).toNat
  let D:=(1 : BitVec w) <<< H.toNat
  let E:=H + A/D
  let K:=H+(1+1)
  have krel : kCnt σ m=h+2 := by
    rw [←parent_precision_of_width σ m positive,hashB,Nat.mul_div_cancel_left _ (by decide : 0<16)]
  have budget : 2+hashB σ m+(kCnt σ m+1+expBits σ m)≤ w:=by simpa [levelBits,bCnt] using fit
  have hcap : 2^h<2^w:=Nat.pow_lt_pow_right (by decide) (by omega)
  have lcap : L<2^w:=(Nat.le_pow_clog (by decide : 1<2) L).trans_lt hcap
  have wn : w<2^w:=Nat.lt_two_pow_self
  have hp : 0< w:=by omega
  have one : (1 : BitVec w).toNat=1:=BitVec.toNat_one hp
  have two : (1+1 : BitVec w).toNat=2:=by rw [BitVec.toNat_add,one,Nat.mod_eq_of_lt (by omega)]
  have three : (1+1+1 : BitVec w).toNat=3:=by rw [BitVec.toNat_add,two,one,Nat.mod_eq_of_lt (by omega)]
  have four : (1+1+(1+1) : BitVec w).toNat=4:=by rw [BitVec.toNat_add,two,Nat.mod_eq_of_lt (by omega)]
  have hr : H.toNat=h:=by
    rw [show H=c.mem 141 >>> (1+1+(1+1) : BitVec w).toNat from rfl,
      BitVec.toNat_ushiftRight,four,Nat.shiftRight_eq_div_pow,hash]
    change (16*h)/16=h
    exact Nat.mul_div_cancel_left _ (by decide)
  have lr : A.toNat=L:=by
    rw [show A=c.mem 75 <<< (1+1+1 : BitVec w).toNat from rfl,BitVec.toNat_shiftLeft,
      size,three,Nat.shiftLeft_eq,show Nat.clog 2 (m+σ)*2^3=L by dsimp [L,bigL];omega,
      Nat.mod_eq_of_lt lcap]
  have dr : D.toNat=2^h:=by simp [D,BitVec.toNat_shiftLeft,one,hr,Nat.shiftLeft_eq,Nat.mod_eq_of_lt hcap]
  have ew : expBits σ m=h+L/2^h:=counter_exponent_width L
  have er : E.toNat=expBits σ m:=by
    rw [show E=H+A/D from rfl,BitVec.toNat_add,hr,BitVec.toNat_udiv,lr,dr,←ew,Nat.mod_eq_of_lt (by omega)]
  have kr : K.toNat=kCnt σ m:=by
    rw [show K=H+(1+1) from rfl,BitVec.toNat_add,hr,two,←krel,Nat.mod_eq_of_lt (by omega)]
  have kw : (K+1).toNat=kCnt σ m+1:=by rw [BitVec.toNat_add,kr,one,Nat.mod_eq_of_lt (by omega)]
  have ecap : 2^expBits σ m<2^w:=Nat.pow_lt_pow_right (by decide) (by omega)
  have mcap : 2^(kCnt σ m+1)<2^w:=Nat.pow_lt_pow_right (by decide) (by omega)
  refine ⟨seg,loc,⟨?_,?_,?_,?_,?_⟩,?_,?_,?_,?_⟩
  all_goals rw [mem]
  · rfl
  · exact kr
  · exact er
  · change ((1 : BitVec w) <<< E.toNat).toNat=_
    rw [BitVec.toNat_shiftLeft,one,er,Nat.shiftLeft_eq,Nat.one_mul,Nat.mod_eq_of_lt ecap]
  · change ((1 : BitVec w) <<< (K+1).toNat).toNat=_
    rw [BitVec.toNat_shiftLeft,one,kw,Nat.shiftLeft_eq,Nat.one_mul,Nat.mod_eq_of_lt mcap]
  all_goals simp [trainedCounterFieldOps,regEval,Assignment.apply,RegOp.eval]

end ExactPatternStream.ImplementationProof
end

/- Stage.OnlineReportPattern -/
section
namespace ExactPatternStream.OnlineReport
open CompletenessProof ImplementationProof

private theorem lemma92OnlineReportPattern_fixed_stays (g u v : Label) (c : ℕ) (tail : List Label) :
    tail.foldl probeRead (.fixed g u c v)=.fixed g u c v := by
  induction tail with
  | nil => rfl
  | cons x xs ih => simpa [probeRead] using ih

private theorem lemma92OnlineReportPattern_count_copies (g u : Label) (n c : ℕ) :
    (List.replicate n u).foldl probeRead (.counting g u c)=.counting g u (c+n) := by
  induction n generalizing c with
  | zero => simp
  | succ n ih =>
    simp [List.replicate_succ,probeRead,ih,Nat.add_comm,Nat.add_left_comm]

theorem probe_run (g u : Label) (c : ℕ) (pos : 0< c) :
    ([g]++List.replicate c u).foldl probeRead .first=.counting g u c := by
  cases c with
  | zero => omega
  | succ n =>
    simp [List.replicate_succ,probeRead,lemma92OnlineReportPattern_count_copies,Nat.add_comm]

theorem probe_group (g u v : Label) (c : ℕ) (pos : 0< c) (diff : u≠v) (tail : List Label) :
    (([g]++List.replicate c u)++v::tail).foldl probeRead .first=.fixed g u c v := by
  rw [List.foldl_append,probe_run _ _ _ pos]
  simp [probeRead,Ne.symm diff,lemma92OnlineReportPattern_fixed_stays]

theorem probe_nonfinal (s : List Label) (h₁ : s.length≠1)
    (h₂ : runLength s (s.getD 1 default)≠s.length-1) :
    let g:=s.getD 0 default; let u:=s.getD 1 default; let c:=runLength s u
    let v:=s.getD (c+1) default
    s.take (c+2)=([g]++List.replicate c u)++[v] ∧
    s.foldl probeRead .first=.fixed g u c v ∧
    (s.take (c+2)).foldl (triggerRead u c) (triggerStart c false)=(0,alphaOf v) := by
  let g:=s.getD 0 default
  let u:=s.getD 1 default
  let c:=runLength s u
  let v:=s.getD (c+1) default
  obtain ⟨pos,span,diff⟩ := ResidualProof.trigger_parameters s h₁ h₂
  change 1≤ c at pos
  change c+2 ≤ s.length at span
  change u≠v at diff
  have word := run_word s u c rfl span
  have head : s.take 1=[g] := by
    cases s with
    | nil => simp at span
    | cons x xs => rfl
  have pre : s.take (c+2)=([g]++List.replicate c u)++[v] := by
    calc
      _ = s.take 1 ++ slice s 1 (c+2) := by
        simpa [slice,show c+2-1=c+1 by omega,show 1+(c+1)=c+2 by omega] using
          (List.take_add (l:=s) (i:=1) (j:=c+1))
      _ = _ := by rw [head,word]; simp [v]
  change _ ∧ s.foldl probeRead .first=.fixed g u c v ∧
    (s.take (c+2)).foldl (triggerRead u c) (triggerStart c false)=(0,alphaOf v)
  refine ⟨pre,?_,?_⟩
  · conv_lhs => rw [←List.take_append_drop (c+2) s,pre]
    simpa only [List.append_assoc,List.singleton_append] using probe_group g u v c pos diff (s.drop (c+2))
  · rw [pre,List.foldl_append]
    simp only [List.foldl_cons,List.foldl_nil,triggerRead,if_neg (Ne.symm diff)]

end ExactPatternStream.OnlineReport
end

/- Stage.OnlineReportFirst -/
section
namespace ExactPatternStream.OnlineReport
open CompletenessProof SoundProof ResidualProof

theorem first_parent_hash (F : GroupHash) (S : List ParseTree) (A : List Bool)
    (u v : Label) (i w c : ℕ) (hne : u≠v) (fit : c+2≤ S.length)
    (fix : padRho (labels S) A u c v (c+2)=c+2) :
    let G:=padGroup F i w u c v S A
    let r:=F i u v c ((labels S).take (c+2))
    G.2.2.2.2.1.head?.map ParseTree.label=some (.node r.1 r.2.1 r.2.2) := by
  let g:=c+2
  let Z:=payload S A i w u c v
  let H:=paddedNodes S A i w u c v
  let r:=padRho (labels S) A u c v
  change g≤ S.length at fit
  have strict : StrictMono r := rho_strict ..
  have size : H.length=r S.length := by simp [H,paddedNodes,expand,r]
  have nodes : Z.map Prod.snd=H := (payload_spec S A i w u c v hne).2.2
  change r g=g at fix
  have wide := strict.monotone fit
  rw [fix,←size] at wide
  have zlen : g≤ Z.length := by simpa [←nodes] using wide
  have full : 0< Z.length/g := (Nat.le_div_iff_mul_le (show 0< g by dsimp [g]; omega)).mpr (by simpa using zlen)
  have inherited : H.take g=S.take g := by
    apply List.ext_getElem (by simp [Nat.min_eq_left wide,Nat.min_eq_left fit])
    intro k bound _
    have kg : k< g := (List.length_take_le ..).trans_lt' bound
    have ks := kg.trans_le fit
    have kh := kg.trans_le wide
    have e:=expand_eq S r (.padding i w) strict ks
    have gap:=strict.add_le_nat (g-k) k
    rw [Nat.sub_add_cancel kg.le,fix] at gap
    have lower : k≤ r k := strict.le_apply
    rw [show r k=k by omega] at e
    change H.getD k (.padding i w)=S.getD k (.padding i w) at e
    simpa [List.getD_eq_getElem?_getD,List.getElem?_eq_getElem ks,List.getElem?_eq_getElem kh] using e
  have labels_eq : (Z.take g).map (fun z => z.2.label)=(labels S).take g := by
    calc
      _ = ((Z.map Prod.snd).take g).map ParseTree.label := by simp [List.map_map,Function.comp_def]
      _ = _ := by rw [nodes,inherited]; simp [labels]
  change ((chunks (parentNode F i u v c) Z g).head?.map ParseTree.label)=_
  rw [List.head?_eq_getElem?,List.getElem?_eq_getElem (by simpa [chunks] using full),Option.map_some]
  simp only [chunks,List.getElem_map,List.getElem_range,Nat.zero_mul,Nat.zero_add,Nat.one_mul,
    slice,List.drop_zero,Nat.sub_zero]
  exact congrArg (fun xs => let z:=F i u v c xs; some (Label.node z.1 z.2.1 z.2.2)) labels_eq

theorem probe_terminal (F : GroupHash) (P T : List ℕ) :
    let B:=build F P T; let L:=lvl B (topIndex B); let s:=labels L.P
    s.foldl probeRead .first =
      if s=[] then .first else if L.c=0 then .symbol (s.getD 0 default)
      else .counting (s.getD 0 default) (terminalSymbol L) L.c := by
  let B:=build F P T
  let L:=lvl B (topIndex B)
  let s:=labels L.P
  have word : slice s 1 (L.c+1)=List.replicate L.c (terminalSymbol L) := top_run_word F P T
  have size : L.c=s.length-1 := by
    have hr : L.c=L.mi := terminal_run F P T
    simpa only [s,labels,List.length_map,Level.mi] using hr
  change s.foldl probeRead .first=if s=[] then .first else if L.c=0 then .symbol (s.getD 0 default)
    else .counting (s.getD 0 default) (terminalSymbol L) L.c
  cases h : s with
  | nil => simp
  | cons g xs =>
    have len : L.c=xs.length := by simpa [h] using size
    have rest : xs=List.replicate L.c (terminalSymbol L) := by
      simpa [h,slice,len] using word
    by_cases empty : L.c=0
    · have xsNil : xs=[] := List.length_eq_zero_iff.mp (len.symm.trans empty)
      subst xs
      simp [empty,probeRead,s,List.getD_eq_getElem?_getD]
    · have hh := probe_run g (terminalSymbol L) L.c (by omega)
      have eqn : g::xs=[g]++List.replicate L.c (terminalSymbol L) := by rw [rest]; rfl
      simp only [List.cons_ne_nil,if_false,if_neg empty]
      change (g::xs).foldl probeRead .first=.counting g (terminalSymbol L) L.c
      rw [eqn]
      exact hh

end ExactPatternStream.OnlineReport
end

/- Stage.OnlineReportTraining -/
section
namespace ExactPatternStream.OnlineReport
open ImplementationProof CompletenessProof ResidualProof SoundProof

private theorem lemma92OnlineReportTraining_probes_from (F : GroupHash) (fuel i w : ℕ) (P : List ParseTree) (A : List Bool)
    (T : List ParseTree) (C : List Bool) (RP RT sp st : List ParseTree) :
    let B:=buildFrom F fuel i w P A T C RP RT sp st
    ∀ j< topIndex B, Discovered (lvl B j) := by
  dsimp only
  induction fuel generalizing i w P A T C RP RT sp st with
  | zero => simp [buildFrom,topIndex]
  | succ fuel ih =>
    rw [buildFrom]; dsimp only
    split_ifs with hl hs
    · simp [topIndex]
    · simp [topIndex]
    · let s:=labels P; let u:=s.getD 1 default; let c:=runLength s u
      let v:=s.getD (c+1) default; let g:=s.getD 0 default
      obtain ⟨pos,_,diff⟩:=trigger_parameters (labels P) hl hs
      obtain ⟨pre,fixed,reg⟩:=probe_nonfinal (labels P) hl hs
      intro j h; cases j with
      | zero =>
        change 0< c ∧ s.take (c+2)=_ ∧ (s.take (c+2)).foldl probeRead .first=_ ∧ _ ∧ _
        refine ⟨pos,pre,?_,fixed,reg⟩
        rw [pre]
        exact probe_group g u v c pos diff []
      | succ j =>
        apply ih
        simp [topIndex] at h ⊢
        omega

theorem discovered_at_level (F : GroupHash) (P T : List ℕ) (j : ℕ) (hj : j< topIndex (build F P T)) :
    Discovered (lvl (build F P T) j) := lemma92OnlineReportTraining_probes_from F _ _ _ _ _ _ _ _ _ _ _ j hj

theorem promotion_at_level (F : GroupHash) (P T : List ℕ) (j : ℕ) (hj : j< topIndex (build F P T)) :
    let B:=build F P T; let L:=lvl B j; let D:=lvl B (j+1)
    let g:=(labels L.P).getD 0 default
    let z:=F L.i L.u L.v L.c (([g]++List.replicate L.c L.u)++[L.v])
    Discovered L ∧ D.P.head?.map ParseTree.label=some (.node z.1 z.2.1 z.2.2) ∧
      D.P.head?.map ParseTree.leaves=some (leavesOf (L.P.take L.g)) := by
  let B:=build F P T; let L:=lvl B j; let D:=lvl B (j+1)
  have h : Adjacent F L D := adjacent F P T j hj
  have probe : Discovered L := discovered_at_level F P T j hj
  have hash:=first_parent_hash F L.P L.AP L.u L.v L.i L.w L.c h.distinct h.span h.first
  have leaves:=first_payload F L.P L.AP L.i L.w L.c L.u L.v h.distinct h.span h.first
  refine ⟨probe,?_,?_⟩
  · rw [h.next.pat]
    let mk (xs : List Label) := let z:=F L.i L.u L.v L.c xs; some (Label.node z.1 z.2.1 z.2.2)
    exact hash.trans (congrArg mk probe.2.1)
  · rw [h.next.pat]; exact leaves

private theorem lemma92OnlineReportTraining_spelled_append (xs ys : List (Option LeafItem)) :
    spelled (xs++ys)=spelled xs++spelled ys := by simp [spelled]

private theorem lemma92OnlineReportTraining_spell_nodes (ts : List ParseTree) : spelled (completionsOf ts)=leavesOf ts := by
  induction ts with
  | nil => rfl
  | cons t ts ih =>
    change spelled (((nodeItems t).map some++[none])++completionsOf ts)=_
    rw [lemma92OnlineReportTraining_spelled_append,ih]
    simp [spelled,expand_nodeItems,leavesOf]

private theorem lemma92OnlineReportTraining_prefix_tail_nodes {t : ParseTree} (ts : List ParseTree) (g : ℕ) (hg : 0< g) (ht : t∈ts.head?) :
    t.leaves ++ leavesOf ((ts.take g).drop 1)=leavesOf (ts.take g) := by
  cases ts with
  | nil => simp at ht
  | cons x xs =>
    have e : x=t := Option.some.inj ht
    subst x; cases g with
    | zero => omega
    | succ g => rfl

theorem training_prefix_spells (F : GroupHash) (P T : List ℕ) (j : ℕ)
    (hj : j≤ topIndex (build F P T)) :
    let B:=build F P T; let L:=lvl B j
    L.P.head?.map ParseTree.leaves=some ([Leaf.guard]++spelled (trainingPrefix B j)) := by
  let B:=build F P T
  change j≤ topIndex B at hj
  change (lvl B j).P.head?.map ParseTree.leaves=some ([Leaf.guard]++spelled (trainingPrefix B j))
  induction j with
  | zero =>
    unfold B build; rw [buildFrom]; dsimp only
    split_ifs <;> rfl
  | succ j ih =>
    have smaller : j< topIndex B := by omega
    obtain ⟨_,_,head⟩:=promotion_at_level F P T j smaller
    have old:=ih smaller.le
    let L:=lvl B j
    change L.P.head?.map ParseTree.leaves=some ([Leaf.guard]++spelled (trainingPrefix B j)) at old
    change (lvl B (j+1)).P.head?.map ParseTree.leaves=some _ 
    rw [head]
    have len : 0< L.g := by simp [Level.g]
    cases e : L.P.head? with
    | none => simp [e] at old
    | some t =>
      have v : t.leaves=[Leaf.guard]++spelled (trainingPrefix B j) := by simpa [e] using old
      have join:=lemma92OnlineReportTraining_prefix_tail_nodes L.P L.g len (show t∈L.P.head? from e)
      rw [v] at join
      simp only [trainingPrefix,lemma92OnlineReportTraining_spelled_append,promotionPhase,lemma92OnlineReportTraining_spell_nodes]
      change some (leavesOf (L.P.take L.g))=some ([Leaf.guard]++(spelled (trainingPrefix B j)++
        (leavesOf ((L.P.take L.g).drop 1)++[])))
      simp only [List.append_nil,←List.append_assoc]
      exact congrArg some join.symm

end ExactPatternStream.OnlineReport
end

/- Stage.OnlineReportLearn -/
section
namespace ExactPatternStream.OnlineReport
open ImplementationProof CompletenessProof ResidualProof SoundProof

private theorem lemma92OnlineReportLearn_fixed_absorbs (q : Probe) (xs : List Label) (h : q.locked=true) :
    xs.foldl probeRead q=q := by
  cases q <;> simp [Probe.locked] at h
  induction xs with
  | nil => rfl
  | cons x xs ih => simpa [probeRead] using ih

private theorem lemma92OnlineReportLearn_scan_prefix {Item : Type*} (q : Probe) (pre rest : List (LevelEvent Item Label))
    (waiting : ((pre.filterMap LevelEvent.done?).foldl probeRead q).locked=false) :
    discoverEvents q (pre++rest)=discoverEvents ((pre.filterMap LevelEvent.done?).foldl probeRead q) rest := by
  induction pre generalizing q with
  | nil => rfl
  | cons e pre ih =>
    cases e with
    | leaf x => simpa [discoverEvents,LevelEvent.done?] using ih q waiting
    | done x =>
      have no : (probeRead q x).locked=false := by
        by_contra! hk
        have locked : (probeRead q x).locked=true := by cases h : (probeRead q x).locked <;> simp_all
        change ((pre.filterMap LevelEvent.done?).foldl probeRead (probeRead q x)).locked=false at waiting
        rw [lemma92OnlineReportLearn_fixed_absorbs _ _ locked,locked] at waiting
        contradiction
      simpa [discoverEvents,LevelEvent.done?,no] using ih (probeRead q x) waiting

theorem discover_unlocked {Item : Type*} (q : Probe) (es : List (LevelEvent Item Label))
    (h : ((es.filterMap LevelEvent.done?).foldl probeRead q).locked=false) :
    discoverEvents q es=(((es.filterMap LevelEvent.done?).foldl probeRead q),none) := by
  simpa [discoverEvents] using lemma92OnlineReportLearn_scan_prefix q es [] h

end ExactPatternStream.OnlineReport
end

/- Stage.OnlineReportDigest -/
section
namespace ExactPatternStream.OnlineReport
open ImplementationProof

theorem discoverDigest_probe {p : ℕ} (a : ZMod p) (q : Probe) (d : ℕ×ZMod p)
    (es : List (LevelEvent LeafItem Label)) :
    ((discoverDigest a q d es).1.1,(discoverDigest a q d es).2)=discoverEvents q es := by
  induction es generalizing q d with
  | nil => rfl
  | cons e es ih =>
    cases e with
    | leaf x => exact ih _ _
    | done x =>
      simp only [discoverDigest,discoverEvents]
      split <;> simp_all

theorem discoverDigest_end {p : ℕ} (a : ZMod p) (q : Probe) (d : ℕ×ZMod p)
    (es : List (LevelEvent LeafItem Label)) (h : (discoverDigest a q d es).2=none) :
    (discoverDigest a q d es).1 =
      ((es.filterMap LevelEvent.done?).foldl probeRead q,
       (es.map LevelEvent.leaf?).foldl (patternStep a) d) := by
  induction es generalizing q d with
  | nil => rfl
  | cons e es ih =>
    cases e with
    | leaf x => exact ih _ _ h
    | done x =>
      simp only [discoverDigest] at h ⊢
      split at * <;> simp_all [LevelEvent.leaf?,patternStep]

end ExactPatternStream.OnlineReport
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

/- Stage.OnlinePatternTerminal -/
section
namespace ExactPatternStream.OnlineReport
open ImplementationProof

private theorem lemma92OnlinePatternTerminal_trace_options (ts : List ParseTree) (xs : List LeafItem) :
    (levelTrace (ts.map (fun t=>(nodeItems t,t.label))) xs).map LevelEvent.leaf? =
      completionsOf ts ++ xs.map some := by
  induction ts with
  | nil => simp [levelTrace,completionsOf,LevelEvent.leaf?,List.map_map,Function.comp_def]
  | cons t ts ih =>
    have e : levelTrace ((t::ts).map (fun t=>(nodeItems t,t.label))) xs=
        nodeEvents (nodeItems t,t.label)++levelTrace (ts.map (fun t=>(nodeItems t,t.label))) xs := by
      simp [levelTrace,List.append_assoc]
    rw [e,List.map_append,ih]
    simp [completionsOf,nodeEvents,LevelEvent.leaf?,List.map_map,Function.comp_def,List.append_assoc]

private theorem lemma92OnlinePatternTerminal_tail_residual {p : ℕ} (a : ZMod p) (L : Level) (head : ParseTree)
    (xs : List ParseTree) (hn : L.P=head::xs) :
    ((patternTail L).map LevelEvent.leaf?).foldl (patternStep a) (0,0)=fR a L.Res := by
  have full:=patternEvents_correct a L
  rw [patternTail,lemma92OnlinePatternTerminal_trace_options]
  rw [patternEvents,hn] at full
  simpa [hn,completionsOf,patternStep] using full

theorem discover_terminal {p : ℕ} (a : ZMod p) (F : GroupHash) (P T : List ℕ) :
    let B:=build F P T; let L:=lvl B (topIndex B)
    let out:=discoverDigest a (.symbol (patternHead L)) (0,0) (patternTail L)
    out.2=none ∧ out.1.2=fR a L.Res ∧
      out.1.1=(if L.c=0 then .symbol (patternHead L) else .counting (patternHead L) (terminalSymbol L) L.c) := by
  let B:=build F P T; let L:=lvl B (topIndex B)
  have hh:=training_prefix_spells F P T (topIndex B) le_rfl
  have non : L.P≠[] := by
    intro e
    change L.P.head?.map ParseTree.leaves=_ at hh
    simp [e] at hh
  obtain ⟨t,ts,e⟩:=List.exists_cons_of_ne_nil non
  let es:=patternTail L; let q:=Probe.symbol (patternHead L)
  have pc:=probe_terminal F P T
  have hhead : patternHead L=t.label := by simp [patternHead,labels,e,List.getD_eq_getElem?_getD]
  have fc : (es.filterMap LevelEvent.done?).foldl probeRead q=
      (if L.c=0 then .symbol (patternHead L) else .counting (patternHead L) (terminalSymbol L) L.c) := by
    change (labels L.P).foldl probeRead .first=_ at pc
    rw [show labels L.P=t.label::labels ts by simp [e,labels]] at pc
    simp only [List.cons_ne_nil,if_false,List.foldl_cons,probeRead] at pc
    change ((levelTrace _ _).filterMap LevelEvent.done?).foldl probeRead q=_
    rw [trace_completions]
    simpa [q,hhead,e,labels,List.map_map,Function.comp_def,List.getD_eq_getElem?_getD] using pc
  have unlocked : ((es.filterMap LevelEvent.done?).foldl probeRead q).locked=false := by
    rw [fc]; split <;> rfl
  have done:=discoverDigest_probe a q (0,0) es
  rw [discover_unlocked q es unlocked] at done
  have no:=congrArg Prod.snd done
  have fin:=discoverDigest_end a q (0,0) es no
  exact ⟨no,(congrArg Prod.snd fin).trans (lemma92OnlinePatternTerminal_tail_residual a L t ts e),(congrArg Prod.fst fin).trans fc⟩

end ExactPatternStream.OnlineReport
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

/- Stage.CallerRegisterBank -/
section
namespace ExactPatternStream.MachineProof
open DynBrooks

@[simp] theorem copyBank_length (src dst n : ℕ) : (copyBank src dst n).length=n := by
  induction n with
  | zero => rfl
  | succ n ih => simp [copyBank,ih]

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

theorem copy_register_bank {Q : Program} {w src dst n : ℕ} (ω : ℕ → BitVec w) (c : Config w)
    (apart : src+n ≤ dst ∨ dst+n ≤ src)
    (code : ∀ i < n, Q[c.pc+i]?=(copyBank src dst n)[i]?.map Assignment.instr) :
    let d := run Q ω c n
    d.pc=c.pc+n ∧ (∀ i < n, d.mem (dst+i)=c.mem (src+i)) ∧
      (∀ a, a < dst ∨ dst+n ≤ a → d.mem a=c.mem a) ∧
      d.input=c.input ∧ d.output=c.output ∧ d.coinPos=c.coinPos ∧
      ∀ a, a ∈ d.written ↔ a ∈ c.written ∨ dst ≤ a ∧ a < dst+n := by
  obtain ⟨pc,view,inp,out,cur,foot⟩ := reg_circuit Q ω (copyBank src dst n) c (by simpa using code)
  simp only [copyBank_length] at pc view inp out cur foot
  obtain ⟨copied,other⟩ := copyBank_image c.mem apart
  exact ⟨pc,fun i hi => view ▸ copied i hi,fun a ha => view ▸ other a ha,inp,out,cur,
    fun a => by rw [foot,Finset.mem_union,copyBank_cells]⟩

end ExactPatternStream.MachineProof
end

/- Stage.ClogInline -/
section
namespace ExactPatternStream.MachineProof
open DynBrooks

theorem clog_io {w : ℕ} (ω : ℕ→BitVec w) (c : Config w) (t : ℕ) :
    let d:=run clogCode ω c t
    d.input=c.input ∧ d.output=c.output ∧ d.coinPos=c.coinPos := by
  have one (z : Config w) : let d:=step clogCode ω z
      d.input=z.input ∧ d.output=z.output ∧ d.coinPos=z.coinPos := by
    cases e : clogCode[z.pc]? with
    | none => simp [step,e]
    | some i =>
      have mem := List.mem_of_getElem? e
      simp only [clogCode,List.mem_cons,List.not_mem_nil,or_false] at mem
      rcases mem with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;>
        simp [step,e,Config.assign] <;> split <;> simp
  induction t with
  | zero => exact ⟨rfl,rfl,rfl⟩
  | succ t ih =>
    have ⟨a,b,d⟩:=one (run clogCode ω c t)
    rw [run_succ]; exact ⟨a.trans ih.1,b.trans ih.2.1,d.trans ih.2.2⟩

theorem clog_register {w : ℕ} (ω : ℕ→BitVec w) (c : Config w) (t a : ℕ)
    (outside : a∉({1,2,3,4} : Finset ℕ)) : (run clogCode ω c t).mem a=c.mem a := by
  have h1 : a≠1 := by rintro rfl; simp at outside
  have h2 : a≠2 := by rintro rfl; simp at outside
  have h3 : a≠3 := by rintro rfl; simp at outside
  have h4 : a≠4 := by rintro rfl; simp at outside
  have one (z : Config w) : (step clogCode ω z).mem a=z.mem a := by
    cases e : clogCode[z.pc]? with
    | none => simp [step,e]
    | some i =>
      have mem:=List.mem_of_getElem? e
      simp only [clogCode,List.mem_cons,List.not_mem_nil,or_false] at mem
      rcases mem with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;>
        simp [step,e,Config.assign,Function.update_of_ne,h2,h3,h4,h1] <;> split <;> rfl
  induction t with
  | zero => rfl
  | succ t ih => rw [run_succ,one,ih]

theorem inline_clog {Q : Program} {base w x : ℕ} (code : AtBoundary Q clogCode base 9)
    (ω : ℕ→BitVec w) (c : Config w) (pc : c.pc=base) (input : (c.mem 0).toNat=x)
    (pos : 0< x) (cap : 4*x<2^w) :
    ∃ d,Reach Q ω c d ∧ d.pc=base+9 ∧ d.mem 2=BitVec.ofNat w (2^Nat.clog 2 x) ∧
      d.mem 3=BitVec.ofNat w (Nat.clog 2 x) ∧ d.input=c.input ∧ d.output=c.output ∧
      d.coinPos=c.coinPos ∧ d.written⊆c.written∪Finset.range 5 ∧ ∀ a, 4< a → d.mem a=c.mem a := by
  let c₀:={c with pc:=0}
  have lift : atBase base c₀=c := by cases c; simp_all [c₀,atBase]
  let t:=3+5*Nat.clog 2 x+3
  let z:=run clogCode ω c₀ t
  obtain ⟨endpc,pow,num⟩:=clog_machine ω c₀ rfl input pos cap
  obtain ⟨k,eqn,_⟩:=inline_to_halt code (by decide) (by decide) ω c₀ z ⟨t,rfl⟩ endpc
  rw [lift] at eqn
  obtain ⟨inp,out,cur⟩:=clog_io ω c₀ t
  refine ⟨atBase base z,⟨k,eqn⟩,congrArg (base+·) endpc,pow,num,inp,out,cur,
    clog_writes ω c₀ t,?_⟩
  intro a ha
  exact clog_register ω c₀ t a (by simp; omega)

end ExactPatternStream.MachineProof
end

/- Stage.PrimeSearchRAM -/
section
namespace ExactPatternStream.ImplementationProof
open DynBrooks MachineProof

namespace PrimeSearch

theorem signed_fits (k n m σ : ℕ) (hmn : m≤ n) (hn : 3≤ n) (hσ : σ≤ n^k) :
    let w:=(64*(k+2)+3)*ell n
    2*hashPrime (hashB σ m)<2^w ∧ 2*(residualPrime n m σ : ℕ)<2^w := by
  obtain ⟨small,large⟩:=seed_moduli_fit k n m σ hmn hn hσ
  have positive:=MainProof.ell_pos n
  have exponent : (64*(k+2)+2)*ell n+1≤(64*(k+2)+3)*ell n := by nlinarith
  have grow : 2^((64*(k+2)+2)*ell n+1) ≤ 2^((64*(k+2)+3)*ell n) :=
    Nat.pow_le_pow_right (by decide) exponent
  rw [pow_succ'] at grow
  exact ⟨(Nat.mul_lt_mul_of_pos_left small (by decide : 0<2)).trans_le grow,
    (Nat.mul_lt_mul_of_pos_left large (by decide : 0<2)).trans_le grow⟩

end PrimeSearch
end ExactPatternStream.ImplementationProof
end

/- Stage.ResidualPrimeBoot -/
section
namespace ExactPatternStream.ImplementationProof
open DynBrooks MachineProof

theorem residual_boot_operands (m σ n : ℕ) :
    4*(m+σ) ≤ 2*(residualPrime n m σ : ℕ) := by
  let p : ℕ := residualPrime n m σ
  change 4*(m+σ) ≤ 2*p
  by_cases small : m+σ ≤ 1
  · have pmin : 2 ≤ p := (residualPrime n m σ).property.two_le
    omega
  · let e := Nat.clog 2 (m+σ)
    have ep : 0 < e := Nat.clog_pos (by decide) (by omega)
    have xle : m+σ ≤ 2^e := Nat.le_pow_clog (by decide) _
    have expo : e+1 ≤ 4*bigL σ m := by change e+1 ≤ 4*(8*e); omega
    have bound := Nat.pow_le_pow_right (by decide : 0 < 2) expo
    rw [pow_succ] at bound
    have gt : 2^(4*bigL σ m) < p := (firstPrimeAbove_spec (x:=2^(4*bigL σ m)) (by positivity)).2.1
    omega

end ExactPatternStream.ImplementationProof
end

/- Stage.SeedParameterLog -/
section
namespace ExactPatternStream.ImplementationProof.SeedRow
open DynBrooks MachineProof

theorem run_parameter_log {Q : Program} {entry w dst x : ℕ} {prep : List Assignment}
    (code : ParameterLogAt Q entry prep dst) (ω : ℕ→BitVec w) (c : Config w) (pc : c.pc=entry)
    (arg : (regEval prep c.mem 0).toNat=x) (pos : 0 < x) (cap : 4*x < 2^w)
    (small : regCells prep ⊆ Finset.range 18) (fixed : dst < 18) :
    ∃ d,Reach Q ω c d ∧ d.pc=entry+prep.length+10 ∧
      (∀ i, 4 < i → d.mem i=Function.update (regEval prep c.mem) dst (BitVec.ofNat w (Nat.clog 2 x)) i) ∧
      d.input=c.input ∧ d.output=c.output ∧ d.coinPos=c.coinPos ∧ d.written ⊆ c.written∪Finset.range 18 := by
  let a := run Q ω c prep.length
  obtain ⟨locA,memA,inA,outA,curA,wrA⟩ := reg_circuit Q ω prep c (pc.symm ▸ code.prepare)
  change a.mem=regEval prep c.mem at memA
  obtain ⟨b,ab,locB,_,logarithm,inB,outB,curB,wrB,otherB⟩ :=
    inline_clog code.logarithm ω a (locA.trans (congrArg (·+prep.length) pc)) (by rw [memA]; exact arg) pos cap
  let d := b.assign dst (b.mem 3)
  have save : step Q ω b=d := by rw [step,locB,code.save]; simp [d]
  have reach : Reach Q ω c d := (show Reach Q ω c a from ⟨prep.length,rfl⟩).trans (ab.trans ⟨1,save⟩)
  refine ⟨d,reach,congrArg (·+1) locB,?_,inB.trans inA,outB.trans outA,curB.trans curA,?_⟩
  · intro i hi
    by_cases same : i=dst
    · subst i; simpa [d,Config.assign] using logarithm
    · simpa [d,Config.assign,Function.update_of_ne same,memA] using otherB i hi
  · have aCap : a.written ⊆ c.written∪Finset.range 18 := by
      rw [show a.written=_ from wrA]; exact Finset.union_subset Finset.subset_union_left (small.trans Finset.subset_union_right)
    have bCap := wrB.trans (Finset.union_subset aCap ((Finset.range_mono (by decide : 5 ≤ 18)).trans Finset.subset_union_right))
    exact Finset.insert_subset_iff.mpr ⟨Finset.subset_union_right (Finset.mem_range.mpr fixed),bCap⟩

end ExactPatternStream.ImplementationProof.SeedRow
end

/- Stage.SeedRowWidth -/
section
namespace ExactPatternStream.ImplementationProof.SeedRow
open MainProof HashProof

theorem width_from_headers {k n m σ : ℕ} (hm : 1≤ m) (hmn : m≤ n) (hn : 3≤ n)
    (hσ : 1≤ σ) (bound : σ≤ n^k) :
    let w:=(8*(64*(k+2)+2))*ell n
    let q:=hashQ (hashB σ m)
    2*blockLen σ m<2^w ∧ 0< q ∧ 2*q< w ∧ hashPrime (hashB σ m)≤2^q ∧ (hashPrime (hashB σ m))^2<2^w := by
  let d:=(64*(k+2)+2)*ell n
  let w:=8*d
  have width_eq : (8*(64*(k+2)+2))*ell n=w := by simp [w,d,Nat.mul_assoc]
  dsimp only
  rw [width_eq]
  have cover : 2^(4*bigL σ m)<2^d :=
    (residualPrime_bounds k n m σ hmn hn bound).1.trans (seed_moduli_fit k n m σ hmn hn bound).2
  have ll : 4*bigL σ m< d := (Nat.pow_lt_pow_iff_right (by decide : 1<2)).mp cover
  have logle : Nat.clog 2 (bigL σ m)≤ bigL σ m := Nat.clog_le_of_le_pow Nat.lt_two_pow_self.le
  obtain ⟨_,r,hs⟩:=packed_widths hσ hm
  have raw : levelBits σ m 0< w := by dsimp [w]; omega
  have node : levelBits σ m 1< w := by
    have hn:=hs 1 (by decide)
    unfold hashB at hn
    dsimp [w]; omega
  have header : m+3 ≤ 2^(ell n+1) := by rw [pow_succ]; have:=lt_pow_ell n; omega
  have bp : Nat.clog 2 (bigL σ m)>0 := by
    have a : 0< Nat.clog 2 (m+σ) := Nat.clog_pos (by decide) (by omega)
    apply Nat.clog_pos (by decide)
    unfold bigL; omega
  have b4 : 4≤ hashB σ m := by unfold hashB; omega
  have qpos : 0< hashQ (hashB σ m) := by unfold hashQ; omega
  have lo : ell n≤ d := by
    have := Nat.le_mul_of_pos_left (ell n) (show 0<64*(k+2)+2 by omega)
    exact this
  have dpos : 2≤ d := by
    have :=Nat.mul_le_mul_left (64*(k+2)+2) (ell_pos n)
    dsimp [d]; omega
  have cnt : Nat.clog 2 (σ+2)+hashB σ m+bCnt σ m+2 ≤ 2*w := by
    simp [levelBits] at raw node
    omega
  have width_bits : 2*w≤2^(d+4) := by
    have cover : d≤2^d := Nat.lt_two_pow_self.le
    dsimp [w]; rw [pow_add]; norm_num; omega
  have block : 2*blockLen σ m<2^w := calc
    _ ≤ 2 * (2^(ell n+1) * 2^(d+4)) :=
      Nat.mul_le_mul_left 2 (Nat.mul_le_mul header (cnt.trans width_bits))
    _ = 2^(1+(ell n+1)+(d+4)) := by simp only [pow_add,pow_one,Nat.mul_assoc]
    _ < _ := Nat.pow_lt_pow_right (by decide) (by dsimp [w]; omega)
  have hb : 2+hashB σ m+bCnt σ m< w := by simpa [levelBits] using node
  have both : 2*hashQ (hashB σ m)< w := by unfold hashQ; omega
  have pcap:=(prime_interval _ b4).2
  refine ⟨block,qpos,both,pcap,?_⟩
  calc
    _ ≤ (2^(hashQ (hashB σ m)))^2 := Nat.pow_le_pow_left pcap _
    _ = 2^(2*hashQ (hashB σ m)) := by rw [←pow_mul,Nat.mul_comm]
    _ < _ := Nat.pow_lt_pow_right (by decide) both

end ExactPatternStream.ImplementationProof.SeedRow
end

/- Stage.SeedParameterBounds -/
section
namespace ExactPatternStream.ImplementationProof.SeedRow
open DynBrooks MachineProof

theorem parameter_bounds {k n m σ w : ℕ} (hm : 1 ≤ m) (hmn : m ≤ n) (hn : 3 ≤ n)
    (hs : 1 ≤ σ) (bound : σ ≤ n^k) (wide : (8*(64*(k+2)+2))*ell n ≤ w) :
    let ph := hashPrime (hashB σ m)
    let pr : ℕ := residualPrime n m σ
    let L := bigL σ m
    let q := hashQ (hashB σ m)
    let g := w/(2*q)
    n < 2^w ∧ 2*pr < 2^w ∧ 2*ph < 2^w ∧ 4*(m+σ) < 2^w ∧
      4*(L+1) < 2^w ∧ 4*(σ+2) < 2^w ∧ 0 < w ∧ 2*blockLen σ m < 2^w ∧
      0 < q ∧ 2*q < w ∧ 0 < g ∧ 2*g < 2^w ∧ ph*ph < 2^w ∧ (ph*ph)^g ≤ 2^w := by
  intro ph pr L q g
  let W := (8*(64*(k+2)+2))*ell n
  have pow : 2^W ≤ 2^w := Nat.pow_le_pow_right (by decide) wide
  have minExp : (64*(k+2)+3)*ell n ≤ w := (Nat.mul_le_mul_right (ell n)
    (show 64*(k+2)+3 ≤ 8*(64*(k+2)+2) by omega)).trans wide
  have powS := Nat.pow_le_pow_right (by decide : 0 < 2) minExp
  obtain ⟨hph,hpr⟩ := PrimeSearch.signed_fits k n m σ hmn hn bound
  have rCap : 2*pr < 2^w := hpr.trans_le powS
  have pCap : 2*ph < 2^w := hph.trans_le powS
  obtain ⟨block,qpos,qFit,field,square⟩ := width_from_headers hm hmn hn hs bound
  have qword : 2*q < w := qFit.trans_le wide
  let a := Nat.clog 2 (m+σ)
  have ap : 0 < a := Nat.clog_pos (by decide) (by omega)
  have Lp : 0 < L := by change 0 < 8*a; omega
  have peak : 2^(4*L) < pr := (firstPrimeAbove_spec (x:=2^(4*L)) (by positivity)).2.1
  have cover : m+σ ≤ 2^a := Nat.le_pow_clog (by decide) _
  have two : 2 ≤ 2^a := Nat.pow_le_pow_right (by decide : 0 < 2) ap
  have shift := Nat.pow_le_pow_right (by decide : 0 < 2) (show a+3 ≤ 4*L by change a+3 ≤ 4*(8*a); omega)
  rw [pow_add] at shift
  norm_num at shift
  have sigmaFit : 4*(σ+2) < 2^w := by omega
  have powerL : L+1 ≤ 2^L := Nat.lt_two_pow_self
  have pad := Nat.pow_le_pow_right (by decide : 0 < 2) (show L+2 ≤ 4*L by omega)
  rw [pow_add] at pad
  norm_num at pad
  have logFit : 4*(L+1) < 2^w := by omega
  have ncap : n < 2^w := (MainProof.lt_pow_ell n).trans_le (Nat.pow_le_pow_right (by decide)
    ((Nat.le_mul_of_pos_left _ (show 0 < 8*(64*(k+2)+2) by omega)).trans wide))
  have denom : 0 < 2*q := by change 0 < hashQ (hashB σ m) at qpos; dsimp [q]; omega
  have gp : 0 < g := Nat.div_pos qword.le denom
  have packed : (2*q)*g ≤ w := Nat.mul_div_le _ _
  have twice : 2*g ≤ w := (Nat.mul_le_mul_right g (by omega : 2 ≤ 2*q)).trans packed
  have squareFit : ph*ph < 2^w := by simpa [ph,pow_two] using square.trans_le pow
  have capacity : (ph*ph)^g ≤ 2^w := calc
    (ph*ph)^g ≤ (((2:ℕ)^q)*2^q)^g := Nat.pow_le_pow_left (Nat.mul_le_mul field field) _
    _ = 2^((2*q)*g) := by rw [←pow_add,←pow_mul]; congr 2; omega
    _ ≤ 2^w := Nat.pow_le_pow_right (by decide) packed
  refine ⟨ncap,rCap,pCap,(residual_boot_operands m σ n).trans_lt rCap,logFit,sigmaFit,by omega,
    block.trans_le pow,qpos,qword,gp,twice.trans_lt Nat.lt_two_pow_self,squareFit,capacity⟩

end ExactPatternStream.ImplementationProof.SeedRow
end

/- Stage.SeedReservationRate -/
section
namespace ExactPatternStream.ImplementationProof.SeedRow
open PackedRAM

theorem seed_reservation_rate (k cw : ℕ) :
    ∃ C : ℕ, ∀ n m σ : ℕ, 3 ≤ n → 1 ≤ m → m ≤ n → 1 ≤ σ → σ ≤ n^k →
      let w := cw*ell n
      let q := hashQ (hashB σ m)
      let g := w/(2*q)
      ((((68*bigL σ m)/g+1)*w : ℕ) : ℝ) ≤ C*Real.logb 2 n*Real.logb 2 (Real.logb 2 n) := by
  obtain ⟨D,parameters⟩ := packed_parameter_bounds k
  obtain ⟨H,wordCost⟩ := MainProof.one_word_cost
  refine ⟨272*D*D+cw*H,?_⟩
  intro n m σ hn hm lengths symbol alphabet w q g
  let bits := 68*bigL σ m
  have groupCost : (bits/g+1)*w ≤ 4*q*bits+w := by
    by_cases hq : 0 < q
    · by_cases enough : 2*q ≤ w
      · exact (word_groups 1 q w bits hq enough (Nat.one_le_two_pow)).2.2.2
      · have zero : g=0 := Nat.div_eq_of_lt (by omega)
        simp [zero]
    · have zero : g=0 := by simp [g,show q=0 by omega]
      simp [zero]
  obtain ⟨big,hash,_⟩ := parameters n m σ hn hm lengths symbol alphabet
  have field : q ≤ hashB σ m := Nat.div_le_self _ _
  let x := Real.logb 2 n
  let y := Real.logb 2 x
  have qbound : (q:ℝ) ≤ (D:ℝ)*y := (show (q:ℝ) ≤ (hashB σ m:ℝ) by exact_mod_cast field).trans hash
  have prod := mul_le_mul big qbound (Nat.cast_nonneg q) ((Nat.cast_nonneg _).trans big)
  have work : (w:ℝ) ≤ (cw:ℝ)*((H:ℝ)*x*y) := by
    simpa only [w,Nat.cast_mul] using mul_le_mul_of_nonneg_left (wordCost n hn) (Nat.cast_nonneg cw)
  have charge : (((bits/g+1)*w : ℕ):ℝ) ≤ (4:ℝ)*q*(68*(bigL σ m:ℝ))+w := by
    exact_mod_cast groupCost
  apply charge.trans
  push_cast
  change (4:ℝ)*q*(68*(bigL σ m:ℝ))+w ≤ (272*(D:ℝ)*D+cw*H)*x*y
  change (bigL σ m:ℝ)*q ≤ ((D:ℝ)*x)*((D:ℝ)*y) at prod
  linarith only [show 272*((bigL σ m:ℝ)*q) ≤ 272*(((D:ℝ)*x)*((D:ℝ)*y)) from
    mul_le_mul_of_nonneg_left prod (by norm_num),work]

end ExactPatternStream.ImplementationProof.SeedRow
end

/- Stage.PatternPhaseRAM -/
section
namespace ExactPatternStream.MachineProof
open DynBrooks

theorem pattern_phase_dispatch {w base again finish : ℕ} {Q : Program}
    (code : ∀ i < 4, Q[base+i]? = (patternPhaseCode again finish)[i]?)
    (ω : ℕ → BitVec w) (c : Config w) (pc : c.pc = base)
    (unit : (c.mem 8).toNat = 1) (remaining : ℕ) (count : (c.mem 172).toNat = remaining)
    (positive : 0 < remaining) (cap : 2*remaining < 2^w) :
    let t := if remaining = 1 then 3 else 4
    let d := run Q ω c t
    d.pc = (if remaining = 1 then finish else again) ∧
    (d.mem 172).toNat = remaining-1 ∧ d.input = c.input ∧
    d.output = c.output ∧ d.coinPos = c.coinPos ∧
    (∀ r, r ≠ 172 → r ≠ 173 → d.mem r = c.mem r) ∧
    d.written = insert 173 (insert 172 c.written) := by
  have fetch0 : Q[base]? = some (.sub 172 172 8) := by simpa [patternPhaseCode] using code 0 (by decide)
  have fetch1 : Q[base+1]? = some (.sub 173 172 8) := code 1 (by decide)
  have fetch2 : Q[base+2]? = some (.bltz 173 finish) := code 2 (by decide)
  have fetch3 : Q[base+3]? = some (.jmp again) := code 3 (by decide)
  let x := c.mem 172-c.mem 8
  have xval : x.toNat = remaining-1 := by
    change (c.mem 172-c.mem 8).toNat = _
    rw [BitVec.toNat_sub_of_le (by rw [BitVec.le_def,count,unit]; omega),count,unit]
  have sign : (x-c.mem 8).msb = decide (remaining=1) := by
    rw [signed_compare _ _ (by omega) (by omega),xval,unit]
    have eq : remaining-1 < 1 ↔ remaining = 1 := by omega
    simp only [eq]
  let a := c.assign 172 x
  let b := a.assign 173 (x-c.mem 8)
  have first : step Q ω c = a := by simp [step,pc,fetch0,a,x]
  have apc : a.pc = base+1 := by simp [a,Config.assign,pc]
  have second : step Q ω a = b := by
    rw [step,apc,fetch1]
    simp [a,b,Config.assign]
  have bpc : b.pc = base+2 := by simp [a,b,Config.assign,pc,Nat.add_assoc]
  have test : (b.mem 173).msb = decide (remaining=1) := by
    simpa [a,b,Config.assign] using sign
  have pair : run Q ω c 2 = b := by
    change run Q ω c (1+1) = _
    rw [run_succ,run_succ,run_zero,first,second]
  have writes (r : ℕ) (h₁ : r ≠ 172) (h₂ : r ≠ 173) : b.mem r=c.mem r := by
    simp [a,b,Config.assign,Function.update_of_ne h₁,Function.update_of_ne h₂]
  have val : (b.mem 172).toNat = remaining-1 := by simpa [a,b,Config.assign] using xval
  dsimp only
  by_cases last : remaining=1
  · rw [if_pos last,if_pos last,show (3:ℕ)=2+1 from rfl,run_succ,pair]
    simp [step,bpc,fetch2,test,last]
    exact ⟨by simpa [last] using val,rfl,rfl,rfl,writes,rfl⟩
  · let e := {b with pc := base+3}
    have third : step Q ω b = e := by
      simp [step,bpc,fetch2,test,last,e,Nat.add_assoc]
    have fourth : step Q ω e = {b with pc := again} := by
      simp [step,e,fetch3]
    rw [if_neg last,if_neg last,show (4:ℕ)=(2+1)+1 from rfl,run_succ,run_succ,pair,third,fourth]
    exact ⟨rfl,val,rfl,rfl,rfl,writes,rfl⟩

end ExactPatternStream.MachineProof
end

/- Stage.OutputClock -/
section
namespace ExactPatternStream.OutputClock
open DynBrooks MachineProof

theorem width_cap (n : ℕ) : 4*n < 2^(4*ell n) := by
  have h := MainProof.lt_pow_ell n
  have hp := MainProof.ell_pos n
  have e : 4 ≤ 2^(3*ell n) := by
    exact Nat.pow_le_pow_right (n:=2) (by decide) (by omega : 2 ≤ 3*ell n)
  calc
    _ < 4*2^(ell n) := Nat.mul_lt_mul_of_pos_left h (by decide)
    _ ≤ 2^(3*ell n)*2^(ell n) := Nat.mul_le_mul_right _ e
    _ = _ := by rw [←pow_add]; congr 1; omega

end ExactPatternStream.OutputClock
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

/- Stage.TrainedParentArena -/
section
namespace ExactPatternStream.ImplementationProof
open DynBrooks MachineProof PackedRAM CounterProof SoundProof OnlineReport HashProof SeedRow

theorem trained_parent_space (k cw : ℕ) : ∃ K : ℕ, ∀ {σ : ℕ} (P T : List (Fin σ))
    (seed : Seeds σ P.length),1≤ P.length → P.length≤ T.length → 3≤ T.length → σ≤ T.length^k →
    ∀ height,height≤ topIndex (seededBuild P T seed) → ∀ c : Config (cw*ell T.length),
      c.written⊆trainedParentArena (cw*ell T.length) σ P.length T.length (seededBuild P T seed) height →
      (spaceBits (cw*ell T.length) c:ℝ)≤ K*Real.logb 2 T.length*Real.logb 2 (Real.logb 2 T.length) := by
  obtain ⟨S,reserve⟩:=seed_reservation_rate k cw
  obtain ⟨E,records⟩:=count_records_rate k
  obtain ⟨H,word⟩:=MainProof.one_word_cost
  refine ⟨S+E+516*cw*H,?_⟩
  intro σ P T seed hm mn hn alphabet height live c inside
  let n:=T.length
  let m:=P.length
  let w:=cw*ell n
  let pairs:=68*bigL σ m
  let g:=w/(2*hashQ (hashB σ m))
  let bits:=trainedHeapBits σ m n (seededBuild P T seed) height
  have σpos : 1≤ σ:=lt_of_le_of_lt (Nat.zero_le _) (P[0]'hm).isLt
  have hs:=reserve n m σ hn hm mn σpos alphabet
  have hr:=records P T seed hn hm mn alphabet height live
  change (bits:ℝ)≤ _ at hr
  have hw:=mul_le_mul_of_nonneg_left (word n hn) (Nat.cast_nonneg (516*cw))
  have charge:=guarded_arena_charge (c:=c) inside
  change spaceBits w c≤(pairs/g+1)*w+bits+516*w at charge
  calc
    _ ≤ (((pairs/g+1)*w+bits+516*w:ℕ):ℝ) := by exact_mod_cast charge
    _ ≤ _ := by
      change (((pairs/g+1)*w:ℕ):ℝ)≤ _ at hs
      dsimp only [w,n] at hs hr hw ⊢
      push_cast at hs hr hw ⊢
      linarith only [hs,hr,hw]

end ExactPatternStream.ImplementationProof
end

/- Stage.ReservedLabelBit -/
section
namespace ExactPatternStream.MachineProof

theorem reserved_label_bit {w : Nat} (bits : List Bool) (room : bits.length < w) :
    (BitVec.ofBoolListBE bits).setWidth w ≠ BitVec.ofNat w (2^bits.length) := by
  intro eq
  have equal := congrArg BitVec.toNat eq
  rw [BitVec.toNat_setWidth_of_le (Nat.le_of_lt room),BitVec.toNat_ofNat,
    Nat.mod_eq_of_lt (Nat.pow_lt_pow_right (by decide : 1<2) room)] at equal
  exact Nat.ne_of_lt (BitVec.ofBoolListBE bits).isLt equal

end ExactPatternStream.MachineProof
end

/- Stage.TerminalLabelWord -/
section
namespace ExactPatternStream.MachineProof
open SoundProof

theorem default_label_is_raw_zero : (default : Label) = .raw 0 := rfl

theorem terminal_fallback_eq_iff {w σ m i : ℕ} {x : Label}
    (alphabet : 0 < σ) (legal : Coded σ m i x) (room : levelBits σ m i < w) :
    packedLabelWord w σ m i x = terminalFallbackWord w σ m i ↔ x = default := by
  rw [default_label_is_raw_zero]
  cases i with
  | zero =>
    have rootWord : packedLabelWord w σ m 0 (.raw 0) = terminalFallbackWord w σ m 0 := by
      rw [packed_raw_label w σ m 0 alphabet]
      rfl
    rw [←rootWord]
    exact packed_label_eq_iff legal (.raw alphabet) room.le
  | succ i =>
    have notRaw : x ≠ .raw 0 := by
      rintro rfl
      cases legal
    have width : (codeLabel σ m (i+1) x).length < w :=
      (code_width legal).trans_lt room
    have different := reserved_label_bit (codeLabel σ m (i+1) x) width
    simp [terminalFallbackWord,packedLabelWord,code_width legal,notRaw] at different ⊢
    exact different

end ExactPatternStream.MachineProof
end

/- Stage.TerminalProbeDomain -/
section
namespace ExactPatternStream.MachineProof
open CompletenessProof SoundProof OnlineReport

theorem terminal_probe_label_domain {σ : ℕ} (P T : List (Fin σ)) (seed : Seeds σ P.length)
    (hm : 1≤ P.length) :
    let B := seededBuild P T seed
    let h := topIndex B
    let L := lvl B h
    (L.c=0 → terminalSymbol L=default) ∧
    (L.c≠0 → Coded σ P.length h (terminalSymbol L) ∧ terminalSymbol L≠.marker h) := by
  intro B h L
  have count : L.c=L.P.length-1 := terminal_run (seededF seed) (rawStr P) (rawStr T)
  have coded := (levels_coded P T seed hm h le_rfl).1
  have clean := (reachable_shape (seededF seed) (rawStr P) (rawStr T) h le_rfl).1.noMarkers h
  change Label.marker h∉labels L.P at clean
  have len : (labels L.P).length=L.P.length := List.length_map ..
  constructor
  · intro zero
    have small : (labels L.P).length≤1 := by omega
    simp [terminalSymbol,List.getD_eq_getElem?_getD,List.getElem?_eq_none small]
  · intro nz
    have pos : 1< L.P.length := by omega
    have eql : terminalSymbol L=(L.P[1]).label := by
      simp [terminalSymbol,labels,List.getD_eq_getElem?_getD,List.getElem?_eq_getElem pos]
    rw [eql]
    refine ⟨coded _ (List.getElem_mem pos),?_⟩
    intro marker
    apply clean
    exact List.mem_map.mpr ⟨L.P[1],List.getElem_mem pos,marker⟩

private theorem lemma92TerminalProbeDomain_nonroot_ne_default {σ m i : ℕ} {x : Label} (legal : Coded σ m i x)
    (positive : i≠0) : x≠default := by
  rw [default_label_is_raw_zero]
  intro eq
  subst x
  cases legal
  exact positive rfl

theorem terminal_probe_comparison {w σ : ℕ} (P T : List (Fin σ)) (seed : Seeds σ P.length)
    (hm : 1≤ P.length) {x : Label} :
    let B := seededBuild P T seed
    let h := topIndex B
    let L := lvl B h
    Coded σ P.length h x → levelBits σ P.length h< w →
      (packedLabelWord w σ P.length h x=terminalProbeWord w σ P.length h L ↔ x=terminalSymbol L) := by
  intro B h L legal room
  obtain ⟨missing,learned⟩ := terminal_probe_label_domain P T seed hm
  by_cases zero : L.c=0
  · have positive : 0< σ := lt_of_le_of_lt (Nat.zero_le _) (P[0]'hm).isLt
    have absent : terminalSymbol L=default := missing zero
    by_cases root : h=0
    · simpa only [terminalProbeWord,if_pos zero,if_pos root,absent,terminalFallbackWord] using
        terminal_fallback_eq_iff positive legal room
    · have foreign := lemma92TerminalProbeDomain_nonroot_ne_default legal root
      have wide : (codeLabel σ P.length h x).length< w := (code_width legal).trans_lt room
      have distinct : packedLabelWord w σ P.length h x≠BitVec.allOnes w := by
        intro eq
        have bit := congrArg (fun v : BitVec w => v.getLsbD (codeLabel σ P.length h x).length) eq
        simp [packedLabelWord,BitVec.getLsbD_setWidth,BitVec.getLsbD_ofBoolListBE,wide] at bit
      simp only [terminalProbeWord,if_pos zero,if_neg root,absent,distinct,foreign]
  · simpa only [terminalProbeWord,if_neg zero] using packed_label_eq_iff legal (learned zero).1 room.le

end ExactPatternStream.MachineProof
end

/- Stage.TerminalReportingWidth -/
section
namespace ExactPatternStream.MachineProof
open CompletenessProof SoundProof

theorem terminal_reporting_width {σ : ℕ} (k w : ℕ) (P T : List (Fin σ))
    (seed : Seeds σ P.length) (hm : 1≤ P.length) (hmn : P.length≤ T.length)
    (small : T.length≤2*P.length) (hn : 3≤ T.length) (alphabet : σ≤ T.length^k)
    (enough : (2*(64*(k+1)+33)+4)*ell T.length≤ w) :
    let B := seededBuild P T seed
    let h := topIndex B
    levelBits σ P.length h< w ∧ (lvl B h).c+1<2^w := by
  intro B h
  let D := 2*(64*(k+1)+33)
  change (D+4)*ell T.length≤ w at enough
  rw [Nat.add_mul] at enough
  have positive := MainProof.ell_pos T.length
  have nonempty : 1≤ σ := Nat.lt_of_le_of_lt (Nat.zero_le _) (P[0]'hm).isLt
  have label := seeded_label_word_fits k T.length P.length σ h hmn hn small nonempty alphabet
  change levelBits σ P.length h≤ D*ell T.length at label
  have wide : 4*ell T.length≤ w := by omega
  have clock := (OutputClock.width_cap T.length).trans_le (Nat.pow_le_pow_right (by decide) wide)
  have size := (dimensions (seededF seed) (rawStr P) (rawStr T) h le_rfl).2.2
  change (lvl B h).P.length≤(rawStr P).length+1 at size
  simp only [rawStr,List.length_map] at size
  have count : (lvl B h).c=(lvl B h).P.length-1 :=
    terminal_run (seededF seed) (rawStr P) (rawStr T)
  exact ⟨by omega,by omega⟩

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

/- Stage.ReportInitRAM -/
section
namespace ExactPatternStream.MachineProof
open DynBrooks ImplementationProof OnlineReport

private theorem lemma92ReportInitRAM_initialize_words {w : ℕ} (m : ℕ → BitVec w) (unit : m 8 = 1) :
    let d := regEval reporterInitOps m
    d 2 = m 1 ∧ d 4 = 0 ∧ d 5 = m 30 ∧ d 17 = 0 ∧ d 18 = 0 ∧
    d 16 = eqWord (m 3) 0 * eqWord (m 19) 0 * eqWord (m 20) 0 * m 30 := by
  simp [regEval,reporterInitOps,eqOps,eqWord,Assignment.apply,RegOp.eval,Function.update,unit]

private theorem lemma92ReportInitRAM_init_bit_mul {w : ℕ} (x y : Bool) :
    bitWord w x * bitWord w y = bitWord w (x && y) := by
  cases x <;> cases y <;> simp [bitWord]

theorem report_initialize {w p c : ℕ} [NeZero p] (Q : Program) (ω : ℕ → BitVec w)
    (z : Config w) (pat : ℕ × ZMod p) (u : Label) (first : Bool)
    (code : ∀ i < reporterInitOps.length,Q[z.pc+i]? = reporterInitOps[i]?.map Assignment.instr)
    (fstLevel : z.mem 30 = bitWord w first) (count : (z.mem 3).toNat = c) (unit : z.mem 8 = 1)
    (patLen : (z.mem 19).toNat = pat.1) (patVal : (z.mem 20).toNat = pat.2.val) :
    let d := run Q ω z reporterInitOps.length
    let r := bareInit pat u (triggerStart c first)
    d.pc = z.pc+reporterInitOps.length ∧ d.input = z.input ∧ d.output = z.output ∧
    d.coinPos = z.coinPos ∧ d.written = z.written ∪ regCells reporterInitOps ∧
    d.mem 2 = d.mem 1 ∧ (d.mem 4).toNat = r.run.1.val ∧ d.mem 5 = bitWord w r.run.2 ∧
    (d.mem 17).toNat = r.digest.1 ∧ (d.mem 18).toNat = r.digest.2.val ∧
    d.mem 16 = bitWord w r.hit ∧
    (∀ j, j ∉ regCells reporterInitOps → d.mem j = z.mem j) := by
  obtain ⟨loc,mem,inp,out,coin,writes⟩ := reg_circuit Q ω reporterInitOps z code
  obtain ⟨copy,runLen,boundary,length,value,flag⟩ := lemma92ReportInitRAM_initialize_words z.mem unit
  have zero : (0 : BitVec w).toNat = 0 := rfl
  have countZero : z.mem 3 = 0 ↔ c = 0 := by rw [BitVec.toNat_eq,count,zero]
  have lengthZero : z.mem 19 = 0 ↔ pat.1 = 0 := by rw [BitVec.toNat_eq,patLen,zero]
  have valueZero : z.mem 20 = 0 ↔ pat.2 = 0 := by
    rw [BitVec.toNat_eq,patVal,zero]
    have residueZero : (0 : ZMod p).val = 0 := ZMod.val_zero
    exact ⟨fun h => ZMod.val_injective p (h.trans residueZero.symm),
      fun h => (congrArg ZMod.val h).trans residueZero⟩
  have keep (j : ℕ) (out : j ∉ regCells reporterInitOps) :
      (run Q ω z reporterInitOps.length).mem j = z.mem j := by
    rw [mem]
    exact regEval_preserves _ _ _ out
  dsimp only
  refine ⟨loc,inp,out,coin,writes,?_,?_,?_,?_,?_,?_,keep⟩
  · rw [keep 1 (by decide),mem,copy]
  · rw [mem,runLen]
    rfl
  · rw [mem,boundary,fstLevel]
    rfl
  · rw [mem,length]
    rfl
  · rw [mem,value]
    simp [bareInit]
  · rw [mem,flag,fstLevel]
    simp only [eqWord_correct,countZero,lengthZero,valueZero,lemma92ReportInitRAM_init_bit_mul]
    rcases pat with ⟨n,v⟩
    cases first <;> by_cases zero : c = 0 <;> by_cases empty : n = 0 <;> by_cases zeroVal : v = 0 <;>
      simp [bareInit,triggerStart,startScan,zero,empty,zeroVal,eq_comm]

end ExactPatternStream.MachineProof
end

/- Stage.ReporterInvariant -/
section
namespace ExactPatternStream.MachineProof
open DynBrooks ImplementationProof OnlineReport

private theorem ReporterParameters.congrOn {w p c : ℕ} {a : ZMod p} {pat : ℕ × ZMod p}
    {u : Label} {src dst : ℕ → BitVec w} (h : ReporterParameters c a pat u src)
    (safe : ∀ j ∈ reporterParameterCells,dst j = src j) : ReporterParameters c a pat u dst :=
  ⟨(safe 3 (by decide)).trans h.count,(safe 6 (by decide)).trans h.alpha,
    (safe 8 (by decide)).trans h.unit,
    (congrArg BitVec.toNat (safe 19 (by decide))).trans h.targetSize,
    (congrArg BitVec.toNat (safe 20 (by decide))).trans h.targetValue,
    (congrArg BitVec.toNat (safe 26 (by decide))).trans h.base,
    (congrArg BitVec.toNat (safe 27 (by decide))).trans h.prime⟩

set_option maxHeartbeats 2000000 in

theorem initialize_reporter_memory {w p c : ℕ} [NeZero p] (Q : Program) (ω : ℕ → BitVec w)
    (z : Config w) (a : ZMod p) (pat : ℕ × ZMod p) (u : Label) (first : Bool)
    (code : ∀ i < reporterInitOps.length,Q[z.pc+i]? = reporterInitOps[i]?.map Assignment.instr)
    (fstLevel : z.mem 30 = bitWord w first) (countFits : c+1 < 2^w)
    (h : ReporterParameters c a pat u z.mem) :
    let d := run Q ω z reporterInitOps.length
    ReporterResult z d (z.pc+reporterInitOps.length) z.input (regCells reporterInitOps) a pat u
      (bareInit pat u (triggerStart c first)) ∧ d.mem 2 = d.mem 1 := by
  have count : (z.mem 3).toNat = c := by
    rw [h.count,BitVec.toNat_ofNat,Nat.mod_eq_of_lt (by omega)]
  obtain ⟨pc,inp,out,coins,wr,copy,runLen,boundary,len,val,hit,keep⟩ :=
    report_initialize Q ω z pat u first code fstLevel count h.unit h.targetSize h.targetValue
  have params := h.congrOn (fun j hj => keep j
    ((Finset.disjoint_left.mp (by decide : Disjoint reporterParameterCells (regCells reporterInitOps))) hj))
  refine ⟨⟨pc,inp,out,coins,fun j hj => wr ▸ hj,keep,
    ⟨params,?_,boundary,hit,len,val,Nat.zero_le _⟩⟩,copy⟩
  apply BitVec.eq_of_toNat_eq
  have fits : (bareInit pat u (triggerStart c first)).run.1.val < 2^w := by
    change (triggerStart c first).1.val < 2^w
    have bound := (triggerStart c first).1.isLt
    omega
  rw [BitVec.toNat_ofNat,Nat.mod_eq_of_lt fits]
  exact runLen

end ExactPatternStream.MachineProof
end

/- Stage.TextLaneClear -/
section
namespace ExactPatternStream.MachineProof
open DynBrooks PackedRAM HashProof

private theorem lemma92TextLaneClear_clearSite {Q : Program} {e : ℕ}
    (placed : ∀ k<35, Q[e+k]?=(textClearCode e)[k]?) :
    Q[e]?=some (.sub 24 24 23) ∧ Q[e+1]?=some (.bltz 24 (e+35)) ∧
    SeedClearAt Q (e+2) ∧ Q[e+33]?=some (.add 20 20 23) ∧ Q[e+34]?=some (.jmp e) := by
  refine ⟨?_,placed 1 (by decide),?_,placed 33 (by decide),placed 34 (by decide)⟩
  · have atZero:=placed 0 (by decide)
    rw [Nat.add_zero] at atZero;exact atZero
  constructor
  · intro k hk;rw [Nat.add_assoc,placed (2+k) (by omega)];interval_cases k <;> rfl
  · intro k hk;rw [Nat.add_assoc, Nat.add_assoc,placed (2+(5+k)) (by omega)]; interval_cases k <;> rfl

private theorem lemma92TextLaneClear_clearBranch {Q : Program} {w e stop k : ℕ} (ω : ℕ→BitVec w) (c : Config w)
    (pc : c.pc=e) (sub : Q[e]?=some (.sub 24 24 23))
    (branch : Q[e+1]?=some (.bltz 24 stop)) (one : c.mem 23=1)
    (count : (c.mem 24).toNat=k) (hw : 0< w) (small : 2*k<2^w) :
    let d:=run Q ω c 2
    d.pc=(if k=0 then stop else e+2) ∧ d.input=c.input ∧ d.output=c.output ∧ d.coinPos=c.coinPos ∧
    d.mem 24=c.mem 24-1 ∧ (∀ r,r≠24 → d.mem r=c.mem r) ∧ d.written=insert 24 c.written := by
  let b:=c.assign 24 (c.mem 24-1)
  have fst : step Q ω c=b := by simp [step,pc,sub,one,b]
  have p : b.pc=e+1 := by simp [b,Config.assign,pc]
  have bit : (b.mem 24).msb=decide (k=0) := by
    simp only [b,Config.assign,Function.update_self]
    rw [header_zero_test hw _ (by rwa [count]),count]
  have endStep : step Q ω b={b with pc:=if k=0 then stop else e+2} := by
    by_cases z : k=0 <;> simp [step,p,branch,bit,z]
  have done : run Q ω c 2={b with pc:=if k=0 then stop else e+2} := by
    change step Q ω (step Q ω c)=_;rw [fst,endStep]
  dsimp only
  rw [done]
  refine ⟨rfl,rfl,rfl,rfl,?_,?_,rfl⟩
  · simp [b,Config.assign]
  · intro r hr;exact Function.update_of_ne hr _ _

private theorem lemma92TextLaneClear_clearNext {Q : Program} {w e off : ℕ} (ω : ℕ→BitVec w) (c : Config w)
    (pc : c.pc=e+33) (inc : Q[e+33]?=some (.add 20 20 23))
    (jump : Q[e+34]?=some (.jmp e)) (one : c.mem 23=1)
    (pos : (c.mem 20).toNat=off) (small : off+1<2^w) :
    let d:=run Q ω c 2
    d.pc=e ∧ d.input=c.input ∧ d.output=c.output ∧ d.coinPos=c.coinPos ∧
    (d.mem 20).toNat=off+1 ∧ (∀ r,r≠20 → d.mem r=c.mem r) ∧ d.written=insert 20 c.written := by
  let b:=c.assign 20 (c.mem 20+1)
  have fst : step Q ω c=b := by simp [step,pc,inc,one,b]
  have p : b.pc=e+34 := by simp [b,Config.assign,pc]
  have done : run Q ω c 2={b with pc:=e} := by
    change step Q ω (step Q ω c)=_;rw [fst];simp [step,p,jump]
  dsimp only
  rw [done]
  refine ⟨rfl,rfl,rfl,rfl,?_,?_,rfl⟩
  · have hw : 0< w := by cases w with
                        | zero => simp at small
                        | succ n => omega
    have u : (1:BitVec w).toNat=1:=BitVec.toNat_one hw
    simp only [b,Config.assign,Function.update_self,BitVec.toNat_add,pos,u,
      Nat.mod_eq_of_lt small]
  · intro r hr;exact Function.update_of_ne hr _ _

private theorem lemma92TextLaneClear_clearCells {w base limit off : ℕ} (hw : 0< w) (h : off≤ limit) :
    putFieldCells base off w ⊆ Finset.range 25 ∪ guardedRecordArea base limit w := by
  obtain ⟨x,y⟩ := record_guard_write (base:=base) hw h
  apply Finset.union_subset
  · exact (Finset.range_mono (by decide : 16≤25)).trans Finset.subset_union_left
  · exact (Finset.insert_subset x (Finset.singleton_subset_iff.mpr y)).trans Finset.subset_union_right

theorem clear_text_range {Q : Program} {w e base limit : ℕ}
    (placed : ∀ k<35,Q[e+k]?=(textClearCode e)[k]?) (ω : ℕ→BitVec w)
    (hw : 0< w) (safe : 25≤ base) (wordEnd : limit<2^w) (address : base+limit/w+1<2^w)
    (length off : ℕ) (c : Config w) (pc : c.pc=e) (pos : (c.mem 20).toNat=off)
    (word : (c.mem 21).toNat=w) (heap : (c.mem 22).toNat=base) (one : c.mem 23=1)
    (count : (c.mem 24).toNat=length) (small : 2*length<2^w) (inside : off+length≤ limit) :
    ∃ t,let z:=run Q ω c t
      z.pc=e+35 ∧ z.input=c.input ∧ z.output=c.output ∧ z.coinPos=c.coinPos ∧
      (∀ j, readBit z.mem base j=if off≤ j ∧ j< off+length then false else readBit c.mem base j) ∧
      (∀ r, 21≤ r → r≠24 → r< base → z.mem r=c.mem r) ∧
      ∀ s≤ t,(run Q ω c s).written ⊆ c.written ∪ (Finset.range 25 ∪ guardedRecordArea base limit w) := by
  obtain ⟨sub,br,site,inc,jump⟩:=lemma92TextLaneClear_clearSite placed
  let arena:=Finset.range 25 ∪ guardedRecordArea base limit w
  have in20 : 20∈arena:=Finset.mem_union_left _ (by decide : 20∈Finset.range 25)
  have in24 : 24∈arena:=Finset.mem_union_left _ (by decide : 24∈Finset.range 25)
  induction length generalizing off c with
  | zero =>
    obtain ⟨loc,ii,oo,cc,_,same,used⟩:=lemma92TextLaneClear_clearBranch ω c pc sub br one count hw small
    refine ⟨2,by simpa using loc,ii,oo,cc,?_,?_,?_⟩
    · intro j
      rw [if_neg (by omega)]
      unfold readBit
      rw [same _ (by have h:=Nat.le_add_right base (j/w);omega)]
    · exact fun r _ h _=> same r h
    · intro s hs
      apply (run_written_mono Q ω c hs).trans
      rw [used];exact Finset.insert_subset (Finset.mem_union_right _ in24) Finset.subset_union_left
  | succ k ih =>
    let b:=run Q ω c 2
    let f:=run Q ω b 31
    let a:=run Q ω f 2
    obtain ⟨pB,bi,bo,bc,subWord,keepB,useB⟩:=lemma92TextLaneClear_clearBranch ω c pc sub br one count hw small
    have locB : b.pc=e+2:=by simpa using pB
    have mask : base+off/w+1<2^w := (Nat.add_le_add_right (Nat.add_le_add_left
      (Nat.div_le_div_right (by omega : off≤ limit)) base) 1).trans_lt address
    obtain ⟨pf,bits,fi,fo,fc,keepF,useF⟩:=clear_projection_slot (width:=1) site ω b locB
      ((congrArg BitVec.toNat (keepB 20 (by decide))).trans pos)
      ((congrArg BitVec.toNat (keepB 21 (by decide))).trans word)
      ((congrArg BitVec.toNat (keepB 22 (by decide))).trans heap)
      (by rw [keepB 23 (by decide),one];exact BitVec.toNat_one hw) hw (by omega) (by omega) mask
    have kf (r : ℕ) (lo : 16≤ r) (hi : r< base) : f.mem r=b.mem r := keepF r lo hi
    obtain ⟨pa,ai,ao,ac,newPos,keepA,useA⟩:=lemma92TextLaneClear_clearNext ω f pf inc jump
      ((kf 23 (by decide) (by omega)).trans ((keepB 23 (by decide)).trans one))
      ((congrArg BitVec.toNat ((kf 20 (by decide) (by omega)).trans (keepB 20 (by decide)))).trans pos)
      (by omega)
    have same (r : ℕ) (lo : 21≤ r) (ne : r≠24) (hi : r< base) : a.mem r=c.mem r :=
      (keepA r (by omega)).trans ((kf r (by omega) hi).trans (keepB r ne))
    have rem : (a.mem 24).toNat=k := by
      rw [keepA 24 (by decide),kf 24 (by decide) (by omega),subWord]
      have v : c.mem 24=BitVec.ofNat w (k+1) := by rw [←count]; simp
      rw [v,show (1:BitVec w)=BitVec.ofNat w 1 from rfl,
        BitVec.ofNat_sub_ofNat_of_le _ _ (by omega) (by omega),BitVec.toNat_ofNat]
      simp [Nat.mod_eq_of_lt (by omega : k<2^w)]
    obtain ⟨u,pz,zi,zo,zc,last,keepZ,wZ⟩ := ih (off+1) a pa newPos
      ((congrArg BitVec.toNat (same 21 (by decide) (by decide) (by omega))).trans word)
      ((congrArg BitVec.toNat (same 22 (by decide) (by decide) (by omega))).trans heap)
      ((same 23 (by decide) (by decide) (by omega)).trans one) rem (by omega) (by omega)
    have chain : run Q ω c ((2+31+2)+u)=run Q ω a u:=by
      rw [run_add,run_add,run_add]
    refine ⟨(2+31+2)+u,?_⟩
    dsimp only
    rw [chain]
    refine ⟨pz,zi.trans (ai.trans (fi.trans bi)),zo.trans (ao.trans (fo.trans bo)),
      zc.trans (ac.trans (fc.trans bc)),?_,fun r lo ne hi=>(keepZ r lo ne hi).trans (same r lo ne hi),?_⟩
    · intro j
      have h : base≤ base+j/w:=Nat.le_add_right .. 
      have eA : readBit a.mem base j=readBit f.mem base j := by unfold readBit;rw [keepA _ (by omega)]
      have eB : readBit b.mem base j=readBit c.mem base j := by unfold readBit;rw [keepB _ (by omega)]
      rw [last j,eA,bits j,eB]
      split_ifs <;> (first | rfl | omega)
    · intro s hs
      apply (run_written_mono Q ω c hs).trans
      rw [chain]
      have ub : b.written⊆c.written∪arena := by rw [useB]; exact Finset.insert_subset (Finset.mem_union_right _ in24) Finset.subset_union_left
      have uf : f.written⊆c.written∪arena := (useF 31 le_rfl).trans
        (Finset.union_subset ub ((lemma92TextLaneClear_clearCells hw (by omega : off≤ limit)).trans Finset.subset_union_right))
      have ua : a.written⊆c.written∪arena := by rw [useA];exact Finset.insert_subset (Finset.mem_union_right _ in20) uf
      exact (wZ u le_rfl).trans (Finset.union_subset ua Finset.subset_union_right)

end ExactPatternStream.MachineProof
end

/- Stage.SweepPassStore -/
section
namespace ExactPatternStream.MachineProof
open DynBrooks ImplementationProof PackedRAM HashProof

theorem sweep_pass_store {Q : Program} {w g c base pos : ℕ} (ω : ℕ→BitVec w)
    (cfg : Config w) (q : TriggerState c) (r : ℕ)
    (site : ∀ j< sweepStoreCode.length,Q[cfg.pc+j]?=sweepStoreCode[j]?)
    (len : cfg.mem 4=BitVec.ofNat w q.1.val) (active : cfg.mem 5=bitWord w q.2)
    (remaining : cfg.mem 23=BitVec.ofNat w r)
    (depth : (cfg.mem 24).toNat=g) (ww : (cfg.mem 25).toNat=w)
    (heap : (cfg.mem 26).toNat=base) (offset : (cfg.mem 27).toNat=pos)
    (fit : 3*g+1≤ w) (safe : 28≤ base) (cap : base+pos/w+1<2^w) :
    let z:=run Q ω cfg sweepStoreCode.length
    let val:=sweepControlWord w g q.1.val q.2 r
    z.pc=cfg.pc+sweepStoreCode.length ∧ z.input=cfg.input ∧ z.output=cfg.output ∧
    z.coinPos=cfg.coinPos ∧ z.mem 21=cfg.mem 21 ∧ z.mem 22=cfg.mem 22 ∧
    (∀ j,16≤ j → j< base → z.mem j=cfg.mem j) ∧
    (∀ j,readBit z.mem base j=if pos≤ j ∧ j< pos+(3*g+1) then val.getLsbD (j-pos) else readBit cfg.mem base j) ∧
    ∀ t≤ sweepStoreCode.length,(run Q ω cfg t).written⊆cfg.written∪putFieldCells base pos w := by
  have code (j : ℕ) (hj : j< sweepStoreArgs.length) :
      Q[cfg.pc+j]?=sweepStoreArgs[j]?.map Assignment.instr := by
    rw [site j (by change j<37;change j<11 at hj;omega),sweepStoreCode,
      List.getElem?_append_left (by simpa using hj : j<(sweepStoreArgs.map Assignment.instr).length),
      List.getElem?_map]
  let a:=run Q ω cfg 11
  obtain ⟨pcA,memA,inA,outA,coA,wA⟩:=reg_circuit Q ω sweepStoreArgs cfg code
  change a.mem=regEval sweepStoreArgs cfg.mem at memA
  have pcA' : a.pc=cfg.pc+11:=pcA
  have next (j : ℕ) (hj : j<26) : Q[a.pc+j]?=putFieldCode[j]? := by
    rw [pcA',Nat.add_assoc,site (11+j) (by change 11+j<37;omega),sweepStoreCode,
      List.getElem?_append_right (show (sweepStoreArgs.map Assignment.instr).length≤11+j from Nat.le_add_right 11 j)]
    simp only [show (sweepStoreArgs.map Assignment.instr).length=11 from rfl,Nat.add_sub_cancel_left]
  have hw : 0< w:=by omega
  have unit : (1:BitVec w).toNat=1:=BitVec.toNat_one hw
  have digits : g+g+1<2^w:=(by omega : g+g+1≤ w).trans_lt Nat.lt_two_pow_self
  have shift : (cfg.mem 24+cfg.mem 24+1).toNat=g+g+1:=by
    simp only [BitVec.toNat_add,depth,unit,Nat.mod_add_mod,Nat.mod_eq_of_lt digits]
  have args : (a.mem 1).toNat=pos ∧ (a.mem 2).toNat=w ∧ (a.mem 3).toNat=base ∧
      (a.mem 4).toNat=3*g+1 ∧ a.mem 15=sweepControlWord w g q.1.val q.2 r := by
    rw [memA]
    change (cfg.mem 27 ||| cfg.mem 27).toNat=pos ∧ (cfg.mem 25 ||| cfg.mem 25).toNat=w ∧
      (cfg.mem 26 ||| cfg.mem 26).toNat=base ∧ (cfg.mem 24+cfg.mem 24+1+cfg.mem 24).toNat=3*g+1 ∧
      ((cfg.mem 23 <<< (cfg.mem 24+cfg.mem 24+1).toNat) ||| (cfg.mem 4+cfg.mem 4+cfg.mem 5))=_
    simp only [BitVec.or_self,offset,ww,heap,BitVec.toNat_add,depth,unit,Nat.mod_add_mod,
      show g+g+1+g=3*g+1 by omega,Nat.mod_eq_of_lt (fit.trans_lt Nat.lt_two_pow_self),true_and]
    rw [Nat.mod_eq_of_lt digits,remaining,len,active,←BitVec.ofNat_add]
    rfl
  have small : regCells sweepStoreArgs⊆Finset.range 16:=by decide
  have keepA (j : ℕ) (hi : 16≤ j) : a.mem j=cfg.mem j:=by
    rw [memA];exact regEval_preserves _ _ _ (fun h=>(Finset.mem_range.mp (small h)).not_ge hi)
  have stable (j : ℕ) : readBit a.mem base j=readBit cfg.mem base j:=by
    unfold readBit;rw [keepA _ ((by omega : 16≤ base).trans (Nat.le_add_right ..))]
  obtain ⟨pcZ,inZ,outZ,coZ,bits,frame,foot⟩:=inline_packed_field_store next ω a rfl hw fit
    args.1 args.2.1 args.2.2.1 args.2.2.2.1 (by omega) cap
  have outside (j : ℕ) (low : 16≤ j) (hi : j< base) : j∉putFieldCells base pos w := by
    have h : j< base+pos/w:=hi.trans_le (Nat.le_add_right ..)
    simp [putFieldCells,Nat.not_lt.mpr low,h.ne,(h.trans (Nat.lt_succ_self _)).ne]
  have all : run Q ω cfg sweepStoreCode.length=run Q ω a 26:=run_add Q ω cfg 11 26
  dsimp only
  rw [all]
  refine ⟨pcZ.trans (by rw [pcA'];rfl),inZ.trans inA,outZ.trans outA,coZ.trans coA,
    (frame 21 (outside 21 (by decide) (by omega))).trans (keepA 21 (by decide)),
    (frame 22 (outside 22 (by decide) (by omega))).trans (keepA 22 (by decide)),
    fun j lo hi=>(frame j (outside j lo hi)).trans (keepA j lo),?_,?_⟩
  · intro j;rw [bits,args.2.2.2.2,stable]
  · intro t ht
    apply (run_written_mono Q ω cfg ht).trans
    rw [all]
    apply (foot 26 le_rfl).trans
    rw [show a.written=cfg.written∪regCells sweepStoreArgs from wA]
    exact Finset.union_subset (Finset.union_subset_union_right (small.trans Finset.subset_union_left)) Finset.subset_union_right

end ExactPatternStream.MachineProof
end

/- Stage.SweepPassImage -/
section
namespace ExactPatternStream.MachineProof
open DynBrooks ImplementationProof PackedRAM HashProof

theorem sweep_control_reinstalled {w c base pos g : ℕ} {a b : ℕ→BitVec w}
    (q : TriggerState c) (r : ℕ) (room : 3*g+1≤ w)
    (fits : q.1.val<2^g)
    (set : ∀ j,readBit b base j=if pos≤ j ∧ j< pos+(3*g+1)
      then (sweepControlWord w g q.1.val q.2 r).getLsbD (j-pos) else readBit a base j) :
    SweepControlAt b base pos g q r := by
  have cap : 2*q.1.val+q.2.toNat<2^(g+1):=by
    rw [Nat.pow_succ];have hi : q.2.toNat≤1:=by cases q.2 <;> decide
    omega
  have add : BitVec.ofNat w (q.1.val+q.1.val)+MachineProof.bitWord w q.2 =
      BitVec.ofNat w (2*q.1.val+q.2.toNat):=by
    cases q.2 <;> simp [Nat.two_mul,BitVec.ofNat_add,MachineProof.bitWord]
  constructor
  · intro j hj
    rw [set,if_pos (by omega),Nat.add_sub_cancel_left,sweepControlWord,add,BitVec.getLsbD_or,
      BitVec.getLsbD_shiftLeft,BitVec.getLsbD_ofNat]
    simp only [BitVec.getLsbD_ofNat,show j< w by omega,show j< g+g+1 by omega,decide_true,Bool.not_true,Bool.and_false,Bool.false_and,Bool.true_and,Bool.false_or]
  · intro j hj
    let k:=g+g+1+j
    have kw : k< w:=by dsimp [k];omega
    have top : g+1≤ k:=by dsimp [k];omega
    have low : (2*q.1.val+q.2.toNat).testBit k=false:=
      Nat.testBit_lt_two_pow (cap.trans_le (Nat.pow_le_pow_right (by decide) top))
    rw [set,if_pos (by dsimp [k] at *;omega),show pos+(g+g+1)+j-pos=k by dsimp [k];omega,
      sweepControlWord,add,BitVec.getLsbD_or,BitVec.getLsbD_shiftLeft,BitVec.getLsbD_ofNat]
    simp only [kw,show ¬k< g+g+1 by dsimp [k];omega,show k-(g+g+1)=j by dsimp [k];omega,
      BitVec.getLsbD_ofNat,show j< w by omega,low,decide_true,decide_false,Bool.not_false,
      Bool.true_and,Bool.and_self,Bool.or_false]

end ExactPatternStream.MachineProof
end

/- Stage.TextLaneResetControl -/
section
namespace ExactPatternStream.MachineProof
open DynBrooks ImplementationProof PackedRAM HashProof

theorem reset_text_lane_control {Q : Program} {w i c g base pos : ℕ}
    (ω : ℕ → BitVec w) (a : Config w)
    (site : ∀ k< textLaneResetCode.length, Q[a.pc+k]? = textLaneResetCode[k]?)
    (level : (a.mem 28).toNat = i) (count : a.mem 32 = BitVec.ofNat w c)
    (depth : (a.mem 24).toNat = g) (ww : (a.mem 25).toNat = w)
    (heap : (a.mem 26).toNat = base) (offset : (a.mem 27).toNat = pos)
    (room : 3*g+1 ≤ w) (safe : 33 ≤ base) (address : base+pos/w+1 < 2^w) :
    let z := run Q ω a textLaneResetCode.length
    let q := triggerStart c (decide (i=0))
    z.pc = a.pc+textLaneResetCode.length ∧ z.input = a.input ∧ z.output = a.output ∧
    z.coinPos = a.coinPos ∧ SweepControlAt z.mem base pos g q (c+1) ∧
    (∀ j, readBit z.mem base j = if pos≤ j ∧ j< pos+(3*g+1)
       then (sweepControlWord w g 0 (decide (i=0)) (c+1)).getLsbD (j-pos) else readBit a.mem base j) ∧
    (∀ r, 24≤ r → r< base → z.mem r = a.mem r) ∧
    ∀ t≤ textLaneResetCode.length, (run Q ω a t).written ⊆ a.written ∪
      (Finset.range 24 ∪ putFieldCells base pos w) := by
  let e := run Q ω a 5
  have first (k : ℕ) (hk : k< textLaneResetOps.length) :
      Q[a.pc+k]? = textLaneResetOps[k]?.map Assignment.instr := by
    rw [site k (hk.trans_le (by decide : textLaneResetOps.length ≤ textLaneResetCode.length)),
      textLaneResetCode,List.getElem?_append_left (by simpa using hk : k<(textLaneResetOps.map _).length),
      List.getElem?_map]
  obtain ⟨loc,memory,ie,oe,ce,we⟩ := reg_circuit Q ω textLaneResetOps a first
  change e.mem = regEval textLaneResetOps a.mem at memory
  change e.pc = a.pc+5 at loc
  have store (k : ℕ) (hk : k< sweepStoreCode.length) : Q[e.pc+k]? = sweepStoreCode[k]? := by
    rw [loc,Nat.add_assoc,site (5+k) (by change 5+k<42; change k<37 at hk; omega),
      textLaneResetCode,List.getElem?_append_right (show (textLaneResetOps.map _).length≤5+k from Nat.le_add_right 5 k)]
    simp only [show (textLaneResetOps.map Assignment.instr).length=5 from rfl,Nat.add_sub_cancel_left]
  let q := triggerStart c (decide (i=0))
  have isZero : a.mem 28=0 ↔ i=0 := by
    rw [←level]
    constructor
    · intro h;rw [h];rfl
    · intro h;exact BitVec.eq_of_toNat_eq h
  have flag : e.mem 5=MachineProof.bitWord w (decide (i=0)) := by
    rw [memory]; change 1-a.mem 28/a.mem 28=_
    by_cases h : a.mem 28 = 0#w
    · have hi : i=0:=isZero.mp h
      simp [h,hi,MachineProof.bitWord]
    · have hi : i≠0:=fun x=> h (isZero.mpr x)
      simp [BitVec.udiv_self,h,hi,MachineProof.bitWord]
  have runZero : e.mem 4=BitVec.ofNat w q.1.val := by rw [memory];change (1:BitVec w)-1=0;simp
  have rem : e.mem 23=BitVec.ofNat w (c+1) := by
    rw [memory];change a.mem 32+1=_;rw [count,BitVec.ofNat_add];rfl
  have used : regCells textLaneResetOps ⊆ Finset.range 24 := by decide
  have keep (r : ℕ) (hr : 24≤ r) : e.mem r=a.mem r := by
    rw [memory];exact regEval_preserves _ _ _ (fun h => (Finset.mem_range.mp (used h)).not_ge hr)
  obtain ⟨pz,iz,oz,cz,_,_,kz,bits,foot⟩ := sweep_pass_store ω e q (c+1) store runZero flag rem
    ((congrArg BitVec.toNat (keep 24 (by decide))).trans depth)
    ((congrArg BitVec.toNat (keep 25 (by decide))).trans ww)
    ((congrArg BitVec.toNat (keep 26 (by decide))).trans heap)
    ((congrArg BitVec.toNat (keep 27 (by decide))).trans offset) room (by omega) address
  have eqRun : run Q ω a textLaneResetCode.length = run Q ω e sweepStoreCode.length := run_add .. 
  have installed := sweep_control_reinstalled q (c+1) room (by change 0<2^g; positivity) bits
  have old (j : ℕ) : readBit e.mem base j=readBit a.mem base j := by
    unfold readBit;rw [keep _ ((by omega : 24≤ base).trans (Nat.le_add_right ..))]
  dsimp only
  rw [eqRun]
  refine ⟨pz.trans (by rw [loc];change a.pc+5+37=a.pc+42;omega),iz.trans ie,oz.trans oe,cz.trans ce,installed,?_,?_,?_⟩
  · intro j; rw [bits,old];rfl
  · intro r lo hi;exact (kz r (by omega) hi).trans (keep r lo)
  · intro t ht
    apply (run_written_mono Q ω a ht).trans
    rw [eqRun]
    have eWrites : e.written ⊆ a.written ∪ Finset.range 24 := by
      rw [show e.written=a.written∪regCells textLaneResetOps from we]
      exact Finset.union_subset_union_right used
    exact (foot _ le_rfl).trans (Finset.union_subset (eWrites.trans (Finset.union_subset_union_right
      Finset.subset_union_left)) (Finset.subset_union_right.trans Finset.subset_union_right))

end ExactPatternStream.MachineProof
end

/- Stage.TextLaneResetPhase -/
section
namespace ExactPatternStream.MachineProof
open DynBrooks PackedRAM HashProof ImplementationProof

theorem ResetLaneRun.trans {w base limit : ℕ} {Q : Program} {ω : ℕ→BitVec w} {c d z : Config w}
    (h : ResetLaneRun Q ω base limit c d) (h' : ResetLaneRun Q ω base limit d z) :
    ResetLaneRun Q ω base limit c z :=
  ⟨h.reach.trans h'.reach,h'.input.trans h.input,h'.output.trans h.output,h'.coin.trans h.coin,
    fun r lo hi=>(h'.keep r lo hi).trans (h.keep r lo hi),
    h'.writes.trans (Finset.union_subset h.writes Finset.subset_union_right)⟩

theorem clear_saved_range {Q : Program} {w e base limit : ℕ}
    (start size : ℕ) (hstart : 33≤ start) (hsize : 33≤ size) (ω : ℕ→BitVec w)
    (placed : ∀ j<40,Q[e+j]?=(resetSliceCode e start size)[j]?)
    (hw : 0< w) (safe : 50≤ base) (wordEnd : limit<2^w) (address : base+limit/w+1<2^w)
    (off span : ℕ) (c : Config w) (pc : c.pc=e) (regs : ResetRangeOperands c base)
    (first : (c.mem start).toNat=off) (len : (c.mem size).toNat=span)
    (small : 2*span<2^w) (inside : off+span≤ limit) :
    ∃ z, ResetLaneRun Q ω base limit c z ∧ z.pc=e+40 ∧
      ∀ j, readBit z.mem base j=if off≤ j ∧ j< off+span then false else readBit c.mem base j := by
  let ops:=lemma92TextLaneResetPhase_resetArgs start size
  let b:=run Q ω c 5
  have site (k : ℕ) (hk : k< ops.length) : Q[c.pc+k]?=ops[k]?.map Assignment.instr := by
    change k<5 at hk
    rw [pc,placed k (by omega),resetSliceCode,List.getElem?_append_left (show k<((lemma92TextLaneResetPhase_resetArgs start size).map Assignment.instr).length from hk),List.getElem?_map]
  obtain ⟨pB,mem,bi,bo,bc,useB⟩:=reg_circuit Q ω ops c site
  change b.mem=regEval ops c.mem at mem
  have code (i : ℕ) (hi : i<35) : Q[(e+5)+i]?=(textClearCode (e+5))[i]? := by
    rw [Nat.add_assoc,placed (5+i) (by omega),resetSliceCode,
      List.getElem?_append_right (show ((lemma92TextLaneResetPhase_resetArgs start size).map _).length≤5+i from Nat.le_add_right 5 i)]
    simp only [show ((lemma92TextLaneResetPhase_resetArgs start size).map Assignment.instr).length=5 from rfl,Nat.add_sub_cancel_left]
  have args : (b.mem 20).toNat=off ∧ (b.mem 21).toNat=w ∧ (b.mem 22).toNat=base ∧
      b.mem 23=1 ∧ (b.mem 24).toNat=span := by
    rw [mem]
    have ne20:size≠20:=by omega
    have ne21:size≠21:=by omega
    have ne22:size≠22:=by omega
    have ne23:size≠23:=by omega
    simp [ops,lemma92TextLaneResetPhase_resetArgs,regEval,Assignment.apply,RegOp.eval,ne20,ne21,ne22,ne23,first,len,regs.word,regs.heap]
  have low : regCells ops ⊆ Finset.range 25 := by
    change ({20,21,22,23,24} : Finset ℕ) ⊆ Finset.range 25
    decide
  have frame (r : ℕ) (hr : 25≤ r) : b.mem r=c.mem r := by
    rw [mem];exact regEval_preserves _ _ _ (fun h=>(Finset.mem_range.mp (low h)).not_ge hr)
  obtain ⟨t,pz,zi,zo,zc,bits,kept,used⟩:=clear_text_range code ω hw (by omega) wordEnd address span off
    b (pB.trans (by rw [pc];rfl)) args.1 args.2.1 args.2.2.1 args.2.2.2.1 args.2.2.2.2 small inside
  let z:=run Q ω b t
  refine ⟨z,⟨⟨5+t,run_add ..⟩,zi.trans bi,zo.trans bo,zc.trans bc,?_,?_⟩,pz,?_⟩
  · intro r lo hi;exact (kept r (by omega) (by omega) hi).trans (frame r (by omega))
  · have le : Finset.range 25 ⊆ resetLaneArea base limit w :=
      (Finset.range_mono (by decide : 25≤33)).trans Finset.subset_union_left
    have ub : b.written⊆c.written∪resetLaneArea base limit w := by
      rw [show b.written=c.written∪regCells ops from useB]
      exact Finset.union_subset_union_right (low.trans le)
    exact (used t le_rfl).trans (Finset.union_subset ub ((Finset.union_subset le Finset.subset_union_right).trans Finset.subset_union_right))
  · intro k
    have read : readBit b.mem base k=readBit c.mem base k := by
      unfold readBit;rw [frame _ ((by omega : 25≤ base).trans (Nat.le_add_right ..))]
    rw [bits k,read]

end ExactPatternStream.MachineProof
end

/- Stage.TextLaneReset -/
section
namespace ExactPatternStream.MachineProof
open DynBrooks PackedRAM HashProof ImplementationProof

private theorem ResetRecordOperands.frame {w base start h u g tail i c : ℕ} {a b : Config w}
    (r : ResetRecordOperands a base start h u g tail i c) (safe : 50≤ base)
    (same : ∀ j,33≤ j → j< base → b.mem j=a.mem j) :
    ResetRecordOperands b base start h u g tail i c := by
  constructor
  all_goals first
    | exact (congrArg BitVec.toNat (same _ (by decide) (by omega))).trans r.hashStart
    | exact (congrArg BitVec.toNat (same _ (by decide) (by omega))).trans r.hashSize
    | exact (congrArg BitVec.toNat (same _ (by decide) (by omega))).trans r.tailStart
    | exact (congrArg BitVec.toNat (same _ (by decide) (by omega))).trans r.tailSize
    | exact (congrArg BitVec.toNat (same _ (by decide) (by omega))).trans r.word
    | exact (congrArg BitVec.toNat (same _ (by decide) (by omega))).trans r.heap
    | exact (congrArg BitVec.toNat (same _ (by decide) (by omega))).trans r.controlStart
    | exact (congrArg BitVec.toNat (same _ (by decide) (by omega))).trans r.depth
    | exact (congrArg BitVec.toNat (same _ (by decide) (by omega))).trans r.level
    | exact (same _ (by decide) (by omega)).trans r.count

private theorem lemma92TextLaneReset_resetTextRecord_tail {w e base limit start h u g tail i c : ℕ} {Q : Program}
    (ω : ℕ→BitVec w) (a : Config w) (pc : a.pc=e)
    (args : ∀ k<6,Q[e+k]?=lemma92TextLaneReset_textControlArgs[k]?.map Assignment.instr)
    (store : ∀ k<42,Q[e+6+k]?=textLaneResetCode[k]?)
    (op : ResetRecordOperands a base start h u g tail i c)
    (room : 3*g+1≤ w) (safe : 50≤ base) (inside : start+2*h+2*u≤ limit)
    (address : base+limit/w+1<2^w) :
    ∃ z, ResetLaneRun Q ω base limit a z ∧ z.pc=e+48 ∧
      let pos:=start+2*h+2*u
      SweepControlAt z.mem base pos g (triggerStart c (decide (i=0))) (c+1) ∧
      ∀ j, readBit z.mem base j=if pos≤ j ∧ j< pos+(3*g+1)
        then (sweepControlWord w g 0 (decide (i=0)) (c+1)).getLsbD (j-pos) else readBit a.mem base j := by
  let b:=run Q ω a 6
  let pos:=start+2*h+2*u
  have site (k : ℕ) (hk : k< lemma92TextLaneReset_textControlArgs.length) : Q[a.pc+k]?=lemma92TextLaneReset_textControlArgs[k]?.map Assignment.instr := by
    rw [pc];exact args k hk
  obtain ⟨pb,mem,bi,bo,bc,used⟩:=reg_circuit Q ω lemma92TextLaneReset_textControlArgs a site
  change b.mem=regEval lemma92TextLaneReset_textControlArgs a.mem at mem
  have regs : (b.mem 28).toNat=i ∧ b.mem 32=BitVec.ofNat w c ∧ (b.mem 24).toNat=g ∧
      (b.mem 25).toNat=w ∧ (b.mem 26).toNat=base ∧ (b.mem 27).toNat=pos := by
    rw [mem];simpa [lemma92TextLaneReset_textControlArgs,regEval,Assignment.apply,RegOp.eval,pos] using
      And.intro op.level (And.intro op.count (And.intro op.depth (And.intro op.word (And.intro op.heap op.controlStart))))
  have low : regCells lemma92TextLaneReset_textControlArgs⊆Finset.range 33:=by decide
  have keep (x : ℕ) (hx : 33≤ x) : b.mem x=a.mem x := by
    rw [mem];exact regEval_preserves _ _ _ (fun h=>(Finset.mem_range.mp (low h)).not_ge hx)
  have atB : b.pc=e+6:=pb.trans (by rw [pc];rfl)
  obtain ⟨pz,zi,zo,zc,image,bits,frame,foot⟩:=reset_text_lane_control ω b
    (atB.symm ▸ store) regs.1 regs.2.1 regs.2.2.1 regs.2.2.2.1 regs.2.2.2.2.1 regs.2.2.2.2.2
    room (by omega) ((Nat.add_le_add_right (Nat.add_le_add_left (Nat.div_le_div_right inside) base) 1).trans_lt address)
  let z:=run Q ω b textLaneResetCode.length
  refine ⟨z,⟨⟨6+textLaneResetCode.length,run_add ..⟩,zi.trans bi,zo.trans bo,zc.trans bc,
    fun r lo hi=>(frame r (by omega) hi).trans (keep r lo),?_⟩,
    pz.trans (by rw [atB];rfl),image,?_⟩
  · have small : regCells lemma92TextLaneReset_textControlArgs⊆resetLaneArea base limit w:=low.trans Finset.subset_union_left
    have ub : b.written⊆a.written∪resetLaneArea base limit w:= by
      rw [show b.written=a.written∪regCells lemma92TextLaneReset_textControlArgs from used];exact Finset.union_subset_union_right small
    have r33 : Finset.range 33⊆resetLaneArea base limit w:=Finset.subset_union_left
    obtain ⟨l,r⟩:=record_guard_write (base:=base) (by omega : 0< w) inside
    have bank : putFieldCells base pos w⊆resetLaneArea base limit w:=Finset.union_subset
      ((Finset.range_mono (by decide : 16≤33)).trans r33)
      ((Finset.insert_subset l (Finset.singleton_subset_iff.mpr r)).trans Finset.subset_union_right)
    exact (foot _ le_rfl).trans (Finset.union_subset ub ((Finset.union_subset
      ((Finset.range_mono (by decide : 24≤33)).trans r33) bank).trans Finset.subset_union_right))
  · intro j
    have eq : readBit b.mem base j=readBit a.mem base j:=by
      unfold readBit;rw [keep _ ((by omega : 33≤ base).trans (Nat.le_add_right ..))]
    rw [bits j,eq]

theorem reset_text_record {w e base start h u g tail i c limit : ℕ} {Q : Program}
    (ω : ℕ→BitVec w) (a : Config w) (pc : a.pc=e)
    (placed : ∀ k<128,Q[e+k]?=(resetTextRecordCode e)[k]?)
    (op : ResetRecordOperands a base start h u g tail i c)
    (safe : 50≤ base) (room : 3*g+1≤ w) (hashFit : 2*h<2^w) (tailFit : 2*tail<2^w)
    (wordEnd : limit<2^w) (address : base+limit/w+1<2^w)
    (inside : start+2*h+2*u+(3*g+1)+tail ≤ limit) :
    ∃ t, let z:=run Q ω a t
      let pos:=start+2*h+2*u
      let stop:=pos+(3*g+1)
      z.pc=e+128 ∧ z.input=a.input ∧ z.output=a.output ∧ z.coinPos=a.coinPos ∧
      SweepControlAt z.mem base pos g (triggerStart c (decide (i=0))) (c+1) ∧
      (∀ j, readBit z.mem base j =
        if pos≤ j ∧ j< stop then (sweepControlWord w g 0 (decide (i=0)) (c+1)).getLsbD (j-pos)
        else if (start+h≤ j ∧ j< start+2*h) ∨ (stop≤ j ∧ j< stop+tail) then false
        else readBit a.mem base j) ∧
      (∀ r,33≤ r → r< base → z.mem r=a.mem r) ∧
      ∀ s≤ t,(run Q ω a s).written⊆a.written∪resetLaneArea base limit w := by
  let x:=resetSliceCode e 40 41
  let y:=resetSliceCode (e+40) 42 43
  let args:=lemma92TextLaneReset_textControlArgs.map Assignment.instr
  have xs : x.length=40:=rfl
  have ys : y.length=40:=rfl
  have ls : args.length=6:=rfl
  have all (k : ℕ) (hk : k<128) : Q[e+k]?=(x++(y++(args++textLaneResetCode)))[k]? := placed k hk
  have left (k : ℕ) (hk : k<40) : Q[e+k]?=x[k]? := by
    rw [all k (by omega),List.getElem?_append_left (xs.symm ▸ hk)]
  have right (k : ℕ) (hk : k<88) : Q[e+40+k]?=(y++(args++textLaneResetCode))[k]? := by
    rw [Nat.add_assoc,all (40+k) (by omega),List.getElem?_append_right (by rw [xs];omega),xs,Nat.add_sub_cancel_left]
  have middle (k : ℕ) (hk : k<40) : Q[e+40+k]?=y[k]? := by
    rw [right k (by omega),List.getElem?_append_left (ys.symm ▸ hk)]
  have last (k : ℕ) (hk : k<48) : Q[(e+80)+k]?=(args++textLaneResetCode)[k]? := by
    rw [show e+80+k=(e+40)+(40+k) by omega,right (40+k) (by omega),
      List.getElem?_append_right (by rw [ys];omega),ys,Nat.add_sub_cancel_left]
  have lastArgs (k : ℕ) (hk : k<6) : Q[e+80+k]?=lemma92TextLaneReset_textControlArgs[k]?.map Assignment.instr := by
    rw [last k (by omega),List.getElem?_append_left (ls.symm ▸ hk),show args=lemma92TextLaneReset_textControlArgs.map Assignment.instr from rfl,List.getElem?_map]
  have lastStore (k : ℕ) (hk : k<42) : Q[(e+80)+6+k]?=textLaneResetCode[k]? := by
    rw [Nat.add_assoc,last (6+k) (by omega),List.getElem?_append_right (by rw [ls];omega),ls,Nat.add_sub_cancel_left]
  obtain ⟨b,ab,pb,bitsB⟩:=clear_saved_range 40 41 (by decide) (by decide) ω left (by omega)
    safe wordEnd address (start+h) h a pc ⟨op.word,op.heap⟩ op.hashStart op.hashSize hashFit (by omega)
  have ob:=op.frame safe ab.keep
  let stop:=start+2*h+2*u+(3*g+1)
  obtain ⟨d,bd,pd,bitsD⟩:=clear_saved_range 42 43 (by decide) (by decide) ω middle (by omega)
    safe wordEnd address stop tail b pb ⟨ob.word,ob.heap⟩ ob.tailStart ob.tailSize tailFit inside
  have od:=ob.frame safe bd.keep
  obtain ⟨z,dz,pz,image,bitsZ⟩:=lemma92TextLaneReset_resetTextRecord_tail ω d pd lastArgs lastStore od room safe (by omega) address
  have az:=(ab.trans bd).trans dz
  obtain ⟨t,runZ⟩:=az.reach
  refine ⟨t,?_⟩
  dsimp only
  rw [runZ]
  refine ⟨pz,az.input,az.output,az.coin,image,?_,az.keep,?_⟩
  · intro j;rw [bitsZ j,bitsD j,bitsB j]
    dsimp only [stop]
    split_ifs <;> (first | rfl | omega)
  · intro s hs;exact (run_written_mono Q ω a hs).trans (runZ.symm ▸ az.writes)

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

end ExactPatternStream.MachineProof
end

/- Stage.TextLaneResetHeap -/
section
namespace ExactPatternStream.MachineProof
open DynBrooks ImplementationProof PackedRAM HashProof CounterProof

@[simp] theorem text_reset_payload_length (w σ m i c : ℕ) (old : List Bool) :
    (textResetPayload w σ m i c old).length = old.length := by simp [textResetPayload]

theorem text_reset_heap_writeback {w σ m n base height i : ℕ}
    (a z : Config w) (counts : ℕ→ℕ) (payload : ℕ→List Bool) (valid : i< height)
    (sizes : ∀ j< height,(payload j).length=countPayloadBits σ m n j (counts j))
    (image : HeaderImage a base 0 (countRecordHeap height counts payload)) :
    let c:=counts i
    let h:=countHashBits σ m i c
    let u:=levelBits σ m i
    let g:=Nat.clog 2 (c+2)
    let start:=startBit (countRecordBits σ m n counts) i+(countHeader c).length
    let pos:=start+2*h+2*u
    let stop:=pos+(3*g+1)
    let tail:=(g+1)*slotBits (kCnt σ m) n+5
    (∀ j,readBit z.mem base j=
      if pos≤ j ∧ j< stop then (sweepControlWord w g 0 (decide (i=0)) (c+1)).getLsbD (j-pos)
      else if (start+h≤ j ∧ j< start+2*h) ∨ (stop≤ j ∧ j< stop+tail) then false else readBit a.mem base j) →
    let rows:=Function.update payload i (textResetPayload w σ m i c (payload i))
    HeaderImage z base 0 (countRecordHeap height counts rows) ∧
    (∀ j< height,(rows j).length=countPayloadBits σ m n j (counts j)) ∧
    ∀ j, j< start ∨ start+(payload i).length≤ j → readBit z.mem base j=readBit a.mem base j := by
  intro c h u g start pos stop tail mask rows
  let off:=2*h+2*u
  let ctlEnd:=off+(3*g+1)
  have sz : (payload i).length=off+(3*g+1)+tail:=(sizes i valid).trans (text_payload_length ..)
  have pos' : pos=start+off:=by dsimp only [pos,off];omega
  have stop' : stop=start+ctlEnd:=by dsimp only [stop,ctlEnd];omega
  have keep (x : ℕ) (hx : x< start ∨ start+(payload i).length≤ x) :
      readBit z.mem base x=readBit a.mem base x := by
    rw [mask x]
    dsimp only [stop,pos,off] at *
    split_ifs <;> (first | rfl | omega)
  have old : HeaderImage a base start (payload i):=
    (count_record_heap_slices a base σ m n height counts payload sizes image i valid).2
  have newImage : HeaderImage z base start (textResetPayload w σ m i c (payload i)) := by
    intro k hk
    have hlen : k<(payload i).length := by simpa using hk
    rw [mask (start+k),pos',stop']
    have sub : start+k-(start+off)=k-off:=by omega
    simp only [textResetPayload,List.getElem?_ofFn,hlen,dif_pos,Option.getD_some,sub]
    change (if start+off≤ start+k ∧ start+k< start+ctlEnd then _
      else if (start+h≤ start+k ∧ start+k< start+2*h) ∨ (start+ctlEnd≤ start+k ∧ start+k< start+ctlEnd+tail)
        then false else _) =
        (if off≤ k ∧ k< ctlEnd then _ else if (h≤ k ∧ k<2*h) ∨ ctlEnd≤ k then false else _)
    have inRange : k< ctlEnd+tail:=by dsimp only [ctlEnd];omega
    have ix : (start+off≤ start+k ∧ start+k< start+ctlEnd) ↔ off≤ k ∧ k< ctlEnd:=by omega
    have ix' : ((start+h≤ start+k ∧ start+k< start+2*h) ∨ (start+ctlEnd≤ start+k ∧ start+k< start+ctlEnd+tail)) ↔
      (h≤ k ∧ k<2*h) ∨ ctlEnd≤ k:=by omega
    simp only [ix,ix',old k hlen] <;> rfl
  refine ⟨count_record_heap_writeback a z base σ m n height counts payload sizes image i valid _
    (text_reset_payload_length ..) newImage (by simpa using keep),?_,keep⟩
  intro j hj
  by_cases same : j=i
  · subst j;simpa [rows] using sizes i valid
  · simpa [rows,Function.update_of_ne same] using sizes j hj

end ExactPatternStream.MachineProof
end

/- Stage.TextLaneResetScan -/
section
namespace ExactPatternStream.MachineProof
open DynBrooks PackedRAM HashProof CounterProof ImplementationProof

private theorem lemma92TextLaneResetScan_scanLayout {Q : Program} {e : ℕ}
    (site : ∀ k<180, Q[e+k]?=(resetAtHeaderCode e)[k]?) :
    AtBoundary Q scanCountCode e 29 ∧
    (∀ k<23,Q[e+29+k]?=resetLayoutOps[k]?.map Assignment.instr) ∧
    (∀ k<128,Q[e+52+k]?=(resetTextRecordCode (e+52))[k]?) := by
  let x:=scanCountCode.map (offsetInstr e)
  let y:=resetLayoutOps.map Assignment.instr
  let z:=resetTextRecordCode (e+52)
  have lx : x.length=29:=rfl
  have ly : y.length=23:=rfl
  have all (k : ℕ) (hk : k<180) : Q[e+k]?=(x++(y++z))[k]? := site k hk
  have later (k : ℕ) (hk : k<151) : Q[e+29+k]?=(y++z)[k]? := by
    rw [Nat.add_assoc,all _ (by omega),List.getElem?_append_right (by rw [lx];omega),lx,Nat.add_sub_cancel_left]
  refine ⟨?_,?_,?_⟩
  · intro k hk;rw [all _ (by omega),List.getElem?_append_left (lx.symm ▸ hk)]
    exact List.getElem?_map
  · intro k hk;rw [later _ (by omega),List.getElem?_append_left (ly.symm ▸ hk)]
    exact List.getElem?_map
  · intro k hk;rw [show e+52+k=e+29+(23+k) by omega,later _ (by omega),
      List.getElem?_append_right (by rw [ly];omega),ly,Nat.add_sub_cancel_left]

theorem reset_text_record_from_header {Q : Program} {w e base σ m n height i : ℕ}
    (ω : ℕ→BitVec w) (a : Config w) (pc : a.pc=e)
    (placed : ∀ k<180,Q[e+k]?=(resetAtHeaderCode e)[k]?)
    (counts : ℕ→ℕ) (payload : ℕ→List Bool) (valid : i< height)
    (sizes : ∀ j< height,(payload j).length=countPayloadBits σ m n j (counts j))
    (image : HeaderImage a base 0 (countRecordHeap height counts payload))
    (op : TextResetScanRegs a σ m n i base (startBit (countRecordBits σ m n counts) i))
    (safe : 51≤ base) (big : 2<2^w) (countFits : counts i<2^w)
    (room : 3*Nat.clog 2 (counts i+2)+1≤ w)
    (wordEnd : 2*startBit (countRecordBits σ m n counts) height<2^w)
    (address : base+startBit (countRecordBits σ m n counts) height/w+1<2^w) :
    let c:=counts i
    let g:=Nat.clog 2 (c+2)
    let h:=countHashBits σ m i c
    let u:=levelBits σ m i
    let start:=startBit (countRecordBits σ m n counts) i+(countHeader c).length
    let rows:=Function.update payload i (textResetPayload w σ m i c (payload i))
    let limit:=startBit (countRecordBits σ m n counts) height
    ∃ t,let z:=run Q ω a t
      z.pc=e+180 ∧ z.input=a.input ∧ z.output=a.output ∧ z.coinPos=a.coinPos ∧
      HeaderImage z base 0 (countRecordHeap height counts rows) ∧
      (∀ j< height,(rows j).length=countPayloadBits σ m n j (counts j)) ∧
      SweepControlAt z.mem base (start+2*h+2*u) g (triggerStart c (decide (i=0))) (c+1) ∧
      (z.mem 50).toNat=startBit (countRecordBits σ m n counts) (i+1) ∧
      (z.mem 44).toNat=w ∧ (z.mem 45).toNat=base ∧ (z.mem 48).toNat=i ∧
      (∀ r, (33≤ r ∧ r<38 ∨ 51≤ r) → r< base → z.mem r=a.mem r) ∧
      (∀ j,limit≤ j → readBit z.mem base j=readBit a.mem base j) ∧
      ∀ s≤ t,(run Q ω a s).written⊆a.written∪(Finset.range 51∪guardedRecordArea base limit w) := by
  intro c g h u start rows limit
  let next:=startBit (countRecordBits σ m n counts) (i+1)
  let width:=countPayloadBits σ m n i c
  let tail:=(g+1)*slotBits (kCnt σ m) n+5
  have finish : start+width=next:=by
    dsimp only [start,width,c,next]
    rw [startBit_succ,countRecordBits];omega
  have len : width=2*h+2*u+(3*g+1)+tail:=text_payload_length ..
  have lim : next≤ limit:=startBit_mono _ (Nat.succ_le_of_lt valid)
  change base+limit/w+1<2^w at address
  change 2*limit<2^w at wordEnd
  have pos : 0< w:=by omega
  have wordLimit : limit<2^w:=by change 2*limit<2^w at wordEnd;omega
  have payloadFit : start+width<2^w:=by omega
  obtain ⟨scan,layout,reset⟩:=lemma92TextLaneResetScan_scanLayout placed
  have head:= (count_record_heap_slices a base σ m n height counts payload sizes image i valid).1
  obtain ⟨t,_,pcB,ptr,depth,arity,unit,bi,bo,bc,keepB,useB⟩:=inline_scan_count_header scan ω a base _ c pc op.pointer
    op.word op.heap (by omega) big countFits (by change start<2^w;omega)
    (by change base+start/w<2^w
        exact (Nat.add_le_add_left (Nat.div_le_div_right (by omega : start≤ limit)) base).trans_lt (by omega)) head
  let b:=run Q ω a t
  let d:=run Q ω b 23
  have un (r : ℕ) (lo : 13≤ r) : b.mem r=a.mem r:=keepB r (by simp [scanCountCells];omega)
  have keep2 : b.mem 2=a.mem 2:=keepB 2 (by decide)
  have keep3 : b.mem 3=a.mem 3:=keepB 3 (by decide)
  obtain ⟨pd,regs,endD,di,dout,dc,keepD,useD⟩:=prepare_text_reset (σ:=σ) (m:=m) (n:=n) (i:=i) ω b
    (pcB.symm ▸ layout) ptr ((congrArg BitVec.toNat keep2).trans op.word) ((congrArg BitVec.toNat keep3).trans op.heap)
    unit depth arity ((congrArg BitVec.toNat (un 14 (by decide))).trans op.index)
    ((un 34 (by decide)).trans op.scale) ((un 35 (by decide)).trans op.root)
    ((un 36 (by decide)).trans op.label) ((un 37 (by decide)).trans op.slot) pos payloadFit
  have loc : d.pc=e+52:=pd.trans (by rw [pcB])
  obtain ⟨v,pz,zi,zo,zc,ctl,bits,keepZ,useZ⟩:=reset_text_record ω d loc reset regs (by omega) room
    (by change 2*h<2^w;omega) (by change 2*tail<2^w;omega)
    wordLimit address (by change start+2*h+2*u+(3*g+1)+tail≤ limit;omega)
  let z:=run Q ω d v
  have before (j : ℕ) : readBit d.mem base j=readBit a.mem base j:=by
    unfold readBit
    have low : 51≤ base+j/w:=safe.trans (Nat.le_add_right ..)
    rw [keepD _ (Or.inr low),un _ (by omega)]
  have finalMask (j : ℕ) := (bits j).trans (by rw [before j])
  have ⟨full,lens,away⟩:=text_reset_heap_writeback a z counts payload valid sizes image finalMask
  have keep (r : ℕ) (lo : 33≤ r) (hi : r< base) : z.mem r=d.mem r:=keepZ r lo hi
  have all : run Q ω a (t+23+v)=z:=by rw [run_add,run_add]
  refine ⟨t+23+v,?_⟩
  dsimp only
  rw [all]
  refine ⟨pz,zi.trans (di.trans bi),zo.trans (dout.trans bo),zc.trans (dc.trans bc),full,lens,ctl,
    (congrArg BitVec.toNat (keep 50 (by decide) (by omega))).trans (endD.trans finish),
    (congrArg BitVec.toNat (keep 44 (by decide) (by omega))).trans regs.word,
    (congrArg BitVec.toNat (keep 45 (by decide) (by omega))).trans regs.heap,
    (congrArg BitVec.toNat (keep 48 (by decide) (by omega))).trans regs.level,?_,?_,?_⟩
  · intro r hr hi;exact (keep r (by omega) hi).trans ((keepD r (by omega)).trans (un r (by omega)))
  · intro j hj;apply away j (Or.inr ?_);rw [sizes i valid];change start+width≤ j;omega
  · intro s hs;apply (run_written_mono Q ω a hs).trans
    rw [all]
    let arena:=Finset.range 51∪guardedRecordArea base limit w
    have low : Finset.range 51⊆arena:=Finset.subset_union_left
    have ub : b.written⊆a.written∪arena:=(useB t le_rfl).trans (Finset.union_subset_union_right
      ((by decide : scanCountCells⊆Finset.range 51).trans low))
    have ud : d.written⊆a.written∪arena:=useD.trans (Finset.union_subset ub (low.trans Finset.subset_union_right))
    have subset : resetLaneArea base limit w⊆arena:=Finset.union_subset
      ((Finset.range_mono (by decide : 33≤51)).trans low) Finset.subset_union_right
    exact (useZ v le_rfl).trans (Finset.union_subset ud (subset.trans Finset.subset_union_right))

end ExactPatternStream.MachineProof
end

/- Stage.TextLaneStackControl -/
section
namespace ExactPatternStream.MachineProof
open DynBrooks PackedRAM CounterProof ImplementationProof

theorem reset_stack_test {Q : Program} {w e remaining : ℕ} (site : ResetStackAt Q e)
    (ω : ℕ→BitVec w) (a : Config w) (pc : a.pc=e) (left : (a.mem 55).toNat=remaining)
    (hw : 0< w) (small : 2*remaining<2^w) :
    let b:=run Q ω a 3
    b.pc=(if remaining=0 then e+192 else e+3) ∧ b.input=a.input ∧ b.output=a.output ∧ b.coinPos=a.coinPos ∧
    (0< remaining → (b.mem 56).toNat=remaining-1) ∧
    (∀ r,r≠8 → r≠56 → b.mem r=a.mem r) ∧ b.written⊆a.written∪Finset.range 57 := by
  let z:=run Q ω a 2
  obtain ⟨pz,mem,zi,zo,zc,zu⟩:=reg_circuit Q ω textResetTest a (pc.symm ▸ site.test)
  have loc : z.pc=e+2:=pz.trans (congrArg (·+2) pc)
  change z.mem=regEval textResetTest a.mem at mem
  have digit : z.mem 56=a.mem 55-1:=by rw [mem];rfl
  have sign : (z.mem 56).msb=decide (remaining=0):=by rw [digit,header_zero_test hw _ (by rwa [left]),left]
  have last : run Q ω a 3={z with pc:=if remaining=0 then e+192 else e+3} := by
    change step Q ω z=_;by_cases h : remaining=0 <;> simp [step,loc,site.branch,sign,h]
  dsimp only
  rw [last]
  refine ⟨rfl,zi,zo,zc,?_,?_,?_⟩
  · intro h;change (z.mem 56).toNat=_;rw [digit]
    have raw : a.mem 55=BitVec.ofNat w remaining:=by rw [←left];simp
    rw [raw,show (1:BitVec w)=BitVec.ofNat w 1 from rfl,
      BitVec.ofNat_sub_ofNat_of_le _ _ (by omega) h,BitVec.toNat_ofNat,Nat.mod_eq_of_lt (by omega)]
  · intro r h8 h56;change z.mem r=_;rw [mem];apply regEval_preserves
    simp [textResetTest,regCells,h8,h56]
  · change z.written⊆_;rw [show z.written=a.written∪regCells textResetTest from zu]
    exact Finset.union_subset_union_right (by decide)

theorem reset_stack_next {Q : Program} {w e σ m n base i nxt rem : ℕ} (site : ResetStackAt Q e)
    (ω : ℕ→BitVec w) (a : Config w) (pc : a.pc=e+183)
    (offset : (a.mem 50).toNat=nxt) (word : (a.mem 44).toNat=w) (heap : (a.mem 45).toNat=base)
    (idx : (a.mem 48).toNat=i) (more : (a.mem 56).toNat=rem)
    (scale : a.mem 34=BitVec.ofNat w (340*hashB σ m))
    (label : a.mem 53=BitVec.ofNat w (levelBits σ m 1))
    (slot : a.mem 37=BitVec.ofNat w (slotBits (kCnt σ m) n)) (fit : i+1<2^w) :
    let b:=run Q ω a 9
    b.pc=e ∧ TextResetScanRegs b σ m n (i+1) base nxt ∧ (b.mem 55).toNat=rem ∧
    b.input=a.input ∧ b.output=a.output ∧ b.coinPos=a.coinPos ∧
    (∀ r,56< r ∨ r=53 → b.mem r=a.mem r) ∧ b.written⊆a.written∪Finset.range 57 := by
  let d:=run Q ω a 8
  obtain ⟨pd,mem,di,dout,dc,useD⟩:=reg_circuit Q ω textResetNext a (pc.symm ▸ site.advance)
  have pd' : d.pc=e+191:=pd.trans (by rw [pc];rfl)
  have done : run Q ω a 9={d with pc:=e}:=by change step Q ω d=_;simp [step,pd',site.back]
  change d.mem=regEval textResetNext a.mem at mem
  have v : d.mem 1=a.mem 50 ∧ d.mem 2=a.mem 44 ∧ d.mem 3=a.mem 45 ∧ d.mem 14=a.mem 48+1 ∧
      d.mem 34=a.mem 34 ∧ d.mem 35=0 ∧ d.mem 36=a.mem 53 ∧ d.mem 37=a.mem 37 ∧ d.mem 55=a.mem 56:=by
    rw [mem];simp [textResetNext,regEval,Assignment.apply,RegOp.eval]
  obtain ⟨po,wo,he,ix,sc,rt,la,sl,le⟩:=v
  dsimp only
  rw [done]
  refine ⟨rfl,⟨(congrArg BitVec.toNat po).trans offset,(congrArg BitVec.toNat wo).trans word,
    (congrArg BitVec.toNat he).trans heap,?_,sc.trans scale,?_,?_,sl.trans slot⟩,(congrArg BitVec.toNat le).trans more,
    di,dout,dc,?_,?_⟩
  · change (d.mem 14).toNat=_
    have hw : 0< w:=by cases w with
                        | zero => simp at fit
                        | succ n => omega
    rw [ix,BitVec.toNat_add,idx,show (1:BitVec w).toNat=1 from BitVec.toNat_one hw,Nat.mod_eq_of_lt fit]
  · simpa using rt
  · simpa [levelBits] using la.trans label
  · intro r hr;change d.mem r=_;rw [mem];apply regEval_preserves
    simp [textResetNext,regCells];omega
  · change d.written⊆_;rw [show d.written=a.written∪regCells textResetNext from useD]
    exact Finset.union_subset_union_right (by decide)

end ExactPatternStream.MachineProof
end

/- Stage.TextLaneStackReset -/
section
namespace ExactPatternStream.MachineProof
open DynBrooks ImplementationProof PackedRAM CounterProof

private theorem lemma92TextLaneStackReset_resetRowsNext (w σ m height i : ℕ) (counts : ℕ→ℕ) (payload : ℕ→List Bool) (live : i< height) :
    resetRowsFrom w σ m height (i+1) counts
      (Function.update payload i (textResetPayload w σ m i (counts i) (payload i))) =
    resetRowsFrom w σ m height i counts payload := by
  funext j
  by_cases eq : j=i
  · subst j;simp [resetRowsFrom,live]
  · have test : i+1≤ j ↔ i≤ j:=by omega
    simp [resetRowsFrom,test,eq]

theorem reset_text_stack_from {Q : Program} {w e σ m n base height : ℕ}
    (site : ResetStackAt Q e) (ω : ℕ→BitVec w) (counts : ℕ→ℕ)
    (safe : 57≤ base) (big : 2<2^w) (heightFits : 2*height<2^w)
    (countFits : ∀ j< height, counts j<2^w)
    (room : ∀ j< height, 3*Nat.clog 2 (counts j+2)+1≤ w)
    (wordEnd : 2*startBit (countRecordBits σ m n counts) height<2^w)
    (addrEnd : base+startBit (countRecordBits σ m n counts) height/w+1<2^w)
    (remaining i : ℕ) (payload : ℕ→List Bool) (a : Config w) (partition : i+remaining=height)
    (pc : a.pc=e) (remainingAt : (a.mem 55).toNat=remaining)
    (op : TextResetScanRegs a σ m n i base (startBit (countRecordBits σ m n counts) i))
    (nextWidth : a.mem 53=BitVec.ofNat w (levelBits σ m 1))
    (sizes : ∀ j< height,(payload j).length=countPayloadBits σ m n j (counts j))
    (image : HeaderImage a base 0 (countRecordHeap height counts payload)) :
    let limit:=startBit (countRecordBits σ m n counts) height
    let fresh:=resetRowsFrom w σ m height i counts payload
    ∃ t,let z:=run Q ω a t
      z.pc=e+192 ∧ z.input=a.input ∧ z.output=a.output ∧ z.coinPos=a.coinPos ∧
      HeaderImage z base 0 (countRecordHeap height counts fresh) ∧
      (z.mem 1).toNat=limit ∧ (z.mem 14).toNat=height ∧
      (∀ j,limit≤ j → readBit z.mem base j=readBit a.mem base j) ∧
      (∀ r,57≤ r → r< base → z.mem r=a.mem r) ∧
      ∀ s≤ t,(run Q ω a s).written⊆a.written∪(Finset.range 57∪guardedRecordArea base limit w) := by
  intro limit fresh
  let arena:=Finset.range 57∪guardedRecordArea base limit w
  have hw : 0< w:=by cases w with
                      | zero => norm_num at big
                      | succ n => omega
  have low : Finset.range 57⊆arena:=Finset.subset_union_left
  induction remaining generalizing i payload a with
  | zero =>
    have ih : i=height:=by omega
    obtain ⟨p,ii,oo,cc,_,keep,used⟩:=reset_stack_test site ω a pc remainingAt hw (by omega)
    let z:=run Q ω a 3
    have old (j : ℕ) : readBit z.mem base j=readBit a.mem base j:=by
      unfold readBit;have h:=safe.trans (Nat.le_add_right base (j/w));rw [keep _ (by omega) (by omega)]
    have rowsEq : fresh=payload:=by
      funext j;change (if i≤ j ∧ j< height then _ else _)=_
      rw [if_neg (by omega)]
    refine ⟨3,by simpa using p,ii,oo,cc,?_,?_,?_,fun j _=> old j,fun r hr _=> keep r (by omega) (by omega),?_⟩
    · rw [rowsEq];intro j hj;rw [old];exact image j hj
    · rw [keep 1 (by decide) (by decide),op.pointer,ih]
    · exact (congrArg BitVec.toNat (keep 14 (by decide) (by decide))).trans (op.index.trans ih)
    · intro s hs;exact (run_written_mono Q ω a hs).trans (used.trans (Finset.union_subset_union_right low))
  | succ k ih =>
    have live : i< height:=by omega
    let b:=run Q ω a 3
    obtain ⟨pB,bi,bo,bc,moreB,keepB,useB⟩:=reset_stack_test site ω a pc remainingAt hw (by omega)
    have atB : b.pc=e+3:=by simpa using pB
    have fb (r : ℕ) (hr : r≠8) (hr' : r≠56) : b.mem r=a.mem r:=keepB r hr hr'
    have firstBits (j : ℕ) : readBit b.mem base j=readBit a.mem base j:=by
      unfold readBit;have hi:=safe.trans (Nat.le_add_right base (j/w));rw [fb _ (by omega) (by omega)]
    have imageB : HeaderImage b base 0 (countRecordHeap height counts payload):=by
      intro j hj;rw [firstBits];exact image j hj
    have opB : TextResetScanRegs b σ m n i base (startBit (countRecordBits σ m n counts) i):=
      ⟨(congrArg BitVec.toNat (fb 1 (by decide) (by decide))).trans op.pointer,
       (congrArg BitVec.toNat (fb 2 (by decide) (by decide))).trans op.word,
       (congrArg BitVec.toNat (fb 3 (by decide) (by decide))).trans op.heap,
       (congrArg BitVec.toNat (fb 14 (by decide) (by decide))).trans op.index,
       (fb 34 (by decide) (by decide)).trans op.scale,(fb 35 (by decide) (by decide)).trans op.root,
       (fb 36 (by decide) (by decide)).trans op.label,(fb 37 (by decide) (by decide)).trans op.slot⟩
    obtain ⟨s,pd,di,dout,dc,imageD,sizeD,_,nxt,ww,hp,ix,keepD,bitsD,usedD⟩:=
      reset_text_record_from_header ω b atB site.row counts payload live sizes imageB opB (by omega)
        big (countFits i live) (room i live) wordEnd addrEnd
    let d:=run Q ω b s
    have fd (r : ℕ) (hr : 33≤ r ∧ r<38 ∨ 51≤ r) (hi : r< base) : d.mem r=b.mem r:=keepD r hr hi
    have rest : (d.mem 56).toNat=k:=by rw [fd 56 (by omega) (by omega)];simpa using moreB (by omega)
    obtain ⟨pz,opZ,numZ,zi,zo,zc,keepZ,useZ⟩:=reset_stack_next site ω d pd nxt ww hp ix rest
      ((fd 34 (by omega) (by omega)).trans opB.scale)
      ((fd 53 (by omega) (by omega)).trans ((fb 53 (by decide) (by decide)).trans nextWidth))
      ((fd 37 (by omega) (by omega)).trans opB.slot) (by omega)
    let z:=run Q ω d 9
    let rows:=Function.update payload i (textResetPayload w σ m i (counts i) (payload i))
    have nextWidth' : z.mem 53=BitVec.ofNat w (levelBits σ m 1):=
      (keepZ 53 (Or.inr rfl)).trans ((fd 53 (by omega) (by omega)).trans ((fb 53 (by decide) (by decide)).trans nextWidth))
    have lastBits (j : ℕ) : readBit z.mem base j=readBit d.mem base j:=by
      unfold readBit;have hi:=safe.trans (Nat.le_add_right base (j/w));rw [keepZ _ (Or.inl (by omega))]
    have im : HeaderImage z base 0 (countRecordHeap height counts rows):=by
      intro j hj;rw [lastBits];exact imageD j hj
    obtain ⟨t,pr,ri,ro,rc,ready,ptrR,idxR,tailR,callerR,usedR⟩:=
      ih (i+1) rows z (by omega) pz numZ opZ nextWidth' sizeD im
    have chain : run Q ω a ((3+s+9)+t)=run Q ω z t:=by rw [run_add,run_add,run_add]
    refine ⟨(3+s+9)+t,?_⟩
    dsimp only
    rw [chain]
    refine ⟨pr,ri.trans (zi.trans (di.trans bi)),ro.trans (zo.trans (dout.trans bo)),rc.trans (zc.trans (dc.trans bc)),
      ?_,ptrR,idxR,?_,?_,?_⟩
    · simpa only [rows,lemma92TextLaneStackReset_resetRowsNext _ _ _ _ _ _ _ live] using ready
    · intro j hj;exact (tailR j hj).trans ((lastBits j).trans ((bitsD j hj).trans (firstBits j)))
    · intro r hr hi;exact (callerR r hr hi).trans ((keepZ r (Or.inl (by omega))).trans
        ((fd r (Or.inr (by omega)) hi).trans (fb r (by omega) (by omega))))
    · intro v hv
      apply (run_written_mono Q ω a hv).trans
      rw [chain]
      have ub : b.written⊆a.written∪arena:=useB.trans (Finset.union_subset_union_right low)
      have small : Finset.range 51∪guardedRecordArea base limit w⊆arena :=
        Finset.union_subset ((Finset.range_mono (by decide : 51≤57)).trans low) Finset.subset_union_right
      have ud : d.written⊆a.written∪arena:=(usedD s le_rfl).trans
        (Finset.union_subset ub (small.trans Finset.subset_union_right))
      have uz : z.written⊆a.written∪arena:=useZ.trans (Finset.union_subset ud (low.trans Finset.subset_union_right))
      exact (usedR t le_rfl).trans (Finset.union_subset uz Finset.subset_union_right)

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

theorem reset_trained_text_stack (k : ℕ) : ∃ W : ℕ, ∀ cw,W≤ cw → ∃ K : ℕ,
    ∀ {σ : ℕ} (P T : List (Fin σ)) (seed : Seeds σ P.length),
    1≤ P.length → P.length≤ T.length → 3≤ T.length → σ≤ T.length^k →
    ∀ h,h≤ topIndex (seededBuild P T seed) →
    let m:=P.length
    let n:=T.length
    let B:=seededBuild P T seed
    let counts:=trainedCounts B
    let w:=cw*ell n
    let base:=promotionHeapBase w σ m
    let limit:=trainedHeapBits σ m n B h
    let arena:=trainedParentArena w σ m n B h
    ∀ {Q : Program} {e : ℕ},ResetStackAt Q e → ∀ (ω : ℕ→BitVec w) (payload : ℕ→List Bool) (a : Config w),
    a.pc=e → (a.mem 55).toNat=h → TextResetScanRegs a σ m n 0 base 0 →
    a.mem 53=BitVec.ofNat w (levelBits σ m 1) →
    (∀ j< h,(payload j).length=countPayloadBits σ m n j (counts j)) →
    HeaderImage a base 0 (countRecordHeap h counts payload) → a.written⊆arena →
    ∃ t,let z:=run Q ω a t
      z.pc=e+192 ∧ z.input=a.input ∧ z.output=a.output ∧ z.coinPos=a.coinPos ∧
      HeaderImage z base 0 (countRecordHeap h counts (resetRowsFrom w σ m h 0 counts payload)) ∧
      (z.mem 1).toNat=limit ∧ (z.mem 14).toNat=h ∧
      (∀ j,limit≤ j → readBit z.mem base j=readBit a.mem base j) ∧
      (∀ r,57≤ r → r< base → z.mem r=a.mem r) ∧
      ∀ s≤ t,(run Q ω a s).written⊆arena ∧
        (spaceBits w (run Q ω a s):ℝ)≤ K*Real.logb 2 n*Real.logb 2 (Real.logb 2 n) := by
  obtain ⟨W,fit⟩:=text_reset_word_bounds k
  refine ⟨W,?_⟩
  intro cw hcw
  obtain ⟨K,cost⟩:=trained_parent_space k cw
  refine ⟨K,?_⟩
  intro σ P T seed hm mn hn alphabet h live m n B counts w base limit arena Q e site ω payload a
    pc height op next sizes image old
  obtain ⟨big,heightFits,countFits,room,wordEnd,addrEnd⟩:=fit P T seed hm mn hn alphabet
    (Nat.mul_le_mul_right (ell n) hcw) h live
  have safe : 57≤ base:= (by decide : 57≤512).trans ((Nat.le_add_right 512 _).trans (Nat.le_add_right _ 1))
  obtain ⟨t,exitp,ii,oo,cc,newImage,ptr,idx,tail,caller,used⟩:=reset_text_stack_from site ω counts
    safe big heightFits countFits room wordEnd addrEnd h 0 payload a (by omega) pc height op next sizes image
  refine ⟨t,exitp,ii,oo,cc,newImage,ptr,idx,tail,caller,?_⟩
  have registers : Finset.range 57⊆arena:=(Finset.range_mono (by decide : 57≤512)).trans
    (Finset.subset_union_left.trans Finset.subset_union_left)
  have within : Finset.range 57∪guardedRecordArea base limit w⊆arena:=
    Finset.union_subset registers Finset.subset_union_right
  intro s hs
  have inside:=(used s hs).trans (Finset.union_subset old within)
  exact ⟨inside,cost P T seed hm mn hn alphabet h live _ inside⟩

end ExactPatternStream.ImplementationProof
end

/- Stage.TextPhaseRegisters -/
section
namespace ExactPatternStream.ImplementationProof
open DynBrooks MachineProof PackedRAM CounterProof SeedRow

private theorem lemma92TextPhaseRegisters_toWord {w : ℕ} {x : BitVec w} {v : ℕ} (h : x.toNat=v) : x=BitVec.ofNat w v:=by rw [←h];simp

set_option maxRecDepth 5000 in
set_option maxHeartbeats 1200000 in
theorem phase_constant_values {w σ m n base height : ℕ} (c : Config w)
    (heightWord : (c.mem 14).toNat=height) (word : (c.mem 327).toNat=w) (heap : (c.mem 328).toNat=base)
    (slots : (c.mem 331).toNat=slotBits (kCnt σ m) n) (prime : (c.mem 192).toNat=hashPrime (hashB σ m))
    (alpha : (c.mem 171).toNat=σ) (rootWidth : c.mem 12=BitVec.ofNat w (levelBits σ m 0))
    (upper : (c.mem 330).toNat=levelBits σ m 1) (hash : (c.mem 141).toNat=hashB σ m)
    (size : (c.mem 75).toNat=Nat.clog 2 (m+σ)) (fields : PackedCounterFields σ m c) :
    TextScanConstants σ m n base height (regEval phaseConstantOps c.mem) := by
  let z:=regEval phaseConstantOps c.mem
  have scale : z 245=BitVec.ofNat w (340*hashB σ m) := by
    let four : BitVec w:=(1+1)*(1+1)
    change (((four*four+1)*(four+1))*four)*c.mem 141=_
    rw [lemma92TextPhaseRegisters_toWord hash]
    simp only [four,show (1 : BitVec w)=BitVec.ofNat w 1 from rfl,←BitVec.ofNat_add,←BitVec.ofNat_mul]
  have l : z 250=BitVec.ofNat w (bigL σ m):=by
    let two:=c.mem 75+c.mem 75
    change two+two+(two+two)=_
    simp only [two,lemma92TextPhaseRegisters_toWord size,BitVec.ofNat_add_ofNat,bigL];congr 1;omega
  have move (r s : ℕ) (h : (r,s)∈([(235,14),(238,327),(239,328),(244,331),(246,192),(247,171),
      (248,10),(249,84),(251,12),(252,330),(256,5)] : List (ℕ×ℕ))) : z r=c.mem s := by
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with h|h|h|h|h|h|h|h|h|h|h <;> cases h <;> simp [z,phaseConstantOps,regEval,Assignment.apply,RegOp.eval]
  have num (r s : ℕ) (h) := congrArg BitVec.toNat (move r s h)
  refine ⟨(num 235 14 (by decide)).trans heightWord,rfl,(num 238 327 (by decide)).trans word,
    (num 239 328 (by decide)).trans heap,(num 244 331 (by decide)).trans slots,
    (num 256 5 (by decide)).trans fields.precision,scale,(num 246 192 (by decide)).trans prime,
    (num 247 171 (by decide)).trans alpha,(num 248 10 (by decide)).trans fields.exponent,
    (num 249 84 (by decide)).trans fields.mantRadix,l,(move 251 12 (by decide)).trans rootWidth,
    (move 252 330 (by decide)).trans (lemma92TextPhaseRegisters_toWord upper)⟩

theorem phase_reset_values {w σ m n base height : ℕ} (a z : Config w)
    (live : TextScanConstants σ m n base height a.mem) (actual : z.mem=regEval phaseResetOps a.mem) :
    TextResetScanRegs z σ m n 0 base 0 ∧ z.mem 53=BitVec.ofNat w (levelBits σ m 1) ∧
      (z.mem 55).toNat=height ∧ TextScanConstants σ m n base height z.mem := by
  have stay (r : ℕ) (h : 57≤ r) : z.mem r=a.mem r:=by
    rw [actual];apply regEval_preserves;intro bad
    exact h.not_gt (Finset.mem_range.mp ((by decide : regCells phaseResetOps⊆Finset.range 57) bad))
  have same:=live.congrMem (b:=z.mem) (fun r hr=> stay r (by
    have : ∀ j∈textConstantRegs,57≤ j:=by decide
    exact this r hr))
  refine ⟨?_,?_,?_,same⟩
  · constructor <;> simp [actual,phaseResetOps,regEval,Assignment.apply,RegOp.eval,live.word,live.heap,
      live.scale,live.rootTerm,live.rootBits,lemma92TextPhaseRegisters_toWord live.slots]
  · simpa [actual,phaseResetOps,regEval,Assignment.apply,RegOp.eval] using live.upperBits
  · simpa [actual,phaseResetOps,regEval,Assignment.apply,RegOp.eval] using live.heightWord

end ExactPatternStream.ImplementationProof
end

/- Stage.TerminalHandoffRAM -/
section
namespace ExactPatternStream.MachineProof
open DynBrooks

theorem terminal_handoff_block {w : ℕ} (Q : Program) (ω : ℕ → BitVec w)
    (z : Config w)
    (code : ∀ j< terminalHandoffOps.length,
      Q[z.pc+j]? = terminalHandoffOps[j]?.map Assignment.instr)
    (counting : Bool) (mode : z.mem 3 = bitWord w counting) (unit : z.mem 8 = 1) :
    let d := run Q ω z terminalHandoffOps.length
    d.pc=z.pc+terminalHandoffOps.length ∧ d.input=z.input ∧ d.output=z.output ∧
    d.coinPos=z.coinPos ∧ d.written=z.written ∪ regCells terminalHandoffOps ∧
    d.mem 19=z.mem 4 ∧ d.mem 20=z.mem 5 ∧ d.mem 26=z.mem 16 ∧ d.mem 27=z.mem 17 ∧
    d.mem 1=(if counting then z.mem 1 else z.mem 174) ∧
    d.mem 6=(if counting then z.mem 175 else 1) ∧
    d.mem 3=(if counting then z.mem 2 else 0) ∧
    d.mem 30=bitWord w (decide (z.mem 14=0)) ∧ d.mem 8=z.mem 8 ∧
    d.mem 32=z.mem 32 := by
  obtain ⟨pc,mem,inp,out,coin,writes⟩ := reg_circuit Q ω terminalHandoffOps z code
  refine ⟨pc,inp,out,coin,writes,?_⟩
  rw [mem]
  cases counting <;> by_cases root : z.mem 14=0#w <;>
    simp [regEval,terminalHandoffOps,eqOps,Assignment.apply,RegOp.eval,
      Function.update,mode,unit,bitWord,root]

end ExactPatternStream.MachineProof
end

/- Stage.TerminalProbePrepare -/
section
namespace ExactPatternStream.MachineProof
open DynBrooks

theorem terminal_probe_prepare {w : ℕ} (Q : Program) (ω : ℕ→BitVec w) (z : Config w)
    (code : ∀ j< terminalProbePrepareOps.length,
      Q[z.pc+j]?=terminalProbePrepareOps[j]?.map Assignment.instr)
    (unit : z.mem 8=1) :
    let d := run Q ω z terminalProbePrepareOps.length
    d.pc=z.pc+terminalProbePrepareOps.length ∧ d.input=z.input ∧ d.output=z.output ∧
    d.coinPos=z.coinPos ∧ d.written=z.written∪regCells terminalProbePrepareOps ∧
    d.mem 174=(if z.mem 14=0 then 0 else BitVec.allOnes w) ∧
    d.mem 175=(if z.mem 14=0 then 1 else z.mem 1 &&& 1) ∧
    ∀ i∉({21,30,23,174,175} : Finset ℕ),d.mem i=z.mem i := by
  obtain ⟨pc,mem,inp,out,coin,writes⟩ := reg_circuit Q ω terminalProbePrepareOps z code
  refine ⟨pc,inp,out,coin,writes,?_⟩
  rw [mem]
  have frame (i : ℕ) (h : i∉({21,30,23,174,175} : Finset ℕ)) :
      regEval terminalProbePrepareOps z.mem i=z.mem i := by
    simp only [Finset.mem_insert,Finset.mem_singleton,not_or] at h
    obtain ⟨h21,h30,h23,h174,h175⟩ := h
    simp [regEval,terminalProbePrepareOps,eqOps,Assignment.apply,
      Function.update_of_ne,h21,h30,h23,h174,h175]
  refine ⟨?_,?_,frame⟩
  all_goals by_cases root : z.mem 14=0#w <;>
    simp [regEval,terminalProbePrepareOps,eqOps,Assignment.apply,
      RegOp.eval,Function.update,unit,root,BitVec.neg_one_eq_allOnes]

end ExactPatternStream.MachineProof
end

/- Stage.TerminalReporterStart -/
section
namespace ExactPatternStream.MachineProof
open DynBrooks ImplementationProof OnlineReport

theorem terminal_reporter_start {w p : ℕ} [NeZero p] (Q : Program) (ω : ℕ → BitVec w)
    (z : Config w) (a : ZMod p) (pat : ℕ × ZMod p) (symbol : Label)
    (count height : ℕ) (counting : Bool) (symbolWord : BitVec w)
    (code : ∀ j< terminalStartOps.length,Q[z.pc+j]? = terminalStartOps[j]?.map Assignment.instr)
    (rep : TerminalProbeResult z a pat symbol count height counting symbolWord)
    (fits : count+1 < 2^w) :
    let d := run Q ω z terminalStartOps.length
    d.pc=z.pc+terminalStartOps.length ∧ d.input=z.input ∧ d.output=z.output ∧
    d.coinPos=z.coinPos ∧ d.written ⊆ z.written ∪ (regCells terminalHandoffOps ∪ regCells reporterInitOps) ∧
    ReporterMemory a pat symbol (bareInit pat symbol (triggerStart count (decide (height=0)))) d.mem ∧
    d.mem 1=symbolWord ∧ d.mem 2=symbolWord ∧ d.mem 32=z.mem 32 := by
  let h := terminalHandoffOps.length
  let mid := run Q ω z h
  have leftCode (j : ℕ) (hj : j< h) :
      Q[z.pc+j]? = terminalHandoffOps[j]?.map Assignment.instr := by
    have step := code j (by simp only [terminalStartOps,List.length_append]; dsimp [h] at hj; omega)
    simpa only [terminalStartOps,List.getElem?_append_left hj] using step
  obtain ⟨midPc,inp,out,coin,writes,len,val,base,prime,label,alpha,countWord,first,unit,clock⟩ :=
    terminal_handoff_block Q ω z leftCode counting rep.mode rep.unit
  change mid.pc = z.pc+h at midPc
  have rightCode (j : ℕ) (hj : j < reporterInitOps.length) :
      Q[mid.pc+j]? = reporterInitOps[j]?.map Assignment.instr := by
    have step := code (h+j) (by simp [terminalStartOps,h,hj])
    rw [midPc,Nat.add_assoc,step]
    simp [terminalStartOps,h,List.getElem?_append_right (by omega : h≤ h+j)]
  have root : (z.mem 14 = 0) ↔ height=0 := by
    rw [BitVec.toNat_eq,rep.heightValue]
    rfl
  have first' : mid.mem 30 = bitWord w (decide (height=0)) := by
    simpa only [root] using first
  have params : ReporterParameters count a pat symbol mid.mem :=
    ⟨countWord.trans rep.countWord,alpha.trans rep.alpha,unit.trans rep.unit,
      (congrArg BitVec.toNat len).trans rep.len,(congrArg BitVec.toNat val).trans rep.val,
      (congrArg BitVec.toNat base).trans rep.base,(congrArg BitVec.toNat prime).trans rep.prime⟩
  obtain ⟨done,copy⟩ := initialize_reporter_memory Q ω mid a pat symbol (decide (height=0))
    rightCode first' fits params
  dsimp only
  rw [terminalStartOps,List.length_append,run_add]
  refine ⟨done.pc.trans (by rw [midPc,Nat.add_assoc]),done.input.trans inp,done.output.trans out,
    done.coins.trans coin,?_,done.memory,?_,?_,?_⟩
  · apply done.footprint.trans
    rw [writes,Finset.union_assoc]
  · exact (done.frame 1 (by decide)).trans (label.trans rep.selected)
  · exact copy.trans ((done.frame 1 (by decide)).trans (label.trans rep.selected))
  · exact (done.frame 32 (by decide)).trans clock

theorem terminal_reporter_enters_text {w p textRead readReg : ℕ} [NeZero p]
    (Q : Program) (ω : ℕ → BitVec w) (z : Config w) (a : ZMod p)
    (pat : ℕ × ZMod p) (symbol : Label) (count height : ℕ) (counting : Bool)
    (symbolWord : BitVec w)
    (code : ∀ j< terminalStartOps.length,Q[z.pc+j]?=terminalStartOps[j]?.map Assignment.instr)
    (jump : Q[z.pc+terminalStartOps.length]?=some (.jmp textRead))
    (readAt : Q[textRead]?=some (.read readReg))
    (rep : TerminalProbeResult z a pat symbol count height counting symbolWord)
    (fits : count+1<2^w) (empty : z.input=[]) (quiet : z.output=[]) :
    ∃ d, Reach Q ω z d ∧ IsCompleted Q d ∧ d.pc=textRead ∧ d.input=[] ∧ d.output=[] ∧
      ReporterMemory a pat symbol (bareInit pat symbol (triggerStart count (decide (height=0)))) d.mem ∧
      d.mem 1=symbolWord ∧ d.mem 2=symbolWord ∧ d.mem 32=z.mem 32 ∧
      d.written⊆z.written ∪ (regCells terminalHandoffOps ∪ regCells reporterInitOps) := by
  let c := run Q ω z terminalStartOps.length
  obtain ⟨pc,inp,out,_,charge,memory,label,second,clock⟩ :=
    terminal_reporter_start Q ω z a pat symbol count height counting symbolWord code rep fits
  let d := {c with pc:=textRead}
  have fetch : Q[c.pc]?=some (.jmp textRead) := by rw [pc]; exact jump
  have next : step Q ω c = d := by simp [step,fetch,d]
  have reached : Reach Q ω z d := ⟨terminalStartOps.length+1,by rw [run_succ]; exact next⟩
  have completed : IsCompleted Q d := ⟨⟨readReg,readAt⟩,inp.trans empty⟩
  exact ⟨d,reached,completed,rfl,inp.trans empty,out.trans quiet,memory,label,second,clock,charge⟩

end ExactPatternStream.MachineProof
end

/- Stage.TerminalReporterFrame -/
section
namespace ExactPatternStream.MachineProof
open DynBrooks

private theorem lemma92TerminalReporterFrame_reg_eval_unchanged {w : ℕ} (ops : List Assignment) (mem : ℕ→BitVec w)
    (i : ℕ) (keep : i∉regCells ops) : regEval ops mem i=mem i := by
  induction ops generalizing mem with
  | nil => rfl
  | cons op ops ih =>
    have outside : i≠op.dst ∧ i∉regCells ops := by
      simpa [regCells] using keep
    change regEval ops (op.apply mem) i=mem i
    rw [ih _ outside.2]
    exact Function.update_of_ne outside.1 _ _

theorem terminal_reporter_arrival_frame {w textRead : ℕ}
    (Q : Program) (ω : ℕ→BitVec w) (c : Config w)
    (code : ∀ j< terminalStartOps.length,Q[c.pc+j]?=terminalStartOps[j]?.map Assignment.instr)
    (jump : Q[c.pc+terminalStartOps.length]?=some (.jmp textRead)) :
    let d := run Q ω c (terminalStartOps.length+1)
    d.pc=textRead ∧ (∀ i∉regCells terminalStartOps,d.mem i=c.mem i) ∧
      d.written=c.written∪regCells terminalStartOps ∧ d.output=c.output ∧
      d.input=c.input ∧ d.coinPos=c.coinPos := by
  let b := run Q ω c terminalStartOps.length
  obtain ⟨pc,mem,input,output,coins,charge⟩ := reg_circuit Q ω terminalStartOps c code
  have stepToRead : step Q ω b={b with pc:=textRead} := by
    have fetch : Q[b.pc]?=some (.jmp textRead) := pc.symm ▸ jump
    simp [step,fetch]
  dsimp only
  rw [run_succ,show run Q ω c terminalStartOps.length=b from rfl,stepToRead]
  refine ⟨rfl,?_,charge,output,input,coins⟩
  intro i hi
  change b.mem i=c.mem i
  rw [mem]
  exact lemma92TerminalReporterFrame_reg_eval_unchanged _ _ i hi

end ExactPatternStream.MachineProof
end

/- Stage.TrainedTerminalHandoff -/
section
namespace ExactPatternStream.MachineProof
open DynBrooks CompletenessProof SoundProof ImplementationProof OnlineReport

theorem trained_terminal_handoff {w σ p textRead readReg : ℕ} [NeZero p]
    (Q : Program) (ω : ℕ→BitVec w) (z : Config w) (P T : List (Fin σ)) (seed : Seeds σ P.length)
    (a : ZMod p) (hm : 1≤ P.length)
    (code : ∀ j< trainedTerminalOps.length,Q[z.pc+j]?=trainedTerminalOps[j]?.map Assignment.instr)
    (jump : Q[z.pc+trainedTerminalOps.length]?=some (.jmp textRead))
    (readAt : Q[textRead]?=some (.read readReg)) :
    let B := seededBuild P T seed
    let h := topIndex B
    let L := lvl B h
    let terminal := discoverDigest a (.symbol (patternHead L)) (0,0) (patternTail L)
    let enc := packedLabelWord w σ P.length h
    let symbol := terminalSymbol L
    let pat := fR a L.Res
    trainingProbeRep enc z terminal.1.1 →
    (z.mem 4).toNat=terminal.1.2.1 → (z.mem 5).toNat=terminal.1.2.2.val →
    (z.mem 16).toNat=a.val → (z.mem 17).toNat=p → z.mem 8=1 →
    (z.mem 14).toNat=h →
    levelBits σ P.length h< w → L.c+1<2^w → z.input=[] → z.output=[] →
    ∃ d, Reach Q ω z d ∧ IsCompleted Q d ∧ d.pc=textRead ∧ d.input=[] ∧ d.output=[] ∧
      ReporterMemory a pat symbol (bareInit pat symbol (triggerStart L.c (decide (h=0)))) d.mem ∧
      (∀ x, Coded σ P.length h x → (enc x=d.mem 1 ↔ x=symbol)) ∧
      d.mem 2=d.mem 1 ∧ d.mem 32=z.mem 32 ∧ d.coinPos=z.coinPos ∧
      (∀ i∉regCells terminalProbePrepareOps∪regCells terminalStartOps,d.mem i=z.mem i) ∧
      d.written⊆z.written∪(regCells terminalProbePrepareOps∪(regCells terminalHandoffOps∪regCells reporterInitOps)) := by
  intro B h L terminal enc symbol pat probe dl dv base prime unit height room fit empty quiet
  obtain ⟨_,digest,mode⟩ := discover_terminal a (seededF seed) (rawStr P) (rawStr T)
  change terminal.1.2=pat at digest
  change terminal.1.1=(if L.c=0 then .symbol (patternHead L) else .counting (patternHead L) symbol L.c) at mode
  rw [mode] at probe
  rw [digest] at dl dv
  let t := terminalProbePrepareOps.length
  let mid := run Q ω z t
  have left (j : ℕ) (hj : j< t) : Q[z.pc+j]?=terminalProbePrepareOps[j]?.map Assignment.instr := by
    have s := code j (by change j<(_++_:List Assignment).length; rw [List.length_append]; omega)
    simpa only [trainedTerminalOps,List.getElem?_append_left hj] using s
  obtain ⟨pc,inp,out,coins,writes,fallback,alpha,frame⟩ := terminal_probe_prepare Q ω z left unit
  change mid.pc=z.pc+t at pc
  have right (j : ℕ) (hj : j< terminalStartOps.length) :
      Q[mid.pc+j]?=terminalStartOps[j]?.map Assignment.instr := by
    have s := code (t+j) (by simp [trainedTerminalOps,t,hj])
    rw [pc,Nat.add_assoc,s]
    simp [trainedTerminalOps,t,List.getElem?_append_right (by omega : t≤ t+j)]
  have jump' : Q[mid.pc+terminalStartOps.length]?=some (.jmp textRead) := by
    simpa only [pc,trainedTerminalOps,List.length_append,Nat.add_assoc,t] using jump
  have root : (z.mem 14=0) ↔ h=0 := by rw [BitVec.toNat_eq,height]; rfl
  change mid.mem 174=_ at fallback
  change mid.mem 175=_ at alpha
  simp only [root] at fallback
  simp only [root] at alpha
  let actual := terminalProbeWord w σ P.length h L
  have rep : TerminalProbeResult mid a pat symbol L.c h (decide (L.c≠0)) actual := by
    obtain ⟨missing,learned⟩ := terminal_probe_label_domain P T seed hm
    refine ⟨?_,?_,?_,?_,(congrArg BitVec.toNat (frame 4 (by decide))).trans dl,
      (congrArg BitVec.toNat (frame 5 (by decide))).trans dv,
      (congrArg BitVec.toNat (frame 16 (by decide))).trans base,
      (congrArg BitVec.toNat (frame 17 (by decide))).trans prime,
      (frame 8 (by decide)).trans unit,(congrArg BitVec.toNat (frame 14 (by decide))).trans height⟩
    · rw [frame 3 (by decide)]
      by_cases zero : L.c=0
      · simp only [if_pos zero,trainingProbeRep] at probe
        simpa [zero,bitWord] using probe.2
      · simp only [if_neg zero,trainingProbeRep] at probe
        simpa [zero,bitWord] using probe.2.1
    · by_cases zero : L.c=0
      · simpa [actual,terminalProbeWord,zero] using fallback
      · have pr : z.mem 3=1 ∧ z.mem 1=enc symbol ∧ z.mem 2=BitVec.ofNat w L.c := by
          simp only [if_neg zero,trainingProbeRep] at probe
          exact probe.2
        simpa only [actual,terminalProbeWord,if_neg zero,decide_eq_true zero,if_true] using (frame 1 (by decide)).trans pr.2.1
    · by_cases zero : L.c=0
      · have raw : symbol=default := missing zero
        simp [zero,raw,default_label_is_raw_zero,alphaOf,bitWord]
      · have pr : z.mem 3=1 ∧ z.mem 1=enc symbol ∧ z.mem 2=BitVec.ofNat w L.c := by
          simp only [if_neg zero,trainingProbeRep] at probe
          exact probe.2
        obtain ⟨coded,clean⟩ := learned zero
        have source := packed_alpha_source coded room.le
        simp only [decide_eq_false clean,Bool.not_false,bitWord,if_true] at source
        simp only [decide_eq_true zero,if_true,alpha,pr.2.1]
        exact source
    · by_cases zero : L.c=0
      · simp [zero]
      · have pr : z.mem 3=1 ∧ z.mem 1=enc symbol ∧ z.mem 2=BitVec.ofNat w L.c := by
          simp only [if_neg zero,trainingProbeRep] at probe
          exact probe.2
        simpa only [decide_eq_true zero,if_true] using (frame 2 (by decide)).trans pr.2.2
  obtain ⟨d,reach,completed,atRead,ins,outs,mem,word,copy,clock,charge⟩ :=
    terminal_reporter_enters_text Q ω mid a pat symbol L.c h (decide (L.c≠0)) actual right jump'
      readAt rep fit (inp.trans empty) (out.trans quiet)
  have fromZ : Reach Q ω z mid := ⟨t,rfl⟩
  let last := run Q ω mid (terminalStartOps.length+1)
  obtain ⟨lastPC,lastFrame,_,_,lastInput,lastCoins⟩ :=
    terminal_reporter_arrival_frame Q ω mid right jump'
  have lastReady : IsCompleted Q last :=
    ⟨⟨readReg,lastPC.symm ▸ readAt⟩,lastInput.trans (inp.trans empty)⟩
  obtain ⟨s,stopped⟩ := reach
  have equal : last=d := (completed_unique Q ω mid lastReady (stopped.symm ▸ completed)).trans stopped
  have keep (i : ℕ) (hi : i∉regCells terminalProbePrepareOps∪regCells terminalStartOps) :
      d.mem i=z.mem i := by
    have cells : regCells terminalProbePrepareOps=({21,30,23,174,175} : Finset ℕ) := by decide
    simp only [Finset.mem_union,not_or,cells] at hi
    rw [←equal]
    exact (lastFrame i hi.2).trans (frame i hi.1)
  refine ⟨d,fromZ.trans ⟨s,stopped⟩,completed,atRead,ins,outs,mem,?_,copy.trans word.symm,
    clock.trans (frame 32 (by decide)),equal ▸ lastCoins.trans coins,keep,?_⟩
  · intro x legal
    rw [word]
    exact terminal_probe_comparison P T seed hm legal room
  · rw [writes,Finset.union_assoc] at charge
    exact charge

end ExactPatternStream.MachineProof
end

/- Stage.TrainedTerminalCode -/
section
namespace ExactPatternStream.MachineProof
open DynBrooks PackedRAM

theorem trained_terminal_cells :
    regCells terminalProbePrepareOps∪regCells terminalStartOps⊆Finset.range 177 := by decide

end ExactPatternStream.MachineProof
end

/- Stage.TextPhasePrepare -/
section
namespace ExactPatternStream.ImplementationProof
open DynBrooks MachineProof PackedRAM CounterProof SeedRow

set_option maxRecDepth 7000

theorem PhaseRegisterRun.trans {w : ℕ} {Q : Program} {ω : ℕ→BitVec w} {a b c : Config w}
    (ab : PhaseRegisterRun Q ω a b) (bc : PhaseRegisterRun Q ω b c) : PhaseRegisterRun Q ω a c :=
  ⟨ab.reach.trans bc.reach,bc.input.trans ab.input,bc.output.trans ab.output,bc.coins.trans ab.coins,
   bc.writes.trans (Finset.union_subset ab.writes Finset.subset_union_right)⟩

theorem phase_copy_bank {w src dst n e : ℕ} {Q : Program} (ω : ℕ→BitVec w) (a : Config w) (pc : a.pc=e)
    (apart : src+n≤ dst ∨ dst+n≤ src) (safe : dst+n≤512)
    (site : ∀ i< n,Q[e+i]?=(copyBank src dst n)[i]?.map Assignment.instr) :
    let b:=run Q ω a n
    b.pc=e+n ∧ PhaseRegisterRun Q ω a b ∧ (∀ i< n,b.mem (dst+i)=a.mem (src+i)) ∧
      ∀ j,j< dst ∨ dst+n≤ j → b.mem j=a.mem j := by
  obtain ⟨p,copy,other,ii,oo,cc,used⟩:=copy_register_bank ω a apart (pc.symm ▸ site)
  refine ⟨p.trans (congrArg (·+n) pc),⟨⟨n,rfl⟩,ii,oo,cc,?_⟩,copy,other⟩
  intro j hj;rcases (used j).mp hj with h|h
  · exact Finset.mem_union_left _ h
  · exact Finset.mem_union_right _ (Finset.mem_range.mpr (by omega))

private theorem lemma92TextPhasePrepare_phase_regs {w e : ℕ} {Q : Program} (ω : ℕ→BitVec w) (a : Config w) (pc : a.pc=e)
    (ops : List Assignment) (site : ∀ i< ops.length,Q[e+i]?=ops[i]?.map Assignment.instr)
    (safe : regCells ops⊆Finset.range 512) :
    let b:=run Q ω a ops.length
    b.pc=e+ops.length ∧ PhaseRegisterRun Q ω a b ∧ b.mem=regEval ops a.mem ∧
      ∀ r,r∉regCells ops → b.mem r=a.mem r := by
  obtain ⟨p,mem,ii,oo,cc,used⟩:=reg_circuit Q ω ops a (pc.symm ▸ site)
  refine ⟨p.trans (congrArg (·+_) pc),⟨⟨_,rfl⟩,ii,oo,cc,?_⟩,mem,?_⟩
  · rw [used];exact Finset.union_subset_union_right safe
  · intro r hr;rw [mem];exact regEval_preserves _ _ r hr

set_option maxRecDepth 5000 in
set_option maxHeartbeats 1100000 in
theorem phase_prepare_reset {w σ h e read : ℕ} {Q : Program} (site : TextPhaseAt Q e read) (ω : ℕ→BitVec w)
    (P T : List (Fin σ)) (seed : Seeds σ P.length) (payload : ℕ→List Bool) (initial : ℕ→ℕ)
    (c : Config w) (pc : c.pc=e) (data : PatternPassStorage P T seed h c payload initial)
    (upper : 0< h) (positive : 0< bigL σ P.length) (fit : levelBits σ P.length 1≤ w) (margin : 4*(σ+2)<2^w) :
    let m:=P.length
    let n:=T.length
    let base:=promotionHeapBase w σ m
    ∃ z,PhaseRegisterRun Q ω c z ∧ z.pc=e+96 ∧ TextResetScanRegs z σ m n 0 base 0 ∧
      (z.mem 55).toNat=h ∧ z.mem 53=BitVec.ofNat w (levelBits σ m 1) ∧ TextScanConstants σ m n base h z.mem ∧
      (∀ i<33,z.mem (456+i)=c.mem i) ∧ ∀ j,512≤ j → z.mem j=c.mem j := by
  intro m n base
  let a:=run Q ω c 33
  obtain ⟨pa,ca,save,fa⟩:=phase_copy_bank ω c pc (Or.inl (by decide)) (by decide) site.save
  have hw : 0< w:=by by_contra! z;simp [show w=0 by omega] at margin
  have aa : (a.mem 171).toNat=σ:=(congrArg BitVec.toNat (fa 171 (by decide))).trans data.alphabet
  have arg : (regEval parameterAlphabetOps a.mem 0).toNat=σ+2:=by
    simp [parameterAlphabetOps,regEval,Assignment.apply,RegOp.eval,BitVec.toNat_add,aa,BitVec.toNat_one hw,
      Nat.mod_eq_of_lt (by omega : σ+1<2^w),Nat.mod_eq_of_lt (by omega : σ+1+1<2^w)]
  obtain ⟨b,ab,pb,bMem,bi,bo,bc,bw⟩:=run_parameter_log site.root ω a pa arg (by omega) margin (by decide) (by decide)
  have ab' : PhaseRegisterRun Q ω a b:=⟨ab,bi,bo,bc,bw.trans (Finset.union_subset_union_right (Finset.range_mono (by decide)))⟩
  have fb (r : ℕ) (hr : 4< r) (ne : r≠12) : b.mem r=a.mem r:=by
    rw [bMem r hr,Function.update_of_ne ne];apply regEval_preserves
    simp [regCells,parameterAlphabetOps];omega
  have root : b.mem 12=BitVec.ofNat w (levelBits σ m 0):=by simpa [levelBits] using bMem 12 (by decide)
  have baseReg (r : ℕ) (h₁ : 12< r) (h₂ : r<456) : b.mem r=c.mem r:=(fb r (by omega) (by omega)).trans (fa r (Or.inl h₂))
  let d:=run Q ω b 17
  obtain ⟨bd,pd,fields,_,_,_,_⟩:=trained_counter_fields ω b (show b.pc=e+46 from pb) site.count positive fit
    ((congrArg BitVec.toNat (baseReg 141 (by decide) (by decide))).trans data.hash)
    ((congrArg BitVec.toNat (baseReg 75 (by decide) (by decide))).trans data.size)
  have bd' : PhaseRegisterRun Q ω b d:=⟨bd.reach,bd.input,bd.output,bd.coins,
    bd.writes.trans (Finset.union_subset_union_right (by decide))⟩
  have fd (r : ℕ) (hr : r∉firstCounterScratch) (h₁ : 12< r) (h₂ : r<456) : d.mem r=c.mem r:=
    (bd.frame r hr).trans (baseReg r h₁ h₂)
  have num (r : ℕ) (hr h₁ h₂) := congrArg BitVec.toNat (fd r hr h₁ h₂)
  have upperWord : (c.mem 330).toNat=levelBits σ m 1:=by simpa [levelBits,show h≠0 by omega,m] using data.label
  let v:=run Q ω d 23
  obtain ⟨pv,dv,mv,fv⟩:=lemma92TextPhasePrepare_phase_regs ω d (show d.pc=e+63 from pd.trans (by omega)) phaseConstantOps site.constants (by decide)
  change v.pc=e+63+23 at pv
  change ∀ r,r∉regCells phaseConstantOps → v.mem r=d.mem r at fv
  have constants : TextScanConstants σ m n base h v.mem := by
    rw [show v.mem=_ from mv]
    exact phase_constant_values d ((num 14 (by decide) (by decide) (by decide)).trans data.level)
      ((num 327 (by decide) (by decide) (by decide)).trans data.word) ((num 328 (by decide) (by decide) (by decide)).trans data.base)
      ((num 331 (by decide) (by decide) (by decide)).trans data.slot) ((num 192 (by decide) (by decide) (by decide)).trans data.prime)
      ((num 171 (by decide) (by decide) (by decide)).trans data.alphabet) ((bd.frame 12 (by decide)).trans root)
      ((num 330 (by decide) (by decide) (by decide)).trans upperWord) ((num 141 (by decide) (by decide) (by decide)).trans data.hash)
      ((num 75 (by decide) (by decide) (by decide)).trans data.size) fields
  let z:=run Q ω v 10
  obtain ⟨pz,vz,mz,fz⟩:=lemma92TextPhasePrepare_phase_regs ω v (show v.pc=e+86 from pv) phaseResetOps site.reset (by decide)
  change z.pc=e+86+10 at pz
  change ∀ r,r∉regCells phaseResetOps → z.mem r=v.mem r at fz
  obtain ⟨regs,wid,ht,C⟩:=phase_reset_values v z constants mz
  have high (j : ℕ) (hj : 456≤ j) : z.mem j=a.mem j := by
    calc
      z.mem j = v.mem j := fz j (fun bad=> by have := Finset.mem_range.mp ((by decide : regCells phaseResetOps⊆Finset.range 57) bad);omega)
      _ = d.mem j := fv j (fun bad=> by have := Finset.mem_range.mp ((by decide : regCells phaseConstantOps⊆Finset.range 257) bad);omega)
      _ = b.mem j := bd.frame j (fun bad=> by have := Finset.mem_range.mp ((by decide : firstCounterScratch⊆Finset.range 85) bad);omega)
      _ = a.mem j := fb j (by omega) (by omega)
  exact ⟨z,ca.trans (ab'.trans (bd'.trans (dv.trans vz))),pz,regs,ht,wid,C,
    fun i hi=>(high _ (by omega)).trans (by simpa only [Nat.zero_add] using save i hi),fun j hj=>(high j (by omega)).trans (fa j (by omega))⟩

end ExactPatternStream.ImplementationProof
end

/- Stage.TextPhaseHandoff -/
section
namespace ExactPatternStream.ImplementationProof
open DynBrooks MachineProof PackedRAM CounterProof SoundProof SeedRow OnlineReport CompletenessProof

private theorem lemma92TextPhaseHandoff_phaseImage {w base off : ℕ} {a b : Config w} {bits : List Bool} (eqn : ∀ r,base≤ r → b.mem r=a.mem r)
    (h : HeaderImage a base off bits) : HeaderImage b base off bits := by
  intro j hj;unfold readBit;rw [eqn _ (Nat.le_add_right ..)];exact h j hj

set_option maxRecDepth 5000 in
set_option maxHeartbeats 1200000 in
theorem text_phase_handoff (k : ℕ) : ∃ W : ℕ, ∀ cw,W≤ cw → ∃ K : ℕ,
    ∀ {σ p e read : ℕ} [NeZero p] {Q : Program} (P T : List (Fin σ)) (seed : Seeds σ P.length) (a : ZMod p),
    1≤ P.length → P.length≤ T.length → T.length≤2*P.length → 3≤ T.length → σ≤ T.length^k →
    let m:=P.length
    let n:=T.length
    let w:=cw*ell n
    let B:=seededBuild P T seed
    let h:=topIndex B
    let L:=lvl B h
    let terminal:=discoverDigest a (.symbol (patternHead L)) (0,0) (patternTail L)
    let arena:=trainedParentArena w σ m n B h
    0< h → TextPhaseAt Q e read → Q[read]?=some (.read 28) → ∀ (ω : ℕ→BitVec w) (c : Config w)
      (payload : ℕ→List Bool) (initial : ℕ→ℕ),
      c.pc=e → PatternPassStorage P T seed h c payload initial → c.written⊆arena →
      trainingProbeRep (packedLabelWord w σ m h) c terminal.1.1 →
      (c.mem 4).toNat=terminal.1.2.1 → (c.mem 5).toNat=terminal.1.2.2.val →
      (c.mem 16).toNat=a.val → (c.mem 17).toNat=p → c.mem 8=1 → (c.mem 32).toNat=m-1 →
      c.input=[] → c.output=[] → ∃ z,Reach Q ω c z ∧ z.pc=read ∧ IsCompleted Q z ∧ z.input=[] ∧ z.output=[] ∧
      z.coinPos=c.coinPos ∧ TextPhaseReady P T seed a payload z ∧ z.written⊆arena ∧
      ∀ t,(run Q ω c t).written⊆arena ∧ (spaceBits w (run Q ω c t):ℝ)≤ K*Real.logb 2 n*Real.logb 2 (Real.logb 2 n) := by
  obtain ⟨R,runReset⟩:=reset_trained_text_stack k
  refine ⟨max R (2048*(k+1)),?_⟩
  intro cw sufficient
  obtain ⟨K,charge⟩:=trained_parent_space k cw
  obtain ⟨_,reset⟩:=runReset cw ((le_max_left ..).trans sufficient)
  refine ⟨K,?_⟩
  intro σ p e read inst Q P T seed a hm mn twice hn alphabet m n w B h L terminal arena positive site readAt
    ω c payload initial pc data inside probe dl dv aa pp unit deadline empty quiet
  let base:=promotionHeapBase w σ m
  have big : 2048*(k+1)*ell n≤ w:=Nat.mul_le_mul_right _ ((le_max_right ..).trans sufficient)
  have sigmaPos : 1≤ σ:=lt_of_le_of_lt (Nat.zero_le _) (P[0]'hm).isLt
  obtain ⟨labelFit,countFit⟩:=terminal_reporting_width k w P T seed hm mn twice hn alphabet
    ((Nat.mul_le_mul_right _ (by omega : 2*(64*(k+1)+33)+4≤2048*(k+1))).trans big)
  have upper : levelBits σ m 1≤ w:=(seeded_label_word_fits k n m σ 1 mn hn twice sigmaPos alphabet).trans
    ((Nat.mul_le_mul_right _ (by omega : 2*(64*(k+1)+33)≤2048*(k+1))).trans big)
  have positiveL : 0< bigL σ m:=by have q:=Nat.clog_pos (b:=2) (by decide) (by omega : 2≤ m+σ);unfold bigL;omega
  have aaFit:=(parameter_bounds hm mn hn sigmaPos alphabet
    ((Nat.mul_le_mul_right (ell n) (by omega : 8*(64*(k+2)+2)≤2048*(k+1))).trans big)).2.2.2.2.2.1
  obtain ⟨b,cb,pb,regs,ht,width,C,saved,heap⟩:=phase_prepare_reset site ω P T seed payload initial c pc data positive positiveL upper aaFit
  have below : 512≤ base:=(Nat.le_add_right 512 _).trans (Nat.le_succ _)
  have fixed : Finset.range 512⊆arena:=Finset.subset_union_left.trans Finset.subset_union_left
  have heapB : HeaderImage b base 0 (countRecordHeap h (trainedCounts B) payload):=by
    apply lemma92TextPhaseHandoff_phaseImage (fun r hr=> heap r (below.trans hr))
    have t:=data.image;rw [data.base] at t;exact t
  have withinB:=cb.writes.trans (Finset.union_subset inside fixed)
  obtain ⟨t,pr,ri,ro,rc,rows,_,_,_,keep,used⟩:=reset P T seed hm mn hn alphabet h le_rfl site.loop ω payload b pb ht regs width data.lengths heapB withinB
  let d:=run Q ω b t
  have far (r : ℕ) (hr : 57≤ r) (lo : r< base) : d.mem r=b.mem r:=keep r hr lo
  let v:=run Q ω d 33
  obtain ⟨pv,dv',restore,high⟩:=phase_copy_bank ω d (show d.pc=e+288 from pr)
    (Or.inr (by decide)) (by decide) site.restore
  have low (j : ℕ) (hj : j<33) : v.mem j=c.mem j:=by
    simpa only [Nat.zero_add] using (restore j hj).trans ((far (456+j) (by omega) (by omega)).trans (saved j hj))
  have digits (j : ℕ) (hj : j<33):=congrArg BitVec.toNat (low j hj)
  have pcV : v.pc=e+321:=pv
  have term:=trained_terminal_handoff Q ω v P T seed a hm (pcV.symm ▸ site.terminal) (pcV.symm ▸ site.jump) readAt
  have vProbe:=training_probe_frame (packedLabelWord w σ m h) terminal.1.1 (c:=c) (d:=v)
    (fun j hj=> low j (by simp only [Finset.mem_insert,Finset.mem_singleton] at hj;omega)) probe
  obtain ⟨z,vz,stopped,atZ,zi,zo,report,compare,copy,clk,coins,keepZ,useZ⟩:=term vProbe
    ((digits 4 (by decide)).trans dl) ((digits 5 (by decide)).trans dv) ((digits 16 (by decide)).trans aa)
    ((digits 17 (by decide)).trans pp) ((low 8 (by decide)).trans unit) ((digits 14 (by decide)).trans data.level)
    labelFit countFit (dv'.input.trans (ri.trans (cb.input.trans empty))) (dv'.output.trans (ro.trans (cb.output.trans quiet)))
  have last (r : ℕ) (hr : 177≤ r) : z.mem r=d.mem r:=
    (keepZ r (fun hit=> hr.not_gt (Finset.mem_range.mp (trained_terminal_cells hit)))).trans (high r (by omega))
  have CZ : TextScanConstants σ m n base h z.mem:=C.congrMem (fun r hr=> by
    have span : ∀ j∈textConstantRegs,235≤ j ∧ j≤256:=by decide
    obtain ⟨u,l⟩:=span r hr
    exact (last r (by omega)).trans (far r (by omega) (by omega)))
  have rowsZ:=lemma92TextPhaseHandoff_phaseImage (a:=d) (b:=z) (base:=base) (fun r hr=> last r ((by decide : 177≤512).trans (below.trans hr))) rows
  have withinD:=(used t le_rfl).1
  have withinV:=dv'.writes.trans (Finset.union_subset withinD fixed)
  have terminalRegs : regCells terminalProbePrepareOps∪(regCells terminalHandoffOps∪regCells reporterInitOps)⊆Finset.range 512:=by decide
  have withinZ:=useZ.trans (Finset.union_subset withinV (terminalRegs.trans fixed))
  have path := cb.reach.trans ((show Reach Q ω b d from ⟨t,rfl⟩).trans (dv'.reach.trans vz))
  refine ⟨z,path,atZ,stopped,zi,zo,coins.trans (dv'.coins.trans (rc.trans cb.coins)),
    ⟨CZ,rowsZ,data.lengths,report,compare,copy,(congrArg BitVec.toNat clk).trans ((digits 32 (by decide)).trans deadline)⟩,withinZ,?_⟩
  obtain ⟨s,after⟩:=path
  intro v
  have lhs : (run Q ω c v).written⊆arena:=by
    rcases le_total v s with hi|hi
    · exact (run_written_mono Q ω c hi).trans (after.symm ▸ withinZ)
    · obtain ⟨j,rfl⟩:=Nat.exists_eq_add_of_le hi;rw [run_add,after,run_of_completed Q ω stopped];exact withinZ
  exact ⟨lhs,charge P T seed hm mn hn alphabet h le_rfl _ lhs⟩

end ExactPatternStream.ImplementationProof
end

/- Stage.PatternLastDispatch -/
section
namespace ExactPatternStream.ImplementationProof
open DynBrooks MachineProof PackedRAM CounterProof SoundProof SeedRow OnlineReport CompletenessProof
set_option maxRecDepth 6500

theorem pattern_last_dispatch (k : ℕ) : ∃ W : ℕ,∀ cw,W≤ cw → ∃ K : ℕ,
    ∀ {σ p dispatch again phasePC readPC : ℕ} [NeZero p] {Q : Program}
    (P T : List (Fin σ)) (seed : Seeds σ P.length) (a : ZMod p) (hm : 1≤ P.length),
    P.length≤ T.length → T.length≤2*P.length → 3≤ T.length → σ≤ T.length^k →
    let m:=P.length
    let n:=T.length
    let w:=cw*ell n
    let B:=seededBuild P T seed
    let arena:=trainedParentArena w σ m n B (topIndex B)
    (∀ i<4,Q[dispatch+i]?=(patternPhaseCode again phasePC)[i]?) → TextPhaseAt Q phasePC readPC → Q[readPC]?=some (.read 28) →
    ∀ (ω : Tape w) (j : ℕ) (last : j+1=m) (prev c : Config w) (payload : ℕ→List Bool) (initial : ℕ→ℕ),
    streamState Q P T ω j=some prev → Reach Q ω (feed prev [(streamWords P T).getD j 0]) c →
    c.pc=dispatch → c.input=[] → c.output=[] → (c.mem 172).toNat=1 → c.written⊆arena →
    PatternLastData P T seed a c payload initial → ∃ z,streamState Q P T ω m=some z ∧ z.pc=readPC ∧
      z.input=[] ∧ z.output=[] ∧ z.coinPos=c.coinPos ∧ TextPhaseReady P T seed a payload z ∧ z.written⊆arena ∧
      ∀ s,(run Q ω (feed prev [(streamWords P T).getD j 0]) s).written⊆arena ∧
        (spaceBits w (run Q ω (feed prev [(streamWords P T).getD j 0]) s):ℝ)≤ K*Real.logb 2 n*Real.logb 2 (Real.logb 2 n) := by
  obtain ⟨W,close⟩:=text_phase_handoff k
  refine ⟨max W 4,?_⟩
  intro cw enough
  obtain ⟨_,finish⟩:=close cw ((le_max_left ..).trans enough)
  obtain ⟨K,charge⟩:=trained_parent_space k cw
  refine ⟨K,?_⟩
  intro σ p dispatch again phasePC readPC inst Q P T seed a hm mn twice hn alphabet m n w B arena code site read
    ω j last prev c payload initial atPrev input pc empty quiet timer inside data
  have wide : 4*ell n≤ w:=Nat.mul_le_mul_right _ ((le_max_right ..).trans enough)
  have span:=MainProof.ell_pos n
  have size:=Nat.pow_le_pow_right (by decide : 0<2) (show 4≤ w by omega)
  obtain ⟨loc,_,ii,oo,cc,keep,used⟩:=pattern_phase_dispatch code ω c pc (data.unit ▸ BitVec.toNat_one (by omega)) 1 timer (by decide) (by omega)
  let d:=run Q ω c 3
  have frame (r : ℕ) (h1 : r≠172) (h2 : r≠173) : d.mem r=c.mem r:=keep r h1 h2
  have nums (r : ℕ) (h1 h2) := congrArg BitVec.toNat (frame r h1 h2)
  have atD : d.pc=phasePC:=loc
  have cache:=data.storage.frame (c:=d) (fun r hr=> frame r (by omega) (by omega))
  have fixed : Finset.range 512⊆arena:=Finset.subset_union_left.trans Finset.subset_union_left
  have wa : d.written⊆arena:=by
    rw [show d.written=insert 173 (insert 172 c.written) from used]
    exact Finset.insert_subset (fixed (by decide)) (Finset.insert_subset (fixed (by decide)) inside)
  obtain ⟨probe,dl,dv⟩:=data.sink
  have model:=training_probe_frame _ _ (c:=c) (d:=d) (fun r hr=> frame r
    (by simp only [Finset.mem_insert,Finset.mem_singleton] at hr;omega) (by simp only [Finset.mem_insert,Finset.mem_singleton] at hr;omega)) probe
  obtain ⟨z,dz,atZ,stopped,zi,zo,cz,ready,waZ,_⟩:=finish P T seed a hm mn twice hn alphabet data.positive site read ω d payload initial
    atD cache wa model ((nums 4 (by decide) (by decide)).trans dl) ((nums 5 (by decide) (by decide)).trans dv)
    ((nums 16 (by decide) (by decide)).trans data.residual) ((nums 17 (by decide) (by decide)).trans data.modulus)
    ((frame 8 (by decide) (by decide)).trans data.unit) ((nums 32 (by decide) (by decide)).trans data.deadline)
    (ii.trans empty) (oo.trans quiet)
  have reached:=input.trans ((show Reach Q ω c d from ⟨3,rfl⟩).trans dz)
  have boundary : streamState Q P T ω (j+1)=some z:=by
    rw [streamState,atPrev,Option.bind_some];exact (complete_iff Q ω _ z).mpr ⟨stopped,reached⟩
  refine ⟨z,last ▸ boundary,atZ,zi,zo,cz.trans cc,ready,waZ,?_⟩
  obtain ⟨t,atTime⟩:=reached
  intro s
  have bound : (run Q ω (feed prev [(streamWords P T).getD j 0]) s).written⊆arena:=by
    rcases le_total s t with h|h
    · exact (run_written_mono Q ω _ h).trans (atTime.symm ▸ waZ)
    · obtain ⟨v,rfl⟩:=Nat.exists_eq_add_of_le h;rw [run_add,atTime,run_of_completed Q ω stopped];exact waZ
  exact ⟨bound,charge P T seed hm mn hn alphabet _ le_rfl _ bound⟩

end ExactPatternStream.ImplementationProof
end

open ExactPatternStream
open ExactPatternStream.ImplementationProof
open DynBrooks MachineProof PackedRAM CounterProof SoundProof SeedRow OnlineReport CompletenessProof

theorem solution (k : ℕ) : ∃ W : ℕ,∀ cw,W≤ cw → ∃ K : ℕ,
    ∀ {σ p dispatch again phasePC readPC : ℕ} [NeZero p] {Q : Program}
    (P T : List (Fin σ)) (seed : Seeds σ P.length) (a : ZMod p) (hm : 1≤ P.length),
    P.length≤ T.length → T.length≤2*P.length → 3≤ T.length → σ≤ T.length^k →
    let m:=P.length
    let n:=T.length
    let w:=cw*ell n
    let B:=seededBuild P T seed
    let arena:=trainedParentArena w σ m n B (topIndex B)
    (∀ i<4,Q[dispatch+i]?=(patternPhaseCode again phasePC)[i]?) → TextPhaseAt Q phasePC readPC → Q[readPC]?=some (.read 28) →
    ∀ (ω : Tape w) (j : ℕ) (last : j+1=m) (prev c : Config w) (payload : ℕ→List Bool) (initial : ℕ→ℕ),
    streamState Q P T ω j=some prev → Reach Q ω (feed prev [(streamWords P T).getD j 0]) c →
    c.pc=dispatch → c.input=[] → c.output=[] → (c.mem 172).toNat=1 → c.written⊆arena →
    PatternLastData P T seed a c payload initial → ∃ z,streamState Q P T ω m=some z ∧ z.pc=readPC ∧
      z.input=[] ∧ z.output=[] ∧ z.coinPos=c.coinPos ∧ TextPhaseReady P T seed a payload z ∧ z.written⊆arena ∧
      ∀ s,(run Q ω (feed prev [(streamWords P T).getD j 0]) s).written⊆arena ∧
        (spaceBits w (run Q ω (feed prev [(streamWords P T).getD j 0]) s):ℝ)≤ K*Real.logb 2 n*Real.logb 2 (Real.logb 2 n) :=
  @ExactPatternStream.ImplementationProof.pattern_last_dispatch k
