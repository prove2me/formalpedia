-- Prove2me | solution 1 for ExactPatternStream.ImplementationProof.public_trained_first_read
-- status  : ACCEPTED   (prove)
-- author  : @cecece
-- created : 2026-12-02T22:01:08.985595+00:00
-- url     : https://prove2.me/submissions/264d6bff-6732-43a3-80c6-dd052ba7c891

import Definitions.hex_d5.hex_64.Def_ExactPatternStream_StreamingImplementation
import Theorems.hex_2c.hex_43.Thm_ExactPatternStream_ImplementationProof_pattern_first_store
import Theorems.hex_66.hex_88.Thm_ExactPatternStream_ImplementationProof_public_pattern_loop_joint
import Theorems.hex_07.hex_4d.Thm_ExactPatternStream_ImplementationProof_public_prefix_lock_handoff
import Theorems.hex_1d.hex_61.Thm_ExactPatternStream_ImplementationProof_public_trained_bootstrap_sites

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

theorem Reach.one {w : ℕ} {Q : Program} {ω : ℕ → BitVec w} {a b : Config w}
    (h : step Q ω a = b) : Reach Q ω a b := ⟨1,h⟩

theorem Reach.complete {w : ℕ} {Q : Program} {ω : ℕ → BitVec w} {a b : Config w}
    (h : Reach Q ω a b) (hb : IsCompleted Q b) : DynBrooks.complete Q ω a = some b :=
  (complete_iff Q ω a b).2 ⟨hb,h⟩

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

/- Stage.CanonicalFirstTrigger -/
section
namespace ExactPatternStream.ImplementationProof

private theorem lemma92CanonicalFirstTrigger_root_of_run (F : GroupHash) (fuel : ℕ) (P T : List ParseTree) (AP AT : List Bool)
    (u v : Label) (j : ℕ) (nontrivial : (labels P).length ≠ 1) (hd : (labels P).getD 1 default=u)
    (run : runLength (labels P) u=j) (short : j ≠ (labels P).length-1)
    (atStop : (labels P).getD (j+1) default=v) :
    let B := buildFrom F (fuel+1) 0 1 P AP T AT [] [] [] []
    let L := lvl B 0
    0 < topIndex B ∧ L.u=u ∧ L.c=j ∧ L.v=v ∧ L.g=j+2 := by
  dsimp only
  rw [buildFrom]
  dsimp only
  rw [if_neg nontrivial,hd,run,if_neg short,atStop]
  refine ⟨?_,rfl,rfl,rfl,rfl⟩
  simp only [topIndex,List.length_cons,Nat.add_sub_cancel]
  apply List.length_pos_iff.mpr
  apply ResidualProof.buildFrom_ne_nil

theorem canonical_first_trigger {σ : ℕ} (P T : List (Fin σ)) (seed : Seeds σ P.length)
    (j : ℕ) (positive : 0 < j) (live : j < P.length)
    (head : Fin σ) (same : ∀ i (h : i < j), P[i]'(h.trans live)=head) (different : P[j]≠head) :
    let B := seededBuild P T seed
    let L := lvl B 0
    0 < topIndex B ∧ L.u=.raw head.val ∧ L.c=j ∧ L.v=.raw P[j].val ∧ L.g=j+2 := by
  let f := fun x : Fin σ => Label.raw x.val
  let S := ParseTree.base .guard false :: (rawStr P).map (fun a => ParseTree.base (.sym a) true)
  have ls : labels S = .guard :: P.map f := by
    simp [S,labels,ParseTree.label,rawStr,List.map_map,Function.comp_def,f]
  have len : (labels S).length=P.length+1 := by simp [ls]
  have rawAt (i : ℕ) (hi : i < P.length) : (labels S).getD (i+1) default=f P[i] := by
    simp [ls,List.getD_eq_getElem?_getD,List.getElem?_eq_getElem hi]
  have leading : P.take j=List.replicate j head := by
    apply List.ext_getElem
    · simp [Nat.min_eq_left live.le]
    · intro i hi hi'
      rw [List.getElem_take,List.getElem_replicate]
      exact same i (by simpa [Nat.min_eq_left live.le] using hi)
  have splitAt : P = List.replicate j head ++ P[j] :: P.drop (j+1) := by
    conv_lhs => rw [←List.take_append_drop j P]
    rw [leading,List.drop_eq_getElem_cons live]
  have diff : f P[j] ≠ f head := fun eq => different (Fin.ext (Label.raw.inj eq))
  have run : runLength (labels S) (f head)=j := by
    simp only [runLength,ls,List.drop_succ_cons,List.drop_zero]
    conv_lhs => arg 1; arg 2; rw [splitAt]
    rw [List.map_append,List.map_replicate,List.map_cons,List.takeWhile_append_of_pos]
    · simp [diff]
    · intro a ha; obtain rfl := List.eq_of_mem_replicate ha; simp
  apply lemma92CanonicalFirstTrigger_root_of_run (seededF seed) ((rawStr P).length+1) S _ _ _ (f head) (f P[j]) j
  · omega
  · simpa only [same 0 positive] using rawAt 0 (positive.trans live)
  · exact run
  · omega
  · exact rawAt j live

end ExactPatternStream.ImplementationProof
end

/- Stage.FirstPublicRecordBounds -/
section
namespace ExactPatternStream.ImplementationProof.SeedRow
open DynBrooks MachineProof PackedRAM CounterProof HashProof

theorem first_record_charge (k cw : ℕ) : ∃ K : ℕ, ∀ {σ : ℕ} (P T : List (Fin σ))
    (s : Seeds σ P.length), 1≤ P.length → P.length≤ T.length → 3≤ T.length → σ≤ T.length^k →
    let m := P.length
    let n := T.length
    let w := cw*ell n
    let B := seededBuild P T s
    let g := w/(2*hashQ (hashB σ m))
    let pairs := 68*bigL σ m
    let base := recordsBaseAfterSeeds 512 pairs g
    let bits := (countHeader (lvl B 0).c).length+countPayloadBits σ m n 0 (lvl B 0).c
    0< topIndex B → ∀ c : Config w,
      c.written ⊆ (Finset.range 512 ∪ packedArea 512 ((pairs/g+1)*w) w) ∪ guardedRecordArea base bits w →
      (spaceBits w c:ℝ) ≤ K*Real.logb 2 n*Real.logb 2 (Real.logb 2 n) := by
  obtain ⟨S, reserve⟩ := seed_reservation_rate k cw
  obtain ⟨E, records⟩ := count_records_rate k
  obtain ⟨H, word⟩ := MainProof.one_word_cost
  refine ⟨S+E+516*cw*H,?_⟩
  intro σ P T s hm mn hn alphabet m n w B g pairs base bits live c inside
  have hσ : 1≤ σ := (Nat.zero_le _).trans_lt (P[0]'hm).isLt
  have hs := reserve n m σ hn hm mn hσ alphabet
  have hr := records P T s hn hm mn alphabet 1 live
  simp only [Finset.sum_range_one] at hr
  change (bits:ℝ) ≤ _ at hr
  have hw := mul_le_mul_of_nonneg_left (word n hn) (Nat.cast_nonneg (516*cw))
  have hc := guarded_arena_charge (c:=c) inside
  change spaceBits w c ≤ (pairs/g+1)*w+bits+516*w at hc
  calc
    _ ≤ (((pairs/g+1)*w+bits+516*w : ℕ):ℝ) := by exact_mod_cast hc
    _ ≤ _ := by
      change (((pairs/g+1)*w:ℕ):ℝ) ≤ _ at hs
      dsimp only [w,n] at hs hr hw ⊢
      push_cast at hs hr hw ⊢
      linarith only [hs,hr,hw]

end ExactPatternStream.ImplementationProof.SeedRow
end

/- Stage.FirstPatternChange -/
section
universe u

namespace ExactPatternStream.ImplementationProof

theorem canonical_first_change {α : Type u} [DecidableEq α]
    (P : List α) (hm : 1 ≤ P.length)
    (nonconstant : P ≠ List.replicate P.length (P[0]'hm)) :
    let head := P[0]'hm
    let j := P.findIdx (fun a => decide (a ≠ head))
    ∃ (live : j < P.length), 0 < j ∧ P[j] ≠ head ∧
      (∀ i, (hi : i < j) → P[i]'(Nat.lt_trans hi live) = head) ∧
      ∀ r, (hr : r < P.length) → P[r] ≠ head →
        (∀ i, (hi : i < r) → P[i]'(Nat.lt_trans hi hr) = head) → r = j := by
  intro head j
  let pred := fun a => decide (a ≠ head)
  have live : j < P.length := by
    apply Classical.byContradiction
    intro h
    have cap : j ≤ P.length := List.findIdx_le_length
    have eq : P.findIdx pred = P.length := by change j = _; omega
    apply nonconstant
    apply List.eq_replicate_of_mem
    intro x hx
    have hx' := List.findIdx_eq_length.mp eq x hx
    simpa [pred, head] using hx'
  have spec := (List.findIdx_eq (p := pred) (xs := P) live).mp (show P.findIdx pred = j from rfl)
  have different : P[j] ≠ head := by simpa [pred] using spec.1
  have same (i : Nat) (hi : i < j) : P[i]'(Nat.lt_trans hi live) = head := by
    simpa [pred] using spec.2 i hi
  have positive : 0 < j := by
    apply Classical.byContradiction
    intro h
    have zero : j=0 := by omega
    exact different (by simp [zero,head])
  refine ⟨live,positive,different,same,?_⟩
  intro r hr diff earlier
  exact ((List.findIdx_eq (p := pred) (xs := P) hr).mpr
    ⟨by simpa [pred] using diff,fun i hi => by simpa [pred] using earlier i hi⟩).symm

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

/- Stage.PatternPassBootstrap -/
section
namespace ExactPatternStream.ImplementationProof
open DynBrooks MachineProof PackedRAM CounterProof SeedRow

set_option maxRecDepth 5000
set_option maxHeartbeats 1400000

theorem pattern_bootstrap_length (e : ℕ) : (patternBootstrapCode e).length=199 := by
  simp only [patternBootstrapCode,List.length_append,List.length_map,copyBank_length,parameterLogCode,parameterLogsCode,List.length_take]
  rfl

end ExactPatternStream.ImplementationProof
end

/- Stage.PublicPatternLoopLayout -/
section
namespace ExactPatternStream.ImplementationProof
open DynBrooks MachineProof PackedRAM CounterProof HashProof SoundProof OnlineReport SeedRow MeasureTheory
attribute [local irreducible] publicPatternLoop DynBrooks.run
set_option maxRecDepth 5000
set_option maxHeartbeats 700000

theorem public_trained_loop_return {w σ j : ℕ} (P T : List (Fin σ)) (ω : Tape w)
    (noChange : ℕ) (sweep text : Program) (c b : Config w) (rawExit : Option ℕ := none) :
    let Q:=publicTrainedLoop noChange sweep text rawExit
    let setup:=(3312+sweep.length)+2858+4
    streamState Q P T ω j=some c → Reach Q ω (feed c [(streamWords P T).getD j 0]) b →
    b.pc=setup+199 → b.input=[] →
      streamState Q P T ω (j+1)=some {b with pc:=3310} := by
  intro Q setup prior reaches loc empty
  obtain ⟨_,jump,read,_⟩:=public_trained_bootstrap_sites noChange sweep text rawExit
  change Q[setup+199]?=some (.jmp 3310) at jump
  have next : step Q ω b={b with pc:=3310}:=by simp only [step,loc,jump]
  have halt : IsCompleted Q {b with pc:=3310}:=⟨⟨18,read⟩,empty⟩
  rw [streamState,prior,Option.bind_some,(reaches.trans (Reach.one next)).complete halt]

end ExactPatternStream.ImplementationProof
end

/- Stage.PatternPassBootstrapSites -/
section
namespace ExactPatternStream.ImplementationProof
open DynBrooks MachineProof PackedRAM CounterProof SeedRow
set_option maxRecDepth 5000
set_option maxHeartbeats 1400000

private theorem lemma92PatternPassBootstrapSites_CodeAt.parts {Q xs ys : Program} {e : ℕ} (hit : lemma92PatternPassBootstrapSites_CodeAt Q e (xs++ys)) :
    lemma92PatternPassBootstrapSites_CodeAt Q e xs ∧ lemma92PatternPassBootstrapSites_CodeAt Q (e+xs.length) ys := by
  constructor
  · intro i hi
    rw [hit i (by simp;omega),List.getElem?_append_left hi]
  · intro i hi
    rw [Nat.add_assoc,hit _ (by simp;omega),List.getElem?_append_right (by omega),Nat.add_sub_cancel_left]

private theorem lemma92PatternPassBootstrapSites_at_ops {Q : Program} {e : ℕ} {xs : List Assignment}
    (h : lemma92PatternPassBootstrapSites_CodeAt Q e (xs.map Assignment.instr)) :
    ∀ i< xs.length,Q[e+i]?=xs[i]?.map Assignment.instr := by
  intro i hi
  rw [h i (by simpa using hi),List.getElem?_map]

private theorem lemma92PatternPassBootstrapSites_at_branch {Q code : Program} {e len : ℕ}
    (h : lemma92PatternPassBootstrapSites_CodeAt Q e ((code.take len).map (offsetInstr e))) (fit : len≤ code.length) :
    AtBoundary Q code e len := by
  intro i hi
  rw [h i (by simp [Nat.min_eq_left fit,hi]),List.getElem?_map,List.getElem?_take_of_lt hi]

private theorem lemma92PatternPassBootstrapSites_at_boot_log {Q : Program} {e : ℕ} {ops : List Assignment} {dst : ℕ}
    (h : lemma92PatternPassBootstrapSites_CodeAt Q e (parameterLogCode e ops dst)) : ParameterLogAt Q e ops dst := by
  unfold parameterLogCode at h
  rw [List.append_assoc] at h
  obtain ⟨prep,tail⟩:=h.parts
  simp only [List.length_map] at tail
  obtain ⟨log,store⟩:=tail.parts
  refine ⟨lemma92PatternPassBootstrapSites_at_ops prep,lemma92PatternPassBootstrapSites_at_branch log (by decide),?_⟩
  exact store 0 (by simp)

private theorem lemma92PatternPassBootstrapSites_at_boot_params {Q : Program} {e : ℕ}
    (h : lemma92PatternPassBootstrapSites_CodeAt Q e (parameterLogsCode e)) : ParameterLogsAt Q e := by
  unfold parameterLogsCode at h
  simp only [List.append_assoc] at h
  obtain ⟨one,tail₁⟩:=h.parts
  change lemma92PatternPassBootstrapSites_CodeAt Q (e+11) _ at tail₁
  obtain ⟨two,tail₂⟩:=tail₁.parts
  change lemma92PatternPassBootstrapSites_CodeAt Q (e+25) _ at tail₂
  obtain ⟨three,tail₃⟩:=tail₂.parts
  change lemma92PatternPassBootstrapSites_CodeAt Q (e+37) _ at tail₃
  obtain ⟨four,width⟩:=tail₃.parts
  change lemma92PatternPassBootstrapSites_CodeAt Q (e+50) _ at width
  exact ⟨lemma92PatternPassBootstrapSites_at_boot_log one,lemma92PatternPassBootstrapSites_at_boot_log two,lemma92PatternPassBootstrapSites_at_boot_log three,lemma92PatternPassBootstrapSites_at_boot_log four,lemma92PatternPassBootstrapSites_at_branch width (by decide)⟩

theorem pattern_bootstrap_at_of_inline {Q : Program} {e : ℕ}
    (get : ∀ i<199,Q[e+i]?=(patternBootstrapCode e)[i]?) : PatternBootstrapAt Q e := by
  have full : lemma92PatternPassBootstrapSites_CodeAt Q e (patternBootstrapCode e):=fun i hi=> get i ((pattern_bootstrap_length e) ▸ hi)
  unfold patternBootstrapCode at full
  simp only [List.append_assoc] at full
  obtain ⟨s,t1⟩:=full.parts
  have step0 : (copyBank 0 350 18).length=18 := by simp
  simp only [List.length_map,step0,Nat.add_assoc] at t1
  obtain ⟨st,t2⟩:=t1.parts
  have step1 : bootstrapStartOps.length=3 := by rfl
  simp only [List.length_map,step1,Nat.add_assoc] at t2
  obtain ⟨params,t3⟩:=t2.parts
  have step2 : (parameterLogsCode (e+21)).length=57 := by simp only [parameterLogsCode,parameterLogCode,List.length_append,List.length_map,List.length_take];rfl
  simp only [List.length_map,step2,Nat.add_assoc] at t3
  obtain ⟨arg,t4⟩:=t3.parts
  have step3 : bootstrapParamOps.length=14 := by rfl
  simp only [List.length_map,step3,Nat.add_assoc] at t4
  obtain ⟨sum,t5⟩:=t4.parts
  have step4 : (parameterLogCode (e+92) parameterSumOps 12).length=11 := by rfl
  simp only [List.length_map,step4,Nat.add_assoc] at t5
  obtain ⟨area,t6⟩:=t5.parts
  have step5 : bootstrapBaseOps.length=16 := by rfl
  simp only [List.length_map,step5,Nat.add_assoc] at t6
  obtain ⟨len,t7⟩:=t6.parts
  have step6 : (parameterLogCode (e+119) bootstrapTextLength 12).length=11 := by rfl
  simp only [List.length_map,step6,Nat.add_assoc] at t7
  obtain ⟨exp,t8⟩:=t7.parts
  have step7 : (parameterLogCode (e+130) bootstrapExponent 12).length=11 := by rfl
  simp only [List.length_map,step7,Nat.add_assoc] at t8
  obtain ⟨slot,t9⟩:=t8.parts
  have step8 : bootstrapSlotOps.length=3 := by rfl
  simp only [List.length_map,step8,Nat.add_assoc] at t9
  obtain ⟨count,t10⟩:=t9.parts
  have step9 : (parameterLogCode (e+144) bootstrapCount 12).length=12 := by rfl
  simp only [List.length_map,step9,Nat.add_assoc] at t10
  obtain ⟨root,t11⟩:=t10.parts
  have step10 : bootstrapRootOps.length=25 := by rfl
  simp only [List.length_map,step10,Nat.add_assoc] at t11
  exact ⟨lemma92PatternPassBootstrapSites_at_ops s,lemma92PatternPassBootstrapSites_at_ops st,lemma92PatternPassBootstrapSites_at_boot_params params,lemma92PatternPassBootstrapSites_at_ops arg,lemma92PatternPassBootstrapSites_at_boot_log sum,lemma92PatternPassBootstrapSites_at_ops area,
    lemma92PatternPassBootstrapSites_at_boot_log len,lemma92PatternPassBootstrapSites_at_boot_log exp,lemma92PatternPassBootstrapSites_at_ops slot,lemma92PatternPassBootstrapSites_at_boot_log count,lemma92PatternPassBootstrapSites_at_ops root,lemma92PatternPassBootstrapSites_at_ops t11⟩

end ExactPatternStream.ImplementationProof
end

/- Stage.AlternatePublicBoot -/
section
namespace ExactPatternStream.ImplementationProof
open DynBrooks MachineProof PackedRAM CounterProof HashProof SoundProof OnlineReport SeedRow MeasureTheory

set_option maxRecDepth 6500
set_option maxHeartbeats 4000000
attribute [local irreducible] publicPatternLoop DynBrooks.run

private theorem lemma92AlternatePublicBoot_top_low_frame {σ w m d x p : ℕ} {c z : Config w} {head : Label}
    (top : FirstTrainingTop c σ m d x p head) (f : ∀ r, r≤32 → z.mem r=c.mem r) :
    FirstTrainingTop z σ m d x p head := by
  obtain ⟨⟨hd,mode⟩,width,idx,fuel,count,len,value,lock,unit,base,modulus,deadline⟩:=top
  constructor <;> simp only [trainingProbeRep,f 6 (by decide),f 3 (by decide),f 13 (by decide),
    f 14 (by decide),f 15 (by decide),f 2 (by decide),f 4 (by decide),f 5 (by decide),f 10 (by decide),
    f 8 (by decide),f 16 (by decide),f 17 (by decide),f 32 (by decide)] <;> first | exact ⟨hd,mode⟩ | assumption

theorem public_trained_first_read (k : ℕ) (minimum : ℕ := 0) : ∃ cw K₀ K₁ K₂ : ℕ, max minimum (2048*(k+1))≤ cw ∧ ∀ {σ : ℕ}
    (P T : List (Fin σ)) (hm : 1≤ P.length), P.length≤ T.length → T.length≤2*P.length →
    3≤ T.length → σ≤ T.length^k → ∀ (noChange : ℕ) (sweep text : Program) (rawExit : Option ℕ),
    let m:=P.length
    let n:=T.length
    let w:=cw*ell n
    let pr : ℕ:=residualPrime n m σ
    letI : NeZero pr:=⟨(residualPrime n m σ).property.ne_zero⟩
    let callback:=3312+sweep.length
    let dispatch:=callback+2858
    let setup:=dispatch+4
    let Q:=publicTrainedLoop noChange sweep text rawExit
    ∃ (hf : hashPrime (hashB σ m)≤2^w) (rf : pr≤2^w),
      let Φ:=fun ω=>((filledSeedDraw σ m pr w hf rf).run ω).1
      (∀ E : Set (Seeds σ m×ZMod pr),MeasurableSet (Φ ⁻¹' E) ∧
        coinMeasure w (Φ ⁻¹' E)=ENNReal.ofReal (unifProb (fun z=> z∈E))) ∧
      ∀ᵐ ω ∂coinMeasure w,PublicBootHandoff P T hm Q setup (rawExit.getD (setup+200)) K₀ ω (Φ ω) ∧
        PublicFirstPatternRead P T hm Q K₂ ω (Φ ω) ∧ PublicPrefixLockHandoff P T Q callback dispatch K₁ ω (Φ ω) := by
  obtain ⟨C,store⟩:=pattern_first_store k
  obtain ⟨cw,K₀,K₁,both,joint⟩:=public_pattern_loop_joint k (max C (max minimum (2048*(k+1))))
  have wide : C≤ cw:=(le_max_left ..).trans both
  obtain ⟨K₂,charge⟩:=first_record_charge k cw
  refine ⟨cw,K₀,K₁,K₂,(le_max_right ..).trans both,?_⟩
  intro σ P T hm mn twice hn alpha noChange sweep text rawExit m n w pr callback dispatch setup Q
  letI : NeZero pr:=⟨(residualPrime n m σ).property.ne_zero⟩
  obtain ⟨hf,rf,law,good⟩:=joint P T hm mn twice hn alpha noChange sweep (patternBootstrapCode setup) text rawExit
  let Φ:=fun ω=>((filledSeedDraw σ m pr w hf rf).run ω).1
  refine ⟨hf,rf,law,?_⟩
  filter_upwards [good] with ω ev
  obtain ⟨start,locks⟩:=ev
  have boot : PublicBootHandoff P T hm Q setup (rawExit.getD (setup+200)) K₀ ω (Φ ω):=by
    have eqn : setup+(patternBootstrapCode setup).length+1=setup+200:=by rw [pattern_bootstrap_length]
    change PublicBootHandoff P T hm Q setup (rawExit.getD (setup+(patternBootstrapCode setup).length+1)) K₀ ω (Φ ω) at start
    rw [eqn] at start
    exact start
  refine ⟨boot,?_,public_prefix_lock_handoff hm mn twice locks⟩
  let head:=P[0]'hm
  let j:=P.findIdx (fun x=> decide (x≠head))
  let B:=seededBuild P T (Φ ω).1
  let L:=lvl B 1
  intro differs more
  obtain ⟨lt,pos,changeAt,same,_⟩:=canonical_first_change P hm differs
  obtain ⟨live,_,count,_,_⟩:=canonical_first_trigger P T (Φ ω).1 j pos lt head same changeAt
  obtain ⟨c,t,prior,pca,empty,silent,top,headWord,firstCount,_,_,cursor,fields,heap,inside,_,_⟩:=boot differs
  let f:=feed c [(streamWords P T).getD j 0]
  let a:=run Q ω f t
  change a.pc=(if j+1=m then rawExit.getD (setup+200) else setup) at pca
  have posA : a.pc=setup:=by rw [pca,if_neg (by change j+1< m at more;omega)]
  have textN : (a.mem 170).toNat=n:=by obtain ⟨_,_,_,retained⟩:=heap;exact retained
  obtain ⟨fetch,jump,_,_⟩:=public_trained_bootstrap_sites noChange sweep text rawExit
  obtain ⟨b,row,initial,exec,endPC,storage,frame,immutable⟩:=store P T (Φ ω).1 hm mn twice hn alpha (Nat.mul_le_mul_right _ wide)
    j lt live count ω a (pattern_bootstrap_at_of_inline fetch) posA textN fields.alphabet top.deadline firstCount fields.group
    top.index fields.prime fields.rowLength heap
  let z:={b with pc:=3310}
  have reach : Reach Q ω f b:=(show Reach Q ω f a from ⟨t,rfl⟩).trans exec.reach
  change Q[setup+199]?=some (.jmp 3310) at jump
  change b.pc=setup+199 at endPC
  have next : step Q ω b=z:=by simp only [step,endPC,jump,z]
  obtain ⟨clock,elapsed⟩:=reach.trans (Reach.one next)
  have done:=public_trained_loop_return P T ω noChange sweep text c b rawExit prior reach endPC (exec.input.trans empty)
  have kept (r : ℕ) (h : r≤32) : z.mem r=a.mem r:=frame r (by omega)
  have tip : FirstTrainingTop z σ m L.w (Φ ω).2.val pr (patternHead L):=lemma92AlternatePublicBoot_top_low_frame top kept
  have cursorZ : PromotionRowCursor σ m pr ω (Φ ω).2 1 z.coinPos:=exec.coins.symm ▸ cursor
  have ar := (show z.written⊆a.written∪Finset.range 368 from exec.writes).trans
    (Finset.union_subset inside ((Finset.range_mono (by decide : 368≤512)).trans
      (Finset.subset_union_left.trans Finset.subset_union_left)))
  change (lvl B 0).c=j at count
  have hg : trainedHeapBits σ m n B 1=(countHeader j).length+countPayloadBits σ m n 0 j := by
    simp only [trainedHeapBits,startBit,Finset.sum_range_one,countRecordBits,trainedCounts,count]
  have co : firstRecordArena σ m n j w (w/(2*hashQ (hashB σ m)))=trainedParentArena w σ m n B 1:=by
    simp only [firstRecordArena,trainedParentArena,hg]
  refine ⟨c,z,clock,row,initial,prior,elapsed,done,rfl,exec.input.trans empty,exec.output.trans silent,tip,
    (frame 37 (by decide)).trans headWord,(congrArg BitVec.toNat (frame 170 (by decide))).trans textN,
    (congrArg BitVec.toNat (frame 172 (by decide))).trans fields.remaining,storage.frame (c:=z) (fun _ _=> rfl),cursorZ,immutable,?_⟩
  intro u hu
  have subset : (run Q ω f u).written⊆z.written:=elapsed ▸ run_written_mono Q ω f hu
  have arena:=subset.trans ar
  refine ⟨?_,?_⟩
  · rw [←co]
    exact arena
  · apply charge P T (Φ ω).1 hm mn hn alpha live
    change (run Q ω f u).written⊆firstRecordArena σ m n (lvl B 0).c w (w/(2*hashQ (hashB σ m)))
    rw [count]
    exact arena

end ExactPatternStream.ImplementationProof
end

open ExactPatternStream
open ExactPatternStream.ImplementationProof
open DynBrooks MachineProof PackedRAM CounterProof HashProof SoundProof OnlineReport SeedRow MeasureTheory

theorem solution (k : ℕ) (minimum : ℕ := 0) : ∃ cw K₀ K₁ K₂ : ℕ, max minimum (2048*(k+1))≤ cw ∧ ∀ {σ : ℕ}
    (P T : List (Fin σ)) (hm : 1≤ P.length), P.length≤ T.length → T.length≤2*P.length →
    3≤ T.length → σ≤ T.length^k → ∀ (noChange : ℕ) (sweep text : Program) (rawExit : Option ℕ),
    let m:=P.length
    let n:=T.length
    let w:=cw*ell n
    let pr : ℕ:=residualPrime n m σ
    letI : NeZero pr:=⟨(residualPrime n m σ).property.ne_zero⟩
    let callback:=3312+sweep.length
    let dispatch:=callback+2858
    let setup:=dispatch+4
    let Q:=publicTrainedLoop noChange sweep text rawExit
    ∃ (hf : hashPrime (hashB σ m)≤2^w) (rf : pr≤2^w),
      let Φ:=fun ω=>((filledSeedDraw σ m pr w hf rf).run ω).1
      (∀ E : Set (Seeds σ m×ZMod pr),MeasurableSet (Φ ⁻¹' E) ∧
        coinMeasure w (Φ ⁻¹' E)=ENNReal.ofReal (unifProb (fun z=> z∈E))) ∧
      ∀ᵐ ω ∂coinMeasure w,PublicBootHandoff P T hm Q setup (rawExit.getD (setup+200)) K₀ ω (Φ ω) ∧
        PublicFirstPatternRead P T hm Q K₂ ω (Φ ω) ∧ PublicPrefixLockHandoff P T Q callback dispatch K₁ ω (Φ ω) :=
  @ExactPatternStream.ImplementationProof.public_trained_first_read k minimum
