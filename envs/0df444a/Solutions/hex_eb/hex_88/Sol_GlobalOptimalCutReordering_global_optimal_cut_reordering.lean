-- Prove2me | solution 1 for GlobalOptimalCutReordering.global_optimal_cut_reordering
-- status  : ACCEPTED   (prove)
-- author  : @hao jia
-- created : 2026-12-01T11:43:33.342808+00:00
-- url     : https://prove2.me/submissions/8019ace0-1fc2-41eb-b623-72e28fa96bbe

import Definitions.hex_82.hex_27.Def_Def_GlobalOptimalCutReordering
import Mathlib.Tactic.Linarith

-- Source module: CutEditBudget
namespace GlobalOptimalCutReordering
namespace CutEdit

/-- One bit per layer in the original order: true iff that variable lies on
    the prefix side of the target cut. -/
def ones : List Bool → ℕ | [] => 0 | b::s => (if b then 1 else 0)+ones s
def inversions : List Bool → ℕ | [] => 0 | b::s => inversions s + if b then 0 else ones s
/-- Move the cut to position j in the original order; count individual variables
    that must still switch sides to obtain the target cut. -/
def mismatch : List Bool → ℕ → ℕ
  | l,0 => ones l
  | [],_+1 => 0
  | b::s,j+1 => (if b then 0 else 1) + mismatch s j

def optimum : List Bool → ℕ
  | [] => 0
  | true :: s => optimum s
  | false :: s => min (ones s) (optimum s + 1)

theorem optimum_attained (s : List Bool) : ∃j≤s.length,mismatch s j=optimum s := by
  induction s with
  | nil => exact ⟨0,by decide,rfl⟩
  | cons b s ih =>
    obtain ⟨j,hj,he⟩ := ih; cases b with
    | true => exact ⟨j+1,Nat.succ_le_succ hj,by simp [mismatch,optimum,he]⟩
    | false =>
      by_cases h : ones s ≤ optimum s+1
      · exact ⟨0,Nat.zero_le _,by simp [mismatch,ones,optimum,min_eq_left h]⟩
      · exact ⟨j+1,Nat.succ_le_succ hj,by simp [mismatch,optimum,he,Nat.add_comm]; omega⟩

theorem triangular (s : List Bool) : optimum s * (optimum s + 1) ≤ 2 * inversions s := by
  induction s with
  | nil => simp [optimum,inversions]
  | cons b s ih =>
    cases b with
    | true => simpa [optimum,inversions] using ih
    | false =>
      simp only [optimum,inversions,Bool.false_eq_true,if_false]
      let q := min (ones s) (optimum s+1)
      have h1 : q ≤ ones s := Nat.min_le_left ..
      have h2 : q ≤ optimum s+1 := Nat.min_le_right ..
      by_cases h : q ≤ optimum s
      · exact (Nat.mul_le_mul h (Nat.succ_le_succ h)).trans (ih.trans (by omega))
      · have eq : q=optimum s+1 := by omega
        change q*(q+1) ≤ _; rw [eq]; nlinarith

theorem inversion_allowance {s : List Bool} {K : ℕ} (h : inversions s ≤ K) :
    ∃ j ≤ s.length, mismatch s j ≤ (Nat.sqrt (8*K+1)-1)/2 := by
  obtain ⟨j,hj,he⟩ := optimum_attained s
  have ht := triangular s
  have hs : (2*optimum s+1)^2 ≤ 8*K+1 := by nlinarith
  have ht' : 2*optimum s+1 ≤ Nat.sqrt (8*K+1) := Nat.le_sqrt.mpr (by simpa [pow_two] using hs)
  exact ⟨j,hj,by omega⟩

end CutEdit
end GlobalOptimalCutReordering

-- Source module: CutInversionPairs
open scoped BigOperators
namespace GlobalOptimalCutReordering
namespace CutEdit
variable {n : ℕ}

theorem ones_ofFn (b : Fin n → Bool) : ones (List.ofFn b) = ∑ i, if b i then 1 else 0 := by
  induction n with
  | zero => simp [ones]
  | succ n ih => rw [List.ofFn_succ,ones,ih,Fin.sum_univ_succ]

def binaryPairs (b : Fin n → Bool) : Finset (Fin n × Fin n) :=
  Finset.univ.filter fun ij => ij.1 < ij.2 ∧ b ij.1 = false ∧ b ij.2 = true

theorem pairs_ofFn (b : Fin n → Bool) : inversions (List.ofFn b) = (binaryPairs b).card := by
  have inner {k : ℕ} (a : Fin k → Bool) : inversions (List.ofFn a) =
      ∑ i, ∑ j, if i < j ∧ a i=false ∧ a j=true then 1 else 0 := by
    induction k with
    | zero => simp [inversions]
    | succ k ih =>
      rw [List.ofFn_succ,inversions,ih,Fin.sum_univ_succ]
      simp only [Fin.sum_univ_succ,Fin.not_lt_zero,false_and,if_false,Fin.succ_lt_succ_iff,zero_add]
      cases he : a 0 <;> simp [he,ones_ofFn,Nat.add_comm]
  rw [inner,binaryPairs,Finset.card_filter,Fintype.sum_prod_type]

def prefixMark (σ τ : Equiv.Perm (Fin n)) (k : ℕ) (i : Fin n) := decide ((τ.symm (σ i)).val < k)

def orient (σ : Equiv.Perm (Fin n)) (ij : Fin n × Fin n) : Fin n × Fin n :=
  if σ ij.1 < σ ij.2 then (σ ij.1,σ ij.2) else (σ ij.2,σ ij.1)

theorem pair_count_le_kendall (σ τ : Equiv.Perm (Fin n)) (k : ℕ) :
    (binaryPairs (prefixMark σ τ k)).card ≤ kendallDistance σ τ := by
  classical
  unfold kendallDistance; apply Finset.card_le_card_of_injOn (orient σ)
  · rintro ⟨i,j⟩ hp
    obtain ⟨hij,h0,h1⟩ := (Finset.mem_filter.mp hp).2
    change i.val < j.val at hij
    have left : k ≤ (τ.symm (σ i)).val := by simpa [prefixMark] using h0
    have right : (τ.symm (σ j)).val < k := by simpa [prefixMark] using h1
    have distinct : σ i ≠ σ j := fun e => (show i ≠ j from Fin.ne_of_lt hij) (σ.injective e)
    apply Finset.mem_filter.mpr; refine ⟨Finset.mem_univ _,?_⟩
    by_cases ho : σ i < σ j
    · simp only [orient,ho,if_true,Equiv.symm_apply_apply]; refine ⟨ho,?_⟩
      intro e; have := (Iff.of_eq e).mp hij; omega
    · have rev : σ j < σ i := lt_of_le_of_ne (le_of_not_gt ho) distinct.symm
      simp only [orient,ho,if_false,Equiv.symm_apply_apply]; refine ⟨rev,?_⟩
      intro e; have := (Iff.of_eq e).mpr (show (τ.symm (σ j)).val < (τ.symm (σ i)).val by omega); omega
  · rintro ⟨i,j⟩ hp ⟨u,v⟩ hq he
    have hij : i.val < j.val := (Finset.mem_filter.mp hp).2.1
    have huv : u.val < v.val := (Finset.mem_filter.mp hq).2.1
    by_cases a : σ i < σ j <;> by_cases b : σ u < σ v <;>
      simp only [orient,a,b,if_true,if_false,Prod.mk.injEq,Equiv.apply_eq_iff_eq] at he <;>
      obtain ⟨e1,e2⟩ := he <;> subst_vars <;> first | rfl | omega

theorem cut_close_to_prefix (σ τ : Equiv.Perm (Fin n)) (k : ℕ) :
    ∃ j ≤ n, mismatch (List.ofFn (prefixMark σ τ k)) j ≤ (Nat.sqrt (8*kendallDistance σ τ+1)-1)/2 := by
  obtain ⟨j,hj,hh⟩ := inversion_allowance ((pairs_ofFn _).le.trans (pair_count_le_kendall σ τ k))
  exact ⟨j,by simpa using hj,hh⟩

end CutEdit
end GlobalOptimalCutReordering

-- Source module: TensorCuts
noncomputable section
open scoped BigOperators
namespace GlobalOptimalCutReordering
namespace Tensor
variable {F : Type*} [Field F] {n D : ℕ}
abbrev Word (n D : ℕ) := Fin n → Fin (D+1)

def positions (σ : Equiv.Perm (Fin n)) (k : ℕ) : Finset (Fin n) := Finset.univ.filter fun v => (σ.symm v).val < k
@[simp] theorem mem_positions (σ : Equiv.Perm (Fin n)) (k : ℕ) (v : Fin n) : v ∈ positions σ k ↔ (σ.symm v).val < k := by simp [positions]

def splice (S : Finset (Fin n)) (a b : Word n D) : Word n D := fun i => if i ∈ S then a i else b i

def tensorOf (A : ExplicitROABP F n D) (x : Word n D) : F := formalCoefficient A (fun i => (x i).val)

def flatten (T : Word n D → F) (S : Finset (Fin n)) : Matrix (Word n D) (Word n D) F := fun a b => T (splice S a b)

def residualSpace (T : Word n D → F) (S : Finset (Fin n)) : Submodule F (Word n D → F) := Submodule.span F (Set.range (fun a b => T (splice S a b)))

def symDiff (S U : Finset (Fin n)) : Finset (Fin n) := (S \ U) ∪ (U \ S)

end Tensor
end GlobalOptimalCutReordering

-- Source module: TensorOriginalRank
noncomputable section
open scoped BigOperators
namespace GlobalOptimalCutReordering.Tensor
variable {F : Type*} [Field F] {n D k : ℕ}

def readPre (σ : Equiv.Perm (Fin n)) (h : k ≤ n) (w : Word n D) (i : Fin k) := w (σ ⟨i.val,by omega⟩)
def readSuf (σ : Equiv.Perm (Fin n)) (h : k ≤ n) (w : Word n D) (i : Fin (n-k)) := w (σ ⟨k+i.val,by omega⟩)
def padPre (σ : Equiv.Perm (Fin n)) (a : Fin k → Fin (D+1)) : Word n D := fun v => if hv : (σ.symm v).val < k then a ⟨_,hv⟩ else 0
def padSuf (σ : Equiv.Perm (Fin n)) (b : Fin (n-k) → Fin (D+1)) : Word n D := fun v => if hv : k ≤ (σ.symm v).val then b ⟨(σ.symm v).val-k,by omega⟩ else 0

@[simp] theorem read_pad_pre (σ : Equiv.Perm (Fin n)) (h : k≤n) (a : Fin k → Fin (D+1)) : readPre σ h (padPre σ a)=a := by
  funext i; simp [readPre,padPre,i.isLt]
@[simp] theorem read_pad_suf (σ : Equiv.Perm (Fin n)) (h : k≤n) (b : Fin (n-k) → Fin (D+1)) : readSuf σ h (padSuf σ b)=b := by
  funext i; simp [readSuf,padSuf]

theorem splice_nat (σ : Equiv.Perm (Fin n)) (h : k≤n) (a b : Word n D) (v : Fin n) :
    prefixExponent σ h (readPre σ h a) v + suffixExponent σ h (readSuf σ h b) v = (splice (positions σ k) a b v).val := by
  by_cases hv : (σ.symm v).val < k
  · simp [prefixExponent,suffixExponent,readPre,splice,hv,not_le.mpr hv]
  · have hle : k ≤ (σ.symm v).val := by omega
    simp [prefixExponent,suffixExponent,readSuf,splice,hv,hle]

theorem full_is_sub (A : ExplicitROABP F n D) (k : ℕ) (h : k≤n) :
    flatten (tensorOf A) (positions A.order k) = (cutCoefficientMatrix A k h).submatrix (readPre A.order h) (readSuf A.order h) := by
  ext a b; unfold flatten tensorOf; change formalCoefficient A _ = formalCoefficient A _
  apply congrArg (formalCoefficient A); funext v; exact (splice_nat A.order h a b v).symm

theorem rank_flatten_eq_nisan (A : ExplicitROABP F n D) (k : ℕ) (h : k≤n) :
    (flatten (tensorOf A) (positions A.order k)).rank = nisanCutRank A k h := by
  let M := flatten (tensorOf A) (positions A.order k)
  let c := cutCoefficientMatrix A k h
  have hs : c = M.submatrix (padPre A.order) (padSuf A.order) := by
    ext a b; change _ = flatten (tensorOf A) (positions A.order k) _ _
    rw [full_is_sub A k h]; simp [Matrix.submatrix,c]
  apply le_antisymm
  · rw [full_is_sub A k h]; exact Matrix.rank_submatrix_le ..
  · change c.rank ≤ M.rank; rw [hs]; exact Matrix.rank_submatrix_le ..

theorem residual_rank (T : Word n D → F) (S : Finset (Fin n)) : (flatten T S).rank = Module.finrank F (residualSpace T S) :=
  Matrix.rank_eq_finrank_span_row _

theorem outside_zero (A : ExplicitROABP F n D) (e : Fin n → ℕ) (v : Fin n) (hv : D < e v) : formalCoefficient A e = 0 := by
  have hz (p : ROABPPath A) : pathCoefficient A p e = 0 := by
    apply Finset.prod_eq_zero (i:=A.order.symm v) (Finset.mem_univ _)
    simp [not_le.mpr hv]
  simp [formalCoefficient,hz]

theorem same_of_tensor (A B : ExplicitROABP F n D) (h : tensorOf A = tensorOf B) : sameFormalPolynomial A B := by
  intro e; by_cases hb : ∀ i, e i ≤ D
  · exact congrFun h (fun i => ⟨e i,Nat.lt_succ_of_le (hb i)⟩)
  · push_neg at hb; obtain ⟨i,hi⟩ := hb; rw [outside_zero A e i hi,outside_zero B e i hi]

def zeroROABP (F : Type*) [Field F] (n D : ℕ) (σ : Equiv.Perm (Fin n)) : ExplicitROABP F n D :=
  ⟨σ,0,fun _ => 1,rfl,rfl,fun _ _ _ _ => 0⟩

@[simp] theorem zeroROABP_coeff (σ : Equiv.Perm (Fin n)) (e : Fin n → ℕ) : formalCoefficient (zeroROABP F n D σ) e = 0 := by
  simp [formalCoefficient,zeroROABP]

end GlobalOptimalCutReordering.Tensor

-- Source module: OriginalPathSplit
noncomputable section
open scoped BigOperators
open Classical

namespace GlobalOptimalCutReordering
namespace Tensor

variable {F : Type*} [Field F] {n D : ℕ}

/-- The sole state at either boundary is forced by the declared width. -/
theorem path_has_left_boundary (A : ExplicitROABP F n D) (p : ROABPPath A) :
    p 0 = ⟨0, by rw [A.leftWidth]; omega⟩ := by
  apply Fin.ext; have h := (p 0).isLt; have hw := A.leftWidth; change (p 0).val = 0; omega

theorem path_has_right_boundary (A : ExplicitROABP F n D) (p : ROABPPath A) :
    p (Fin.last n) = ⟨0, by rw [A.rightWidth]; omega⟩ := by
  apply Fin.ext; have h := (p (Fin.last n)).isLt; have hw := A.rightWidth; change (p (Fin.last n)).val = 0; omega

/-- With unit boundary widths every state assignment is a complete path. -/
theorem every_path_is_complete (A : ExplicitROABP F n D) (p : ROABPPath A) :
    isCompletePath A p :=
  ⟨path_has_left_boundary A p, path_has_right_boundary A p⟩

/-- Consequently the path sum in formal coefficient semantics has no boundary
indicator. This form is convenient when splitting paths at an internal layer. -/
theorem formalCoefficient_eq_path_sum (A : ExplicitROABP F n D)
    (e : Fin n → ℕ) :
    formalCoefficient A e = A.scalar * ∑ p : ROABPPath A, pathCoefficient A p e := by
  simp [formalCoefficient, every_path_is_complete]

end Tensor
end GlobalOptimalCutReordering

-- Source module: TensorResidualLayers
noncomputable section
open scoped BigOperators
namespace GlobalOptimalCutReordering.Tensor
variable {F : Type*} [Field F] {n D : ℕ}

abbrev layer (T : Word n D → F) (σ : Equiv.Perm (Fin n)) (i : Fin (n+1)) := residualSpace T (positions σ i.val)

theorem empty_positions (σ : Equiv.Perm (Fin n)) : positions σ 0 = ∅ := by ext; simp
theorem full_positions (σ : Equiv.Perm (Fin n)) : positions σ n = Finset.univ := by ext i; simp [(σ.symm i).isLt]
@[simp] theorem splice_empty (a b : Word n D) : splice ∅ a b = b := by funext; simp [splice]
@[simp] theorem splice_full (a b : Word n D) : splice Finset.univ a b = a := by funext; simp [splice]

theorem layer_first (T : Word n D → F) (σ : Equiv.Perm (Fin n)) : layer T σ 0 = Submodule.span F {T} := by
  change residualSpace T (positions σ 0) = _; rw [empty_positions]; simp [residualSpace]

theorem layer_last (T : Word n D → F) (σ : Equiv.Perm (Fin n)) (hn : T ≠ 0) : layer T σ (Fin.last n) = Submodule.span F {(1 : Word n D→F)} := by
  change residualSpace T (positions σ n) = _; rw [full_positions]
  have row (a : Word n D) : (fun b => T (splice Finset.univ a b)) = T a • (1 : Word n D → F) := by funext; simp
  have ex : ∃a,T a ≠ 0 := by_contra fun h => hn (funext (fun a => by simpa using not_ne_iff.mp (fun ha => h ⟨a,ha⟩)))
  obtain ⟨a,ha⟩ := ex
  apply le_antisymm
  · apply Submodule.span_le.mpr; rintro z ⟨v,rfl⟩
    change (fun b => T (splice Finset.univ v b)) ∈ Submodule.span F {(1 : Word n D → F)}
    rw [row v]; exact Submodule.smul_mem _ _ (Submodule.subset_span (Set.mem_singleton _))
  · apply Submodule.span_le.mpr; rintro z (rfl : z=(1:Word n D→F))
    have hmem : (fun b => T (splice Finset.univ a b)) ∈ residualSpace T Finset.univ := Submodule.subset_span ⟨a,rfl⟩
    rw [row] at hmem
    have h := (residualSpace T Finset.univ).smul_mem (T a)⁻¹ hmem
    simpa [smul_smul,ha] using h

theorem layer_first_rank (T : Word n D → F) (σ : Equiv.Perm (Fin n)) (hn : T ≠ 0) : Module.finrank F (layer T σ 0) = 1 := by rw [layer_first]; exact finrank_span_singleton hn

theorem layer_last_rank (T : Word n D → F) (σ : Equiv.Perm (Fin n)) (hn : T ≠ 0) : Module.finrank F (layer T σ (Fin.last n)) = 1 := by
  rw [layer_last T σ hn]; exact finrank_span_singleton one_ne_zero

theorem terminal_constant (T : Word n D → F) (σ : Equiv.Perm (Fin n)) (z : layer T σ (Fin.last n)) (a b : Word n D) : z.val a = z.val b := by
  obtain ⟨g,hm⟩ := z
  change g a = g b
  change g ∈ residualSpace T (positions σ n) at hm; rw [full_positions] at hm
  induction hm using Submodule.span_induction with
  | mem v h => obtain ⟨u,rfl⟩ := h; simp
  | zero => rfl
  | add x y _ _ hx hy => simp [Pi.add_apply,hx,hy]
  | smul r x _ hx => simp [Pi.smul_apply,hx]

def initial (T : Word n D → F) (σ : Equiv.Perm (Fin n)) : layer T σ 0 := ⟨T,by rw [layer_first]; exact Submodule.subset_span (Set.mem_singleton _)⟩

def feed (σ : Equiv.Perm (Fin n)) (i : Fin n) (b : Fin (D+1)) : (Word n D → F) →ₗ[F] (Word n D → F) :=
  LinearMap.funLeft F F (fun w => Function.update w (σ i) b)

theorem feed_word (σ : Equiv.Perm (Fin n)) (i : Fin n) (b : Fin (D+1)) (a w : Word n D) :
    splice (positions σ i.val) a (Function.update w (σ i) b) =
      splice (positions σ (i.val+1)) (Function.update a (σ i) b) w := by
  funext j; by_cases hj : j=σ i
  · subst j; simp [splice]
  · have hn : (σ.symm j).val ≠ i.val := fun e => hj (by have he : σ.symm j = i := Fin.ext e; simpa using congrArg σ he)
    by_cases hlt : (σ.symm j).val < i.val
    · simp [splice,hlt,show (σ.symm j).val < i.val+1 by omega,Function.update_of_ne hj]
    · simp [splice,hlt,show ¬ (σ.symm j).val < i.val+1 by omega,Function.update_of_ne hj]

theorem feed_mem (T : Word n D → F) (σ : Equiv.Perm (Fin n)) (i : Fin n) (b : Fin (D+1)) {z : Word n D → F}
    (hz : z ∈ layer T σ i.castSucc) : feed σ i b z ∈ layer T σ i.succ := by
  induction hz using Submodule.span_induction with
  | mem y hy =>
    obtain ⟨a,rfl⟩ := hy
    apply Submodule.subset_span; use Function.update a (σ i) b
    funext w; exact congrArg T (feed_word σ i b a w).symm
  | zero => rw [map_zero]; exact Submodule.zero_mem _
  | add x y _ _ hx hy => rw [map_add]; exact Submodule.add_mem _ hx hy
  | smul r x _ hx => rw [map_smul]; exact Submodule.smul_mem _ r hx

def step (T : Word n D → F) (σ : Equiv.Perm (Fin n)) (i : Fin n) (b : Fin (D+1)) :
    layer T σ i.castSucc →ₗ[F] layer T σ i.succ := (feed σ i b).restrict (fun x hx => feed_mem T σ i b hx)

abbrev width (T : Word n D → F) (σ : Equiv.Perm (Fin n)) (i : Fin (n+1)) := Module.finrank F (layer T σ i)
noncomputable def basis (T : Word n D → F) (σ : Equiv.Perm (Fin n)) (i : Fin (n+1)) := Module.finBasis F (layer T σ i)

end GlobalOptimalCutReordering.Tensor

-- Source module: TensorPathContraction
noncomputable section
open scoped BigOperators
namespace GlobalOptimalCutReordering.Tensor

/-- Repeated expansion of a finite linear transition, with the original
    dependent family of state spaces. No state paths are omitted or duplicated. -/
theorem path_contraction {F : Type*} [CommSemiring F] (n : ℕ) (V : Fin (n+1)→Type*) [∀i, Fintype (V i)]
    (edge : (i : Fin n) → V i.castSucc → V i.succ → F) (value : (i : Fin (n+1)) → V i → F)
    (rec : ∀ (i : Fin n) (s : V i.castSucc), value i.castSucc s = ∑ t, edge i s t * value i.succ t)
    (init : V 0 → F) :
    (∑ p : (i : Fin (n+1)) → V i, init (p 0) * (∏ i : Fin n, edge i (p i.castSucc) (p i.succ)) * value (Fin.last n) (p (Fin.last n))) =
    ∑ s, init s * value 0 s := by
  classical
  induction n with
  | zero =>
    let e : ((i : Fin 1) → V i) ≃ V 0 := ⟨fun p => p 0,fun s => Fin.cases s (fun i => Fin.elim0 i),
      fun p => by funext i; refine Fin.cases ?_ (fun j => Fin.elim0 j) i; rfl,fun _ => rfl⟩
    apply Fintype.sum_equiv e; intro p; change _ = init (p 0) * value 0 (p 0); simp
  | succ n ih =>
    let V' (i : Fin (n+1)) := V i.succ
    let edge' (i : Fin n) : V' i.castSucc → V' i.succ → F := edge i.succ
    let val' (i : Fin (n+1)) : V' i → F := value i.succ
    have rec' (i : Fin n) (s : V' i.castSucc) : val' i.castSucc s = ∑ t, edge' i s t * val' i.succ t := rec i.succ s
    let G (p : (i : Fin (n+2)) → V i) := init (p 0) * (∏ i : Fin (n+1), edge i (p i.castSucc) (p i.succ)) * value (Fin.last (n+1)) (p (Fin.last (n+1)))
    let f (s : V 0) (p : (i : Fin (n+1)) → V' i) :=
      (init s * edge 0 s (p 0)) * (∏ i : Fin n, edge' i (p i.castSucc) (p i.succ)) * val' (Fin.last n) (p (Fin.last n))
    have hG (s : V 0) (p : (i : Fin (n+1)) → V' i) : G (Fin.cons s p) = f s p := by
      unfold G f; rw [Fin.prod_univ_succ]; dsimp only [Fin.cons_zero,Fin.cons_succ,edge',val']
      change init s * (edge 0 s (p 0) * (∏ i : Fin n, edge i.succ (p i.castSucc) (p i.succ))) * value (Fin.last n).succ (p (Fin.last n)) = _
      rw [←mul_assoc]
    calc (∑ p, G p) = ∑ z : (V 0 × ((i : Fin (n+1)) → V' i)), f z.1 z.2 := by
           symm; apply Fintype.sum_equiv (Fin.consEquiv V); intro z; exact (hG z.1 z.2).symm
         _ = ∑ s : V 0, ∑ p, f s p := Fintype.sum_prod_type _
         _ = ∑ s : V 0, ∑ t, (init s * edge 0 s t) * val' 0 t := by
           apply Finset.sum_congr rfl; intro s _; exact ih V' edge' val' rec' (fun t => init s * edge 0 s t)
         _ = _ := by
           apply Finset.sum_congr rfl; intro s _
           rw [show value 0 s = ∑ t, edge 0 s t * val' 0 t from rec 0 s, Finset.mul_sum]
           apply Finset.sum_congr rfl; intro t _; exact mul_assoc ..

end GlobalOptimalCutReordering.Tensor

-- Source module: TensorPartitionRank
noncomputable section
open scoped BigOperators
open Classical

namespace GlobalOptimalCutReordering
namespace Tensor

variable {F : Type*} [Field F] {n D : ℕ}

/-- A matrix which factors through a finite index type has rank at most the
size of that type. -/
theorem rank_le_of_factorization {α β κ : Type*} [Fintype κ] [Fintype β]
    (M : Matrix α β F) (A : Matrix α κ F) (B : Matrix κ β F)
    (h : M = A * B) : M.rank ≤ Fintype.card κ := by
  rw [h]
  calc
    (A * B).rank ≤ min A.rank B.rank := Matrix.rank_mul_le A B
    _ ≤ A.rank := Nat.min_le_left _ _
    _ ≤ Fintype.card κ := Matrix.rank_le_card_width A

/-- The auxiliary label space on a cut symmetric difference has precisely the
cardinality appearing in the partition bound. -/
theorem card_labelIndex (X : Finset (Fin n)) :
    Fintype.card (X → Fin (D + 1)) = (D + 1) ^ X.card := by
  simp [Fintype.card_fun]

/-- Product index for a width-`w` decomposition and assignments on `X`. -/
theorem card_widthLabelIndex (w : ℕ) (X : Finset (Fin n)) :
    Fintype.card (Fin w × (X → Fin (D + 1))) = w * (D + 1) ^ X.card := by
  simp [Fintype.card_prod, card_labelIndex]

/-- Rank bound for a matrix factored through width labels and assignments on
`X`; this is the linear-algebra endpoint of the cut-partition argument. -/
theorem rank_le_widthLabel_factorization {α β : Type*} [Fintype α] [Fintype β]
    (w : ℕ) (X : Finset (Fin n))
    (M : Matrix α β F)
    (A : Matrix α (Fin w × (X → Fin (D + 1))) F)
    (B : Matrix (Fin w × (X → Fin (D + 1))) β F)
    (h : M = A * B) :
    M.rank ≤ w * (D + 1) ^ X.card := by
  rw [h]
  calc
    (A * B).rank ≤ Fintype.card (Fin w × (X → Fin (D + 1))) :=
      calc
        (A * B).rank ≤ min A.rank B.rank := Matrix.rank_mul_le A B
        _ ≤ A.rank := Nat.min_le_left _ _
        _ ≤ Fintype.card (Fin w × (X → Fin (D + 1))) :=
          Matrix.rank_le_card_width A
    _ = w * (D + 1) ^ X.card := card_widthLabelIndex w X

end Tensor
end GlobalOptimalCutReordering

-- Source module: TensorCutDistance
noncomputable section
open scoped BigOperators
namespace GlobalOptimalCutReordering.Tensor
open CutEdit
variable {n : ℕ}

theorem mismatch_sum (a : Fin n → Bool) (j : ℕ) : mismatch (List.ofFn a) j =
    ∑ i, if i.val < j then (if a i then 0 else 1) else (if a i then 1 else 0) := by
  induction n generalizing j with
  | zero => cases j <;> simp [mismatch,ones]
  | succ n ih =>
    cases j with
    | zero => simp only [List.ofFn_succ, mismatch, Nat.not_lt_zero, if_false]
              exact (List.ofFn_succ (f:=a) ▸ ones_ofFn a)
    | succ j => rw [List.ofFn_succ,mismatch,ih,Fin.sum_univ_succ]; simp

theorem count_disagreement (σ τ : Equiv.Perm (Fin n)) (j k : ℕ) :
    (symDiff (positions σ j) (positions τ k)).card = mismatch (List.ofFn (prefixMark σ τ k)) j := by
  classical
  let P := positions σ j; let S := positions τ k
  let dist (v : Fin n) := if v ∈ P then (if v ∈ S then 0 else 1) else (if v ∈ S then 1 else 0)
  have hset : symDiff P S = Finset.univ.filter (fun v => (v ∈ P ∧ v ∉ S) ∨ (v ∈ S ∧ v ∉ P)) := by ext; simp [symDiff]
  have hh : (symDiff P S).card = ∑ v,dist v := by
    rw [hset,Finset.card_filter]; apply Finset.sum_congr rfl; intro v _
    by_cases hp : v∈P <;> by_cases hs : v∈S <;> simp [hp,hs,dist]
  rw [mismatch_sum]; calc _ = ∑ v, dist v := hh
                       _ = ∑ i, dist (σ i) := (Equiv.sum_comp σ dist).symm
                       _ = _ := by
                         apply Finset.sum_congr rfl; intro v _; simp [dist,P,S,prefixMark]

theorem nearby_cut (σ τ : Equiv.Perm (Fin n)) (k : ℕ) : ∃ j≤n,
    (symDiff (positions σ j) (positions τ k)).card ≤ (Nat.sqrt (8*kendallDistance σ τ+1)-1)/2 := by
  obtain ⟨j,hj,hr⟩ := cut_close_to_prefix σ τ k; exact ⟨j,hj,(count_disagreement σ τ j k).le.trans hr⟩

end GlobalOptimalCutReordering.Tensor

-- Source module: TensorRealization
noncomputable section
open scoped BigOperators
open Classical
namespace GlobalOptimalCutReordering.Tensor
variable {F : Type*} [Field F] {n D : ℕ}

theorem expand_at (T : Word n D → F) (σ : Equiv.Perm (Fin n)) (i : Fin (n+1)) (z : layer T σ i) (x : Word n D) :
    ∑ s, (basis T σ i).repr z s * (basis T σ i s).val x = z.val x := by
  have e := congrArg (fun y : layer T σ i => y.val x) ((basis T σ i).sum_repr z)
  simpa only [Submodule.coe_sum,Finset.sum_apply,Submodule.coe_smul_of_tower,Pi.smul_apply,smul_eq_mul] using e

def transition (T : Word n D → F) (σ : Equiv.Perm (Fin n)) (i : Fin n) (b : Fin (D+1)) (s : Fin (width T σ i.castSucc)) (t : Fin (width T σ i.succ)) : F :=
  (basis T σ i.succ).repr (step T σ i b (basis T σ i.castSucc s)) t

def leftIdx (T : Word n D → F) (σ : Equiv.Perm (Fin n)) (h : T ≠ 0) : Fin (width T σ 0) := ⟨0,by rw [width,layer_first_rank T σ h]; decide⟩
def rightIdx (T : Word n D → F) (σ : Equiv.Perm (Fin n)) (h : T ≠ 0) : Fin (width T σ (Fin.last n)) := ⟨0,by rw [width,layer_last_rank T σ h]; decide⟩

def realizer (T : Word n D → F) (σ : Equiv.Perm (Fin n)) (h : T ≠ 0) : ExplicitROABP F n D :=
  ⟨σ,(basis T σ 0).repr (initial T σ) (leftIdx T σ h) * (basis T σ (Fin.last n) (rightIdx T σ h)).val (fun _=>0),
    width T σ,layer_first_rank T σ h,layer_last_rank T σ h,transition T σ⟩

theorem eval_tensor (A : ExplicitROABP F n D) (x : Word n D) : tensorOf A x =
    A.scalar * ∑ p : ROABPPath A, ∏ i : Fin n, A.edge i (x (A.order i)) (p i.castSucc) (p i.succ) := by
  rw [tensorOf,formalCoefficient_eq_path_sum]; congr 1; apply Finset.sum_congr rfl; intro p _
  unfold pathCoefficient; apply Finset.prod_congr rfl; intro i _; simp [Nat.le_of_lt_succ (x (A.order i)).isLt]

theorem realizer_correct (T : Word n D → F) (σ : Equiv.Perm (Fin n)) (hn : T ≠ 0) : tensorOf (realizer T σ hn) = T := by
  funext x
  let V (i : Fin (n+1)) := Fin (width T σ i)
  let f (i : Fin n) := transition T σ i (x (σ i))
  let value (i : Fin (n+1)) (s : V i) := (basis T σ i s).val x
  let ini := (basis T σ 0).repr (initial T σ)
  have hrec (i : Fin n) (s : V i.castSucc) : value i.castSucc s = ∑ t, f i s t * value i.succ t := by
    have hz := expand_at T σ i.succ (step T σ i (x (σ i)) (basis T σ i.castSucc s)) x
    refine Eq.trans ?_ hz.symm
    change _ = (basis T σ i.castSucc s).val (Function.update x (σ i) (x (σ i)))
    rw [Function.update_eq_self]
  have first (s : V 0) : s=leftIdx T σ hn := by
    apply Fin.ext; have h := s.isLt; have hh : width T σ 0 = 1 := layer_first_rank T σ hn; change s.val = 0; omega
  have last (s : V (Fin.last n)) : s=rightIdx T σ hn := by
    apply Fin.ext; have h := s.isLt; have hh : width T σ (Fin.last n) = 1 := layer_last_rank T σ hn; change s.val = 0; omega
  have E := path_contraction n V f value hrec ini
  calc
    tensorOf (realizer T σ hn) x = _ := eval_tensor _ _
    _ = ∑ p : (i : Fin (n+1)) → V i, ini (p 0) * (∏ i : Fin n, f i (p i.castSucc) (p i.succ)) * value (Fin.last n) (p (Fin.last n)) := by
      rw [Finset.mul_sum]; apply Finset.sum_congr rfl; intro p _
      change (ini (leftIdx T σ hn) * (basis T σ (Fin.last n) (rightIdx T σ hn)).val (fun _=>0)) * _ = _
      unfold value; rw [first (p 0),last (p (Fin.last n)),terminal_constant T σ _ x (fun _=>0)]; ac_rfl
    _ = _ := E
    _ = T x := expand_at T σ 0 (initial T σ) x

end GlobalOptimalCutReordering.Tensor

-- Source module: TensorForwardBackward
noncomputable section
open scoped BigOperators
namespace GlobalOptimalCutReordering.Tensor
variable {F : Type*} [Field F] {n D : ℕ}

def separable (T : Word n D→F) (P : Finset (Fin n)) (w : ℕ) : Prop :=
  ∃ f g : Fin w → Word n D → F, ∀ a b, T (splice P a b) = ∑ s, f s a * g s b

def forward (A : ExplicitROABP F n D) (x : Word n D) (k : Fin (n+1)) : Fin (A.width k)→F :=
  Fin.induction (motive:=fun k => Fin (A.width k)→F) (fun _=>A.scalar)
    (fun i f t => ∑ s, f s * A.edge i (x (A.order i)) s t) k

def backward (A : ExplicitROABP F n D) (x : Word n D) (k : Fin (n+1)) : Fin (A.width k)→F :=
  Fin.reverseInduction (motive:=fun k => Fin (A.width k)→F) (fun _=>1)
    (fun i f s => ∑ t, A.edge i (x (A.order i)) s t * f t) k

@[simp] theorem forward_zero (A : ExplicitROABP F n D) (x : Word n D) : forward A x 0 = fun _=> A.scalar := Fin.induction_zero ..
@[simp] theorem forward_succ (A : ExplicitROABP F n D) (x : Word n D) (i : Fin n) : forward A x i.succ =
    fun t => ∑ s, forward A x i.castSucc s * A.edge i (x (A.order i)) s t := Fin.induction_succ ..
@[simp] theorem backward_last (A : ExplicitROABP F n D) (x : Word n D) : backward A x (Fin.last n) = fun _=> 1 := Fin.reverseInduction_last
@[simp] theorem backward_cast (A : ExplicitROABP F n D) (x : Word n D) (i : Fin n) : backward A x i.castSucc =
    fun s => ∑ t, A.edge i (x (A.order i)) s t * backward A x i.succ t := Fin.reverseInduction_castSucc i

theorem original_contract (A : ExplicitROABP F n D) (x : Word n D) (k : Fin (n+1)) :
    tensorOf A x = ∑ s,forward A x k s * backward A x k s := by
  induction k using Fin.induction with
  | zero =>
    have eq := path_contraction n (fun i => Fin (A.width i)) (fun i => A.edge i (x (A.order i))) (backward A x)
      (fun i s => congrFun (backward_cast A x i) s) (fun _=> A.scalar)
    rw [eval_tensor,Finset.mul_sum]; simpa only [backward_last,mul_one,forward_zero] using eq
  | succ i ih =>
    rw [ih,forward_succ,backward_cast]; simp only [Finset.sum_mul,Finset.mul_sum,mul_assoc]
    exact Finset.sum_comm

theorem forward_local (A : ExplicitROABP F n D) (x y : Word n D) (k : Fin (n+1))
    (h : ∀i:Fin n, i.val<k.val → x (A.order i)=y (A.order i)) : forward A x k=forward A y k := by
  induction k using Fin.induction with
  | zero => simp
  | succ i ih => rw [forward_succ,forward_succ,ih (fun j hj=>h j (by change j.val < i.val at hj; change j.val < i.val+1; omega)),h i (by simp)]

theorem backward_local (A : ExplicitROABP F n D) (x y : Word n D) (k : Fin (n+1))
    (h : ∀ i : Fin n, k.val ≤ i.val → x (A.order i)=y (A.order i)) : backward A x k=backward A y k := by
  induction k using Fin.reverseInduction with
  | last => simp
  | cast i ih => rw [backward_cast,backward_cast,ih (fun j hj=>h j (by simpa only [Fin.val_castSucc] using Nat.le_trans (Nat.le_succ i.val) hj)),h i (by simp)]

theorem original_sep (A : ExplicitROABP F n D) (k : Fin (n+1)) : separable (tensorOf A) (positions A.order k.val) (A.width k) := by
  refine ⟨fun s a => forward A a k s,fun s b => backward A b k s,?_⟩
  intro a b; rw [original_contract A _ k]
  rw [forward_local A _ a k (by intro i hi; simp [splice,hi]),backward_local A _ b k (by intro i hi; simp [splice,not_lt.mpr hi])]

end GlobalOptimalCutReordering.Tensor

-- Source module: TensorRankTransfer
noncomputable section
open scoped BigOperators
open Classical
namespace GlobalOptimalCutReordering.Tensor
variable {F : Type*} [Field F] {n D : ℕ}

def patch (X : Finset (Fin n)) (l : X → Fin (D+1)) (a : Word n D) : Word n D := fun v => if hv : v∈X then l ⟨v,hv⟩ else a v

theorem rank_transfer (T : Word n D → F) (P S : Finset (Fin n)) (w : ℕ) (hp : separable T P w) :
    (flatten T S).rank ≤ w*(D+1)^(symDiff P S).card := by
  obtain ⟨f,g,sep⟩ := hp
  let X := symDiff P S
  let L := X → Fin (D+1)
  let leftOK (a : Word n D) (l : L) := ∀ v : X, v.val∈S → a v.val = l v
  let rightOK (b : Word n D) (l : L) := ∀ v : X, v.val∉S → b v.val = l v
  let A : Matrix (Word n D) (Fin w × L) F := fun a il => if leftOK a il.2 then f il.1 (patch X il.2 a) else 0
  let B : Matrix (Fin w × L) (Word n D) F := fun il b => if rightOK b il.2 then g il.1 (patch X il.2 b) else 0
  apply rank_le_widthLabel_factorization w X _ A B
  ext a b
  let l0 : L := fun v => splice S a b v.val
  have hL : leftOK a l0 := by intro v hv; simp [l0,splice,hv]
  have hR : rightOK b l0 := by intro v hv; simp [l0,splice,hv]
  have uniq {l : L} (hl : leftOK a l) (hr : rightOK b l) : l=l0 := by
    funext v; by_cases hv : v.val∈S
    · simpa [l0,splice,hv] using (hl v hv).symm
    · simpa [l0,splice,hv] using (hr v hv).symm
  have lift : splice P (patch X l0 a) (patch X l0 b) = splice S a b := by
    funext v; by_cases hvp : v∈P <;> by_cases hvs : v∈S <;> simp [splice,patch,l0,X,symDiff,hvp,hvs]
  rw [Matrix.mul_apply,Fintype.sum_prod_type]
  calc
    flatten T S a b = ∑ s, f s (patch X l0 a)*g s (patch X l0 b) := (congrArg T lift).symm.trans (sep _ _)
    _ = _ := by
      apply Finset.sum_congr rfl; intro s _; symm
      rw [Finset.sum_eq_single l0]
      · simp [A,B,hL,hR]
      · intro l _ hne; by_cases hl : leftOK a l <;> by_cases hr : rightOK b l
        · exact (hne (uniq hl hr)).elim
        all_goals simp [A,B,hl,hr]
      · simp

end GlobalOptimalCutReordering.Tensor

-- Source module: TensorComplete
noncomputable section
open scoped BigOperators
namespace GlobalOptimalCutReordering.Tensor

theorem full_reordering : GlobalOptimalCutReorderingStatement := by
  classical
  intro F _ _ n D w A τ hw
  let T := tensorOf A
  by_cases zero : T=0
  · let B := zeroROABP F n D τ
    have bz : tensorOf B = 0 := by funext x; exact zeroROABP_coeff τ _
    have same := same_of_tensor A B (zero.trans bz.symm)
    exact ⟨B,rfl,same,Or.inl ⟨fun e => (same e).trans (zeroROABP_coeff τ e), fun _=>rfl⟩⟩
  · let B := realizer T τ zero
    have hB : tensorOf B=T := realizer_correct T τ zero
    have same := same_of_tensor A B hB.symm
    have witness : ∃ x,T x≠0 := by by_contra! h; exact zero (funext h)
    obtain ⟨x,hx⟩ := witness
    refine ⟨B,rfl,same,Or.inr ⟨⟨fun i=>(x i).val,hx⟩,?_,?_⟩⟩
    · intro k; rw [←rank_flatten_eq_nisan,show B.order = τ from rfl,hB,residual_rank]; rfl
    · intro k
      let P (j : ℕ) := positions A.order j
      let S := positions τ (k.val+1)
      let r := (Nat.sqrt (8*kendallDistance A.order τ+1)-1)/2
      obtain ⟨j,hj,hd⟩ := nearby_cut A.order τ (k.val+1)
      let q : Fin (n+1) := ⟨j,by omega⟩
      have hs : separable T (P j) (A.width q) := original_sep A q
      have hd' : (symDiff (P j) S).card ≤ r := hd
      calc
        internalCutWidths B k = (flatten T S).rank := (residual_rank T S).symm
        _ ≤ A.width q*(D+1)^(symDiff (P j) S).card := rank_transfer T _ _ _ hs
        _ ≤ max 1 w * (D+1)^r := Nat.mul_le_mul ((hw q).trans (Nat.le_max_right _ _)) (Nat.pow_le_pow_right (by omega) hd')

end GlobalOptimalCutReordering.Tensor

theorem solution : GlobalOptimalCutReordering.GlobalOptimalCutReorderingStatement := GlobalOptimalCutReordering.Tensor.full_reordering

#print axioms solution
