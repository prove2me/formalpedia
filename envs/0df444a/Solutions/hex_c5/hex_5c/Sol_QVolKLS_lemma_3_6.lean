-- Prove2me | solution 1 for QVolKLS.lemma_3_6
-- status  : ACCEPTED   (prove)
-- author  : @wurtle
-- created : 2026-12-17T19:36:02.599102+00:00
-- url     : https://prove2.me/submissions/6717eccd-9b31-4bc2-b6d4-a0f3e67d9077

import Definitions.hex_85.hex_5b.Def_QVolKLS_fourthMomentNorm
import Definitions.hex_7e.hex_36.Def_QAlgorithms_Defs_Channel
import Theorems.hex_09.hex_61.Thm_TraceNormSeminorm_traceNorm_add_le
import Theorems.hex_1a.hex_0c.Thm_TraceNormSeminorm_traceNorm_smul
import Theorems.hex_3b.hex_b7.Thm_TraceNormBasics_traceNorm_of_posSemidef

set_option autoImplicit false

open QVolKLS
open QAlgorithms
open scoped ComplexOrder Matrix MatrixOrder

/-- A Kraus map is additive in its argument (difference form). -/
private lemma krausApply_sub' {K ι κ : Type} [Fintype K] [Fintype ι]
    (E : K → Matrix κ ι ℂ) (A B : Matrix ι ι ℂ) :
    krausApply E (A - B) = krausApply E A - krausApply E B := by
  unfold krausApply
  rw [← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [Matrix.mul_sub, Matrix.sub_mul]

/-- A Kraus map sends Hermitian matrices to Hermitian matrices. -/
private lemma krausApply_isHermitian' {K ι κ : Type} [Fintype K] [Fintype ι]
    (E : K → Matrix κ ι ℂ) {A : Matrix ι ι ℂ} (hA : A.IsHermitian) :
    (krausApply E A).IsHermitian := by
  unfold krausApply
  show IsSelfAdjoint _
  refine isSelfAdjoint_sum _ fun j _ => ?_
  show (E j * A * (E j)ᴴ)ᴴ = E j * A * (E j)ᴴ
  rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose,
    hA.eq, Matrix.mul_assoc]

/-- A Kraus map sends positive semidefinite matrices to positive semidefinite matrices. -/
private lemma krausApply_posSemidef' {K ι κ : Type} [Fintype K] [Fintype ι] [Fintype κ]
    (E : K → Matrix κ ι ℂ) {A : Matrix ι ι ℂ} (hA : A.PosSemidef) :
    (krausApply E A).PosSemidef := by
  unfold krausApply
  exact Matrix.posSemidef_sum _ fun j _ => hA.mul_mul_conjTranspose_same (E j)

/-- A normalized Kraus map preserves the trace. -/
private lemma krausApply_trace' {K ι κ : Type} [Fintype K] [Fintype ι] [Fintype κ]
    [DecidableEq ι] (E : K → Matrix κ ι ℂ) (hE : IsKrausFamily E) (A : Matrix ι ι ℂ) :
    (krausApply E A).trace = A.trace := by
  unfold krausApply
  rw [Matrix.trace_sum]
  have h1 : ∀ j, (E j * A * (E j)ᴴ).trace = ((E j)ᴴ * E j * A).trace := by
    intro j
    rw [Matrix.trace_mul_comm, Matrix.mul_assoc]
  simp_rw [h1]
  rw [← Matrix.trace_sum, ← Finset.sum_mul]
  unfold IsKrausFamily at hE
  rw [hE, Matrix.one_mul]

/-- Jordan decomposition of a Hermitian matrix and the trace norm: `X = P - N` with `P, N ⪰ 0`
and `‖X‖₁ = Re tr P + Re tr N`. -/
private lemma jordan_decomp {ι : Type} [Fintype ι] [DecidableEq ι] {X : Matrix ι ι ℂ}
    (hX : X.IsHermitian) :
    ∃ P N : Matrix ι ι ℂ, P.PosSemidef ∧ N.PosSemidef ∧ X = P - N ∧
      traceNorm X = P.trace.re + N.trace.re := by
  have hsa : IsSelfAdjoint X := hX
  refine ⟨cfc (fun x : ℝ => max x 0) X, cfc (fun x : ℝ => max (-x) 0) X, ?_, ?_, ?_, ?_⟩
  · exact Matrix.nonneg_iff_posSemidef.mp
      (cfc_nonneg (f := fun x : ℝ => max x 0) (a := X) (fun x _ => le_max_right x 0))
  · exact Matrix.nonneg_iff_posSemidef.mp
      (cfc_nonneg (f := fun x : ℝ => max (-x) 0) (a := X) (fun x _ => le_max_right (-x) 0))
  · rw [← cfc_sub (fun x : ℝ => max x 0) (fun x : ℝ => max (-x) 0) X]
    conv_lhs => rw [← cfc_id' ℝ X]
    refine cfc_congr fun x _ => ?_
    rcases le_total 0 x with h | h
    · rw [max_eq_left h, max_eq_right (by linarith)]; ring
    · rw [max_eq_right h, max_eq_left (by linarith)]; ring
  · unfold traceNorm
    have hXX : Xᴴ * X = X ^ 2 := by rw [hX.eq, sq]
    rw [hXX, ← cfc_pow_id (R := ℝ) X 2, ← cfc_comp Real.sqrt (fun x : ℝ => x ^ 2) X]
    rw [← Complex.add_re, ← Matrix.trace_add,
      ← cfc_add (a := X) (fun x : ℝ => max x 0) (fun x : ℝ => max (-x) 0)]
    congr 2
    refine cfc_congr fun x _ => ?_
    simp only [Function.comp]
    rw [Real.sqrt_sq_eq_abs]
    rcases le_total 0 x with h | h
    · rw [abs_of_nonneg h, max_eq_left h, max_eq_right (by linarith)]; ring
    · rw [abs_of_nonpos h, max_eq_right h, max_eq_left (by linarith)]; ring

/-- Contractivity of a normalized Kraus map in trace norm on Hermitian matrices. -/
private lemma krausApply_traceNorm_le {K ι κ : Type} [Fintype K] [Fintype ι] [Fintype κ]
    [DecidableEq ι] [DecidableEq κ] (E : K → Matrix κ ι ℂ) (hE : IsKrausFamily E)
    {X : Matrix ι ι ℂ} (hX : X.IsHermitian) :
    traceNorm (krausApply E X) ≤ traceNorm X := by
  obtain ⟨P, N, hP, hN, rfl, hnorm⟩ := jordan_decomp hX
  rw [hnorm, krausApply_sub']
  have h1 : krausApply E P - krausApply E N = krausApply E P + (-1 : ℂ) • krausApply E N := by
    rw [neg_one_smul, sub_eq_add_neg]
  rw [h1]
  refine (TraceNormSeminorm.traceNorm_add_le _ _).trans ?_
  rw [TraceNormSeminorm.traceNorm_smul, norm_neg, norm_one, one_mul,
    TraceNormBasics.traceNorm_of_posSemidef (krausApply_posSemidef' E hP),
    TraceNormBasics.traceNorm_of_posSemidef (krausApply_posSemidef' E hN),
    krausApply_trace' E hE, krausApply_trace' E hE]

/-- Triangle inequality for the trace distance. -/
private lemma traceDist_triangle' {ι : Type} [Fintype ι] [DecidableEq ι] (A B C : Matrix ι ι ℂ) :
    traceDist A C ≤ traceDist A B + traceDist B C := by
  unfold traceDist
  have h : A - C = (A - B) + (B - C) := by abel
  rw [h]
  have := TraceNormSeminorm.traceNorm_add_le (A - B) (B - C)
  linarith

theorem solution (T : ℕ) (hT : 1 ≤ T) (n : ℕ → ℕ)
    (E Et : (k : ℕ) → Superop (Fin (n k)) (Fin (n (k + 1))))
    (hE : ∀ k < T, IsChannel (E k)) (hEt : ∀ k < T, IsChannel (Et k))
    (ρ ρt : (k : ℕ) → Matrix (Fin (n k)) (Fin (n k)) ℂ)
    (hρ : ∀ k ≤ T, (ρ k).PosSemidef ∧ (ρ k).trace = 1)
    (hρt0 : (ρt 0).PosSemidef ∧ (ρt 0).trace = 1)
    (hevol : ∀ k < T, ρt (k + 1) = Et k (ρt k))
    (eps Δ : ℕ → ℝ) (einit : ℝ)
    (h20 : ∀ k < T, traceDist (E k (ρ k)) (ρ (k + 1)) ≤ eps k)
    (h21 : ∀ k < T, traceDist (Et k (ρ k)) (E k (ρ k)) ≤ Δ k)
    (hinit : traceDist (ρt 0) (ρ 0) ≤ einit) :
    traceDist (ρt T) (ρ T) ≤ einit + ∑ k ∈ Finset.range T, (eps k + Δ k) := by
  -- the actual states stay Hermitian
  have hherm : ∀ k ≤ T, (ρt k).IsHermitian := by
    intro k
    induction k with
    | zero => intro _; exact hρt0.1.1
    | succ k ih =>
      intro hk
      rw [hevol k (by omega)]
      obtain ⟨m, K, _, hKap⟩ := hEt k (by omega)
      rw [hKap]
      exact krausApply_isHermitian' K (ih (by omega))
  have key : ∀ k ≤ T, traceDist (ρt k) (ρ k) ≤ einit + ∑ i ∈ Finset.range k, (eps i + Δ i) := by
    intro k
    induction k with
    | zero => intro _; simpa using hinit
    | succ k ih =>
      intro hk
      have hkT : k < T := by omega
      have ih' := ih (by omega)
      rw [Finset.sum_range_succ, hevol k hkT]
      obtain ⟨m, K, hK, hKap⟩ := hEt k hkT
      have c1 : traceDist (Et k (ρt k)) (Et k (ρ k)) ≤ traceDist (ρt k) (ρ k) := by
        rw [hKap, hKap]
        unfold traceDist
        rw [← krausApply_sub']
        have hd : (ρt k - ρ k).IsHermitian :=
          (hherm k (by omega)).sub (hρ k (by omega)).1.1
        have := krausApply_traceNorm_le K hK hd
        linarith
      have t1 := traceDist_triangle' (Et k (ρt k)) (Et k (ρ k)) (ρ (k + 1))
      have t2 := traceDist_triangle' (Et k (ρ k)) (E k (ρ k)) (ρ (k + 1))
      have e20 := h20 k hkT
      have e21 := h21 k hkT
      linarith
  exact key T le_rfl
