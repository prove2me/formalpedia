-- Prove2me | solution 1 for RelDecoding.Supplement.theorem_5_2
-- status  : ACCEPTED   (prove)
-- author  : @kaiyue
-- created : 2026-12-14T15:50:37.297076+00:00
-- url     : https://prove2.me/submissions/0bd07237-95db-489b-bf4c-7af38df3d193

import Mathlib
import Definitions.hex_11.hex_64.Def_LIDT_MIPStarRE_Quantum_FiniteMatrix_NormalizedTrace
import Definitions.hex_0a.hex_58.Def_RelDecoding_markedSpace
import Definitions.hex_30.hex_dd.Def_RelDecoding_relDist
import Definitions.hex_36.hex_92.Def_RelDecoding_Supplement_targetExpectation

set_option autoImplicit false

open LIDT.MIPStarRE.Quantum RelDecoding RelDecoding.Supplement

namespace P2M_c3a434a7

lemma wordEval_append {nA : Type*} [Fintype nA] [DecidableEq nA] {s : ℕ}
    (a : Fin s → Matrix nA nA ℂ) (w v : List (Fin s × Bool)) :
    wordEval a (w ++ v) = wordEval a w * wordEval a v := by
  simp [wordEval, List.map_append, List.prod_append]

lemma star_wordEval {nA : Type*} [Fintype nA] [DecidableEq nA] {s : ℕ}
    (a : Fin s → Matrix nA nA ℂ) (w : List (Fin s × Bool)) :
    star (wordEval a w) = wordEval a (w.reverse.map (fun l => (l.1, !l.2))) := by
  induction w with
  | nil => simp [wordEval]
  | cons l w ih =>
    have h1 : wordEval a (l :: w) = letterEval a l * wordEval a w := by simp [wordEval]
    have h2 : wordEval a [(l.1, !l.2)] = letterEval a (l.1, !l.2) := by simp [wordEval]
    rw [h1, star_mul, List.reverse_cons, List.map_append, wordEval_append, ← ih,
      List.map_singleton, h2]
    congr 1
    rcases l with ⟨i, e⟩
    cases e <;> simp [letterEval]

lemma mul_mem' {nA : Type*} [Fintype nA] [DecidableEq nA] {s : ℕ}
    (a : Fin s → Matrix nA nA ℂ) {x y : genAlg a} {p q : ℕ}
    (hx : x ∈ markedSpace a p) (hy : y ∈ markedSpace a q) : x * y ∈ markedSpace a (p + q) := by
  unfold markedSpace at hx hy ⊢
  induction hx using Submodule.span_induction with
  | mem x hx =>
    induction hy using Submodule.span_induction with
    | mem y hy =>
      obtain ⟨w, hw, rfl⟩ := hx
      obtain ⟨v, hv, rfl⟩ := hy
      exact Submodule.subset_span ⟨w ++ v, by simp; omega, wordEval_append a w v⟩
    | zero => simp
    | add y z _ _ h1 h2 => rw [mul_add]; exact add_mem h1 h2
    | smul c y _ h => rw [mul_smul_comm]; exact Submodule.smul_mem _ c h
  | zero => simp
  | add x z _ _ h1 h2 => rw [add_mul]; exact add_mem h1 h2
  | smul c x _ h => rw [smul_mul_assoc]; exact Submodule.smul_mem _ c h

lemma star_mem' {nA : Type*} [Fintype nA] [DecidableEq nA] {s : ℕ}
    (a : Fin s → Matrix nA nA ℂ) {x : genAlg a} {p : ℕ}
    (hx : x ∈ markedSpace a p) : star x ∈ markedSpace a p := by
  unfold markedSpace at hx ⊢
  induction hx using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨w, hw, rfl⟩ := hx
    exact Submodule.subset_span ⟨_, by simpa using hw, (star_wordEval a w).symm⟩
  | zero => simp
  | add x y _ _ h1 h2 => rw [star_add]; exact add_mem h1 h2
  | smul c x _ h => rw [star_smul]; exact Submodule.smul_mem _ _ h

lemma mono' {nA : Type*} [Fintype nA] [DecidableEq nA] {s : ℕ}
    (a : Fin s → Matrix nA nA ℂ) {p q : ℕ} (hpq : p ≤ q) :
    markedSpace a p ≤ markedSpace a q := by
  unfold markedSpace
  apply Submodule.span_mono
  rintro x ⟨w, hw, rfl⟩
  exact ⟨w, hw.trans hpq, rfl⟩

lemma trace_eq {nA nB : Type*} [Fintype nA] [DecidableEq nA] [Fintype nB] [DecidableEq nB]
    {s : ℕ} (a : Fin s → Matrix nA nA ℂ)
    (π : genAlg a →⋆ₐ[ℂ] Matrix nB nB ℂ) {Y : genAlg a} {t : ℕ} (hY : Y ∈ markedSpace a t)
    (ht : (t : ℕ∞) < relDist a π) :
    normalizedTrace (π Y) = normalizedTrace (Y : Matrix nA nA ℂ) := by
  by_contra hne
  have : relDist a π ≤ t := sInf_le ⟨t, ⟨Y, hY, hne⟩, rfl⟩
  exact absurd ht (not_lt.mpr this)

end P2M_c3a434a7

open P2M_c3a434a7

theorem solution {nA nB : Type*} [Fintype nA] [DecidableEq nA] [Fintype nB] [DecidableEq nB]
    {s : ℕ} (a : Fin s → Matrix nA nA ℂ) (b : Fin s → Matrix nB nB ℂ)
    (π : genAlg a →⋆ₐ[ℂ] Matrix nB nB ℂ) (hπ : ∀ i, π (gen a i) = b i) (D r : ℕ)
    (XA OA : genAlg a) (hX0 : XA ≠ 0) (hX : XA ∈ markedSpace a D) (hOsa : IsSelfAdjoint OA)
    (hO : OA ∈ markedSpace a r) (hd : ((2 * D + r : ℕ) : ℕ∞) < relDist a π) :
    π XA ≠ 0 ∧
      targetExpectation π (π OA) XA =
        normalizedTrace (star (XA : Matrix nA nA ℂ) * (OA : Matrix nA nA ℂ) * (XA : Matrix nA nA ℂ)) /
          normalizedTrace (star (XA : Matrix nA nA ℂ) * (XA : Matrix nA nA ℂ)) ∧
      ∀ (R : ℕ) (F : Fin R → genAlg a), (∀ j, F j ∈ markedSpace a D) →
        targetGram π F = sourceGram F ∧ targetObjective π (π OA) F = sourceObjective OA F := by
  have hDD : D + D ≤ 2 * D + r := by omega
  have hDrD : D + r + D ≤ 2 * D + r := by omega
  have hlt : (((2 * D + r : ℕ)) : ℕ∞) < relDist a π := hd
  have hXX : normalizedTrace (π (star XA * XA)) =
      normalizedTrace ((star XA * XA : genAlg a) : Matrix nA nA ℂ) :=
    trace_eq a π (mono' a hDD (mul_mem' a (star_mem' a hX) hX)) hlt
  have hXOX : normalizedTrace (π (star XA * OA * XA)) =
      normalizedTrace ((star XA * OA * XA : genAlg a) : Matrix nA nA ℂ) :=
    trace_eq a π (mono' a hDrD (mul_mem' a (mul_mem' a (star_mem' a hX) hO) hX)) hlt
  have hpos : normalizedTrace (star (XA : Matrix nA nA ℂ) * (XA : Matrix nA nA ℂ)) ≠ 0 := by
    have hXm : (XA : Matrix nA nA ℂ) ≠ 0 := by
      intro h
      apply hX0
      exact Subtype.ext h
    have htr : (star (XA : Matrix nA nA ℂ) * (XA : Matrix nA nA ℂ)).trace ≠ 0 := by
      open scoped ComplexOrder in
      rw [Matrix.star_eq_conjTranspose, Ne, Matrix.trace_conjTranspose_mul_self_eq_zero_iff]
      exact hXm
    have hne : Nonempty nA := by
      by_contra hne
      rw [not_nonempty_iff] at hne
      apply hXm
      ext i
      exact (IsEmpty.false i).elim
    have hcard : (Fintype.card nA : ℂ) ≠ 0 := by
      exact_mod_cast Fintype.card_ne_zero
    unfold normalizedTrace
    exact div_ne_zero htr hcard
  refine ⟨?_, ?_, ?_⟩
  · intro h0
    apply hpos
    have h := hXX
    rw [map_mul, map_star, h0, star_zero, zero_mul, normalizedTrace_zero] at h
    rw [h]
    rfl
  · unfold targetExpectation
    have e1 : star (π XA) * π OA * π XA = π (star XA * OA * XA) := by
      simp [map_mul, map_star]
    have e2 : star (π XA) * π XA = π (star XA * XA) := by
      simp [map_mul, map_star]
    rw [e1, e2, hXOX, hXX]
    rfl
  · intro R F hF
    constructor
    · ext i j
      simp only [targetGram, sourceGram, Matrix.of_apply]
      have hm : star (F i) * F j ∈ markedSpace a (2 * D + r) :=
        mono' a hDD (mul_mem' a (star_mem' a (hF i)) (hF j))
      have h := trace_eq a π hm hlt
      have e : star (π (F i)) * π (F j) = π (star (F i) * F j) := by
        simp [map_mul, map_star]
      rw [e, h]
      rfl
    · ext i j
      simp only [targetObjective, sourceObjective, Matrix.of_apply]
      have hm : star (F i) * OA * F j ∈ markedSpace a (2 * D + r) :=
        mono' a hDrD (mul_mem' a (mul_mem' a (star_mem' a (hF i)) hO) (hF j))
      have h := trace_eq a π hm hlt
      have e : star (π (F i)) * π OA * π (F j) = π (star (F i) * OA * F j) := by
        simp [map_mul, map_star]
      rw [e, h]
      rfl
