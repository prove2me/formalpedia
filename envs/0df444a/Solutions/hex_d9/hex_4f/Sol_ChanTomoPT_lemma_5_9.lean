-- Prove2me | solution 1 for ChanTomoPT.lemma_5_9
-- status  : ACCEPTED   (prove)
-- author  : @wurtle
-- created : 2026-12-18T12:49:38.271046+00:00
-- url     : https://prove2.me/submissions/fd4cbe63-794a-4e95-9c02-c755efd4439c

import Mathlib
import Definitions.hex_e4.hex_b9.Def_ChanTomoPT_Sec52
import Definitions.hex_32.hex_28.Def_ChanTomoPT_HaarPair
import Theorems.hex_c2.hex_a8.Thm_BenyOreshkov_AQEC_traceNorm_dual

open Matrix MeasureTheory
open scoped ComplexOrder

namespace L59
open ChanTomoPT

lemma tAO_entry (d1 d2 r : ℕ) (ε : ℝ)
    (U : Matrix (Fin (r - eta52 d1 r)) (Fin (r - eta52 d1 r)) ℂ)
    (b : Fin d2) (a : Fin d1) (b' : Fin d2) (a' : Fin d1) :
    trAncOuter (W0_52 d1 d2 r ε) (UDelta52 d1 d2 r U) (b, a) (b', a') =
      if h : (b : ℕ) = 0 ∧ (b' : ℕ) = d2 - 1 ∧ (a : ℕ) < r - eta52 d1 r ∧
          (a' : ℕ) < r - eta52 d1 r then
        (Real.sqrt (1 - ε ^ 2) : ℂ) * star (U ⟨a, h.2.2.1⟩ ⟨a', h.2.2.2⟩) else 0 := by
  simp only [trAncOuter, Matrix.of_apply, W0_52, UDelta52]
  by_cases h : (b : ℕ) = 0 ∧ (b' : ℕ) = d2 - 1 ∧ (a : ℕ) < r - eta52 d1 r ∧
      (a' : ℕ) < r - eta52 d1 r
  · rw [dif_pos h]
    have har : (a : ℕ) < r := lt_of_lt_of_le h.2.2.1 (Nat.sub_le _ _)
    rw [Fintype.sum_eq_single ⟨a, har⟩]
    · have h1 : (b : ℕ) = 0 ∧ ((⟨a, har⟩ : Fin r) : ℕ) = a ∧ (a : ℕ) < r - eta52 d1 r :=
        ⟨h.1, rfl, h.2.2.1⟩
      have h2 : (b' : ℕ) = d2 - 1 ∧ ((⟨a, har⟩ : Fin r) : ℕ) < r - eta52 d1 r ∧
          (a' : ℕ) < r - eta52 d1 r := ⟨h.2.1, h.2.2.1, h.2.2.2⟩
      rw [if_pos h1, dif_pos h2]
    · intro c hc
      have hca : ¬ ((c : ℕ) = a) := fun e => hc (Fin.ext e)
      have h1 : ¬ ((b : ℕ) = 0 ∧ (c : ℕ) = a ∧ (a : ℕ) < r - eta52 d1 r) :=
        fun e => hca e.2.1
      rw [if_neg h1, zero_mul]
  · rw [dif_neg h]
    apply Finset.sum_eq_zero
    intro c _
    by_cases h1 : (b : ℕ) = 0 ∧ (c : ℕ) = a ∧ (a : ℕ) < r - eta52 d1 r
    · rw [if_pos h1]
      have h2 : ¬ ((b' : ℕ) = d2 - 1 ∧ (c : ℕ) < r - eta52 d1 r ∧ (a' : ℕ) < r - eta52 d1 r) := by
        rintro ⟨e1, _, e3⟩
        exact h ⟨h1.1, e1, h1.2.2, e3⟩
      rw [dif_neg h2]
      simp
    · rw [if_neg h1, zero_mul]

/-- embedding `Fin m → Fin d1`, `m = r − η` -/
def ιm (d1 r : ℕ) (hm : r - eta52 d1 r ≤ d1) (i : Fin (r - eta52 d1 r)) : Fin d1 :=
  ⟨i, lt_of_lt_of_le i.2 hm⟩

def Jm (d1 d2 r : ℕ) (hm : r - eta52 d1 r ≤ d1) (hd2 : 0 < d2) :
    Matrix (Fin d2 × Fin d1) (Fin (r - eta52 d1 r)) ℂ :=
  Matrix.of fun p i => if p = (⟨0, hd2⟩, ιm d1 r hm i) then 1 else 0

def Km (d1 d2 r : ℕ) (hm : r - eta52 d1 r ≤ d1) (hd2 : 0 < d2) :
    Matrix (Fin d2 × Fin d1) (Fin (r - eta52 d1 r)) ℂ :=
  Matrix.of fun p i => if p = (⟨d2 - 1, by omega⟩, ιm d1 r hm i) then 1 else 0

noncomputable def Ym (d1 r : ℕ) (ε : ℝ)
    (Ux Uy : Matrix (Fin (r - eta52 d1 r)) (Fin (r - eta52 d1 r)) ℂ) :
    Matrix (Fin (r - eta52 d1 r)) (Fin (r - eta52 d1 r)) ℂ :=
  Matrix.of fun i j => ((1 / ((r - eta52 d1 r : ℕ) : ℝ) : ℝ) : ℂ) *
    ((Real.sqrt (1 - ε ^ 2) : ℂ) * (star (Ux i j) - star (Uy i j)))

lemma JYK_entry (d1 d2 r : ℕ) (hm : r - eta52 d1 r ≤ d1) (hd2 : 0 < d2)
    (Y : Matrix (Fin (r - eta52 d1 r)) (Fin (r - eta52 d1 r)) ℂ)
    (b : Fin d2) (a : Fin d1) (b' : Fin d2) (a' : Fin d1) :
    (Jm d1 d2 r hm hd2 * Y * (Km d1 d2 r hm hd2)ᴴ) (b, a) (b', a') =
      if h : (b : ℕ) = 0 ∧ (b' : ℕ) = d2 - 1 ∧ (a : ℕ) < r - eta52 d1 r ∧
          (a' : ℕ) < r - eta52 d1 r then
        Y ⟨a, h.2.2.1⟩ ⟨a', h.2.2.2⟩ else 0 := by
  simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Jm, Km, Matrix.of_apply]
  by_cases h : (b : ℕ) = 0 ∧ (b' : ℕ) = d2 - 1 ∧ (a : ℕ) < r - eta52 d1 r ∧
      (a' : ℕ) < r - eta52 d1 r
  · rw [dif_pos h]
    rw [Fintype.sum_eq_single (⟨a', h.2.2.2⟩ : Fin (r - eta52 d1 r))]
    · rw [Fintype.sum_eq_single (⟨a, h.2.2.1⟩ : Fin (r - eta52 d1 r))]
      · have e1 : ((b, a) : Fin d2 × Fin d1) = (⟨0, hd2⟩, ιm d1 r hm ⟨a, h.2.2.1⟩) := by
          ext
          · simp [h.1]
          · simp [ιm]
        have e2 : ((b', a') : Fin d2 × Fin d1) = (⟨d2 - 1, by omega⟩, ιm d1 r hm ⟨a', h.2.2.2⟩) := by
          ext
          · simp [h.2.1]
          · simp [ιm]
        rw [if_pos e1, if_pos e2]
        simp
      · intro i hi
        have hne : ¬ (((b, a) : Fin d2 × Fin d1) = (⟨0, hd2⟩, ιm d1 r hm i)) := by
          intro e
          apply hi
          have := congrArg (fun x => (x.2 : ℕ)) e
          simp only [ιm] at this
          exact Fin.ext this.symm
        rw [if_neg hne, zero_mul]
    · intro j hj
      have hne : ¬ (((b', a') : Fin d2 × Fin d1) = (⟨d2 - 1, by omega⟩, ιm d1 r hm j)) := by
        intro e
        apply hj
        have := congrArg (fun x => (x.2 : ℕ)) e
        simp only [ιm] at this
        exact Fin.ext this.symm
      rw [if_neg hne]
      simp
  · rw [dif_neg h]
    apply Finset.sum_eq_zero
    intro j _
    by_cases hq : ((b', a') : Fin d2 × Fin d1) = (⟨d2 - 1, by omega⟩, ιm d1 r hm j)
    · rw [Finset.sum_mul]
      apply Finset.sum_eq_zero
      intro i _
      by_cases hp : ((b, a) : Fin d2 × Fin d1) = (⟨0, hd2⟩, ιm d1 r hm i)
      · exfalso
        apply h
        have p1 := congrArg (fun x => (x.1 : ℕ)) hp
        have p2 := congrArg (fun x => (x.2 : ℕ)) hp
        have q1 := congrArg (fun x => (x.1 : ℕ)) hq
        have q2 := congrArg (fun x => (x.2 : ℕ)) hq
        simp only [ιm] at p1 p2 q1 q2
        refine ⟨p1, q1, ?_, ?_⟩
        · rw [p2]; exact i.2
        · rw [q2]; exact j.2
      · rw [if_neg hp]
        simp
    · rw [if_neg hq]
      simp

lemma F59_eq (d1 d2 r : ℕ) (hm : r - eta52 d1 r ≤ d1) (hd2 : 0 < d2) (ε : ℝ)
    (Ux Uy : Matrix (Fin (r - eta52 d1 r)) (Fin (r - eta52 d1 r)) ℂ) :
    F59 d1 d2 r ε Ux Uy = Jm d1 d2 r hm hd2 * Ym d1 r ε Ux Uy * (Km d1 d2 r hm hd2)ᴴ := by
  ext ⟨b, a⟩ ⟨b', a'⟩
  rw [JYK_entry]
  simp only [F59, trAncDiff, Matrix.smul_apply, Matrix.sub_apply, smul_eq_mul, tAO_entry]
  by_cases h : (b : ℕ) = 0 ∧ (b' : ℕ) = d2 - 1 ∧ (a : ℕ) < r - eta52 d1 r ∧
      (a' : ℕ) < r - eta52 d1 r
  · rw [dif_pos h, dif_pos h, dif_pos h]
    simp only [Ym, Matrix.of_apply]
    ring
  · rw [dif_neg h, dif_neg h, dif_neg h]
    simp

lemma ιm_inj (d1 r : ℕ) (hm : r - eta52 d1 r ≤ d1) : Function.Injective (ιm d1 r hm) := by
  intro i j h
  apply Fin.ext
  have := congrArg (fun x : Fin d1 => (x : ℕ)) h
  simpa [ιm] using this

lemma JhJ (d1 d2 r : ℕ) (hm : r - eta52 d1 r ≤ d1) (hd2 : 0 < d2) :
    (Jm d1 d2 r hm hd2)ᴴ * Jm d1 d2 r hm hd2 = 1 := by
  ext i i'
  simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Jm, Matrix.of_apply, Matrix.one_apply]
  rw [Fintype.sum_eq_single ((⟨0, hd2⟩, ιm d1 r hm i) : Fin d2 × Fin d1)]
  · by_cases hii : i = i'
    · subst hii; simp
    · have hne : ¬ (((⟨0, hd2⟩, ιm d1 r hm i) : Fin d2 × Fin d1) = (⟨0, hd2⟩, ιm d1 r hm i')) := by
        intro e
        apply hii
        apply ιm_inj d1 r hm
        exact congrArg Prod.snd e
      simp [hne, hii]
  · intro p hp
    simp [hp]

lemma KhK (d1 d2 r : ℕ) (hm : r - eta52 d1 r ≤ d1) (hd2 : 0 < d2) :
    (Km d1 d2 r hm hd2)ᴴ * Km d1 d2 r hm hd2 = 1 := by
  ext i i'
  simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Km, Matrix.of_apply, Matrix.one_apply]
  rw [Fintype.sum_eq_single ((⟨d2 - 1, by omega⟩, ιm d1 r hm i) : Fin d2 × Fin d1)]
  · by_cases hii : i = i'
    · subst hii; simp
    · have hne : ¬ (((⟨d2 - 1, by omega⟩, ιm d1 r hm i) : Fin d2 × Fin d1) =
          (⟨d2 - 1, by omega⟩, ιm d1 r hm i')) := by
        intro e
        apply hii
        apply ιm_inj d1 r hm
        exact congrArg Prod.snd e
      simp [hne, hii]
  · intro p hp
    simp [hp]

lemma trace_conj_iso {n k : Type} [Fintype n] [Fintype k] [DecidableEq k]
    (K : Matrix n k ℂ) (hK : Kᴴ * K = 1) (X : Matrix k k ℂ) :
    (K * X * Kᴴ).trace = X.trace := by
  rw [Matrix.mul_assoc, Matrix.trace_mul_comm, Matrix.mul_assoc, hK, Matrix.mul_one]

lemma FhF (d1 d2 r : ℕ) (hm : r - eta52 d1 r ≤ d1) (hd2 : 0 < d2)
    (Y : Matrix (Fin (r - eta52 d1 r)) (Fin (r - eta52 d1 r)) ℂ) :
    (Jm d1 d2 r hm hd2 * Y * (Km d1 d2 r hm hd2)ᴴ)ᴴ * (Jm d1 d2 r hm hd2 * Y * (Km d1 d2 r hm hd2)ᴴ) =
      Km d1 d2 r hm hd2 * (Yᴴ * Y) * (Km d1 d2 r hm hd2)ᴴ := by
  simp only [Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose]
  calc Km d1 d2 r hm hd2 * (Yᴴ * (Jm d1 d2 r hm hd2)ᴴ) * (Jm d1 d2 r hm hd2 * Y * (Km d1 d2 r hm hd2)ᴴ)
      = Km d1 d2 r hm hd2 * Yᴴ * ((Jm d1 d2 r hm hd2)ᴴ * Jm d1 d2 r hm hd2) * Y *
          (Km d1 d2 r hm hd2)ᴴ := by simp only [Matrix.mul_assoc]
    _ = _ := by rw [JhJ, Matrix.mul_one]; simp only [Matrix.mul_assoc]

lemma trSq_eq (d1 d2 r : ℕ) (hm : r - eta52 d1 r ≤ d1) (hd2 : 0 < d2)
    (Y : Matrix (Fin (r - eta52 d1 r)) (Fin (r - eta52 d1 r)) ℂ) :
    trAbsSq (Jm d1 d2 r hm hd2 * Y * (Km d1 d2 r hm hd2)ᴴ) = (Yᴴ * Y).trace.re := by
  unfold trAbsSq
  rw [FhF, trace_conj_iso _ (KhK d1 d2 r hm hd2)]

lemma trFourth_eq (d1 d2 r : ℕ) (hm : r - eta52 d1 r ≤ d1) (hd2 : 0 < d2)
    (Y : Matrix (Fin (r - eta52 d1 r)) (Fin (r - eta52 d1 r)) ℂ) :
    trAbsFourth (Jm d1 d2 r hm hd2 * Y * (Km d1 d2 r hm hd2)ᴴ) =
      ((Yᴴ * Y) * (Yᴴ * Y)).trace.re := by
  unfold trAbsFourth
  rw [FhF]
  have : Km d1 d2 r hm hd2 * (Yᴴ * Y) * (Km d1 d2 r hm hd2)ᴴ *
      (Km d1 d2 r hm hd2 * (Yᴴ * Y) * (Km d1 d2 r hm hd2)ᴴ) =
      Km d1 d2 r hm hd2 * ((Yᴴ * Y) * (Yᴴ * Y)) * (Km d1 d2 r hm hd2)ᴴ := by
    calc Km d1 d2 r hm hd2 * (Yᴴ * Y) * (Km d1 d2 r hm hd2)ᴴ *
          (Km d1 d2 r hm hd2 * (Yᴴ * Y) * (Km d1 d2 r hm hd2)ᴴ)
        = Km d1 d2 r hm hd2 * (Yᴴ * Y) * ((Km d1 d2 r hm hd2)ᴴ * Km d1 d2 r hm hd2) *
            (Yᴴ * Y) * (Km d1 d2 r hm hd2)ᴴ := by simp only [Matrix.mul_assoc]
      _ = _ := by rw [KhK, Matrix.mul_one]; simp only [Matrix.mul_assoc]
  rw [this, trace_conj_iso _ (KhK d1 d2 r hm hd2)]

lemma tn_sub_le {n : Type} [Fintype n] [DecidableEq n] (A B : Matrix n n ℂ) :
    WildeQIT.traceNorm A ≤ WildeQIT.traceNorm B + WildeQIT.traceNorm (A - B) := by
  obtain ⟨⟨⟨U, hU, ht⟩, -⟩, -⟩ := BenyOreshkov.AQEC.traceNorm_dual A
  have hB := (BenyOreshkov.AQEC.traceNorm_dual B).1.2 ⟨U, hU, rfl⟩
  have hAB := (BenyOreshkov.AQEC.traceNorm_dual (A - B)).1.2 ⟨U, hU, rfl⟩
  rw [ht]
  calc ‖(A * U).trace‖ = ‖(B * U).trace + ((A - B) * U).trace‖ := by
        rw [← Matrix.trace_add, ← Matrix.add_mul]
        congr 3
        abel
    _ ≤ ‖(B * U).trace‖ + ‖((A - B) * U).trace‖ := norm_add_le _ _
    _ ≤ _ := add_le_add hB hAB

lemma row_norm {n : Type} [Fintype n] [DecidableEq n] (U : Matrix n n ℂ)
    (hU : U ∈ Matrix.unitaryGroup n ℂ) (x : n) : ∑ p, ‖U x p‖ ^ 2 = 1 := by
  have h := congrFun (congrFun (Matrix.mem_unitaryGroup_iff.mp hU) x) x
  simp only [Matrix.mul_apply, Matrix.star_apply, Matrix.one_apply_eq] at h
  have h2 := congrArg Complex.re h
  rw [Complex.re_sum] at h2
  simp only [Complex.one_re] at h2
  rw [← h2]
  refine Finset.sum_congr rfl (fun p _ => ?_)
  rw [Complex.star_def, Complex.mul_conj, Complex.ofReal_re, Complex.normSq_eq_norm_sq]

lemma tn_JZK (d1 d2 r : ℕ) (hm : r - eta52 d1 r ≤ d1) (hd2 : 0 < d2)
    (Z : Matrix (Fin (r - eta52 d1 r)) (Fin (r - eta52 d1 r)) ℂ) :
    WildeQIT.traceNorm (Jm d1 d2 r hm hd2 * Z * (Km d1 d2 r hm hd2)ᴴ) ≤
      Real.sqrt ((r - eta52 d1 r : ℕ) : ℝ) * frobNorm Z := by
  obtain ⟨⟨⟨U, hU, ht⟩, -⟩, -⟩ :=
    BenyOreshkov.AQEC.traceNorm_dual (Jm d1 d2 r hm hd2 * Z * (Km d1 d2 r hm hd2)ᴴ)
  rw [ht]
  set J := Jm d1 d2 r hm hd2 with hJ
  set K := Km d1 d2 r hm hd2 with hK
  set M := Kᴴ * U * J with hMdef
  have htr : ((J * Z * Kᴴ) * U).trace = (Z * M).trace := by
    rw [hMdef, show J * Z * Kᴴ * U = J * (Z * Kᴴ * U) by simp only [Matrix.mul_assoc],
      Matrix.trace_mul_comm, show Z * Kᴴ * U * J = Z * (Kᴴ * U * J) by simp only [Matrix.mul_assoc]]
  rw [htr]
  have hMe : ∀ j i, M j i = U (⟨d2 - 1, by omega⟩, ιm d1 r hm j) (⟨0, hd2⟩, ιm d1 r hm i) := by
    intro j i
    simp only [hMdef, hK, hJ, Matrix.mul_apply, Matrix.conjTranspose_apply, Km, Jm, Matrix.of_apply]
    rw [Fintype.sum_eq_single ((⟨0, hd2⟩, ιm d1 r hm i) : Fin d2 × Fin d1)]
    · rw [Fintype.sum_eq_single ((⟨d2 - 1, by omega⟩, ιm d1 r hm j) : Fin d2 × Fin d1)]
      · simp
      · intro q hq
        simp [hq]
    · intro q hq
      simp [hq]
  have h1 : ‖(Z * M).trace‖ ≤ ∑ i, ∑ j, ‖Z i j‖ * ‖M j i‖ := by
    simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply]
    refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun i _ => (norm_sum_le _ _).trans
      (le_of_eq ?_))
    simp only [norm_mul]
  have h2 : ∑ i, ∑ j, ‖Z i j‖ * ‖M j i‖ ≤
      Real.sqrt (∑ i, ∑ j, ‖Z i j‖ ^ 2) * Real.sqrt (∑ i, ∑ j, ‖M j i‖ ^ 2) := by
    rw [← Fintype.sum_prod_type' (fun i j => ‖Z i j‖ * ‖M j i‖),
      ← Fintype.sum_prod_type' (fun i j => ‖Z i j‖ ^ 2),
      ← Fintype.sum_prod_type' (fun i j => ‖M j i‖ ^ 2)]
    exact Real.sum_mul_le_sqrt_mul_sqrt _
      (fun x : Fin (r - eta52 d1 r) × Fin (r - eta52 d1 r) => ‖Z x.1 x.2‖)
      (fun x : Fin (r - eta52 d1 r) × Fin (r - eta52 d1 r) => ‖M x.2 x.1‖)
  have h3 : ∑ i, ∑ j, ‖M j i‖ ^ 2 ≤ ((r - eta52 d1 r : ℕ) : ℝ) := by
    rw [Finset.sum_comm]
    have hrow : ∀ j : Fin (r - eta52 d1 r), ∑ i, ‖M j i‖ ^ 2 ≤ 1 := by
      intro j
      rw [← row_norm (U : Matrix (Fin d2 × Fin d1) (Fin d2 × Fin d1) ℂ) hU
        (⟨d2 - 1, by omega⟩, ιm d1 r hm j)]
      simp only [hMe]
      have hinj : Function.Injective (fun i : Fin (r - eta52 d1 r) =>
          ((⟨0, hd2⟩, ιm d1 r hm i) : Fin d2 × Fin d1)) := by
        intro i i' h
        exact ιm_inj d1 r hm (congrArg Prod.snd h)
      rw [← Finset.sum_image (f := fun p => ‖U (⟨d2 - 1, by omega⟩, ιm d1 r hm j) p‖ ^ 2)
        (fun i _ i' _ h => hinj h)]
      exact Finset.sum_le_univ_sum_of_nonneg (fun p => by positivity)
    calc ∑ j, ∑ i, ‖M j i‖ ^ 2 ≤ ∑ _j : Fin (r - eta52 d1 r), (1 : ℝ) :=
          Finset.sum_le_sum (fun j _ => hrow j)
      _ = _ := by simp
  calc ‖(Z * M).trace‖ ≤ _ := h1
    _ ≤ _ := h2
    _ ≤ Real.sqrt (∑ i, ∑ j, ‖Z i j‖ ^ 2) * Real.sqrt ((r - eta52 d1 r : ℕ) : ℝ) :=
        mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt h3) (Real.sqrt_nonneg _)
    _ = _ := by unfold frobNorm; ring

lemma frob_sub_comm {n k : Type} [Fintype n] [Fintype k] (A B : Matrix n k ℂ) :
    frobNorm (A - B) = frobNorm (B - A) := by
  unfold frobNorm
  congr 1
  refine Finset.sum_congr rfl (fun i _ => Finset.sum_congr rfl (fun j _ => ?_))
  simp only [Matrix.sub_apply, norm_sub_rev]

lemma frob_Y (d1 r : ℕ) (ε : ℝ) (hε : ε ^ 2 ≤ 1)
    (Ux Uy Ux' Uy' : Matrix (Fin (r - eta52 d1 r)) (Fin (r - eta52 d1 r)) ℂ) :
    frobNorm (Ym d1 r ε Ux Uy - Ym d1 r ε Ux' Uy') ≤
      (1 / ((r - eta52 d1 r : ℕ) : ℝ)) * Real.sqrt (1 - ε ^ 2) * Real.sqrt 2 *
        Real.sqrt (frobNorm (Ux - Ux') ^ 2 + frobNorm (Uy - Uy') ^ 2) := by
  set c : ℝ := 1 / ((r - eta52 d1 r : ℕ) : ℝ) with hc
  set s : ℝ := Real.sqrt (1 - ε ^ 2) with hs
  have hc0 : 0 ≤ c := by rw [hc]; positivity
  have hs0 : 0 ≤ s := Real.sqrt_nonneg _
  have he : ∀ i j, ‖(Ym d1 r ε Ux Uy - Ym d1 r ε Ux' Uy') i j‖ ^ 2 ≤
      (c * s) ^ 2 * (2 * (‖(Ux - Ux') i j‖ ^ 2 + ‖(Uy - Uy') i j‖ ^ 2)) := by
    intro i j
    have hent : (Ym d1 r ε Ux Uy - Ym d1 r ε Ux' Uy') i j =
        ((c * s : ℝ) : ℂ) * (star ((Ux - Ux') i j) - star ((Uy - Uy') i j)) := by
      simp only [Ym, Matrix.sub_apply, Matrix.of_apply, star_sub, hc, hs]
      push_cast
      ring
    rw [hent, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (mul_nonneg hc0 hs0)]
    have ht : ‖star ((Ux - Ux') i j) - star ((Uy - Uy') i j)‖ ≤
        ‖(Ux - Ux') i j‖ + ‖(Uy - Uy') i j‖ := by
      refine (norm_sub_le _ _).trans (le_of_eq ?_)
      rw [norm_star, norm_star]
    have ha := norm_nonneg ((Ux - Ux') i j)
    have hb := norm_nonneg ((Uy - Uy') i j)
    have hn := norm_nonneg (star ((Ux - Ux') i j) - star ((Uy - Uy') i j))
    have hcs : 0 ≤ c * s := mul_nonneg hc0 hs0
    calc (c * s * ‖star ((Ux - Ux') i j) - star ((Uy - Uy') i j)‖) ^ 2
        ≤ (c * s * (‖(Ux - Ux') i j‖ + ‖(Uy - Uy') i j‖)) ^ 2 := by
          apply pow_le_pow_left₀ (by positivity)
          exact mul_le_mul_of_nonneg_left ht hcs
      _ ≤ _ := by nlinarith [sq_nonneg (‖(Ux - Ux') i j‖ - ‖(Uy - Uy') i j‖), sq_nonneg (c * s)]
  have hsum : ∑ i, ∑ j, ‖(Ym d1 r ε Ux Uy - Ym d1 r ε Ux' Uy') i j‖ ^ 2 ≤
      (c * s) ^ 2 * (2 * (frobNorm (Ux - Ux') ^ 2 + frobNorm (Uy - Uy') ^ 2)) := by
    have h1 : frobNorm (Ux - Ux') ^ 2 = ∑ i, ∑ j, ‖(Ux - Ux') i j‖ ^ 2 := by
      unfold frobNorm; rw [Real.sq_sqrt (by positivity)]
    have h2 : frobNorm (Uy - Uy') ^ 2 = ∑ i, ∑ j, ‖(Uy - Uy') i j‖ ^ 2 := by
      unfold frobNorm; rw [Real.sq_sqrt (by positivity)]
    rw [h1, h2]
    calc ∑ i, ∑ j, ‖(Ym d1 r ε Ux Uy - Ym d1 r ε Ux' Uy') i j‖ ^ 2
        ≤ ∑ i, ∑ j, (c * s) ^ 2 * (2 * (‖(Ux - Ux') i j‖ ^ 2 + ‖(Uy - Uy') i j‖ ^ 2)) :=
          Finset.sum_le_sum (fun i _ => Finset.sum_le_sum (fun j _ => he i j))
      _ = _ := by
          simp only [← Finset.mul_sum, Finset.sum_add_distrib]
  unfold frobNorm at *
  calc Real.sqrt (∑ i, ∑ j, ‖(Ym d1 r ε Ux Uy - Ym d1 r ε Ux' Uy') i j‖ ^ 2)
      ≤ Real.sqrt ((c * s) ^ 2 * (2 * (Real.sqrt (∑ i, ∑ j, ‖(Ux - Ux') i j‖ ^ 2) ^ 2 +
          Real.sqrt (∑ i, ∑ j, ‖(Uy - Uy') i j‖ ^ 2) ^ 2))) := Real.sqrt_le_sqrt hsum
    _ = _ := by
        rw [Real.sqrt_mul (by positivity), Real.sqrt_sq (mul_nonneg hc0 hs0),
          Real.sqrt_mul (by norm_num)]
        ring

lemma re_trace_CC_nonneg {n k : Type} [Fintype n] [Fintype k] (C : Matrix n k ℂ) :
    0 ≤ (Cᴴ * C).trace.re := by
  simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, Matrix.conjTranspose_apply,
    Complex.re_sum]
  refine Finset.sum_nonneg (fun j _ => Finset.sum_nonneg (fun i _ => ?_))
  rw [Complex.star_def, mul_comm, Complex.mul_conj, Complex.ofReal_re]
  exact Complex.normSq_nonneg _

lemma unitary_quartic {m : Type} [Fintype m] [DecidableEq m] (A B : Matrix m m ℂ)
    (hA : Aᴴ * A = 1) (hB : Bᴴ * B = 1) :
    (((A - B)ᴴ * (A - B)) * ((A - B)ᴴ * (A - B))).trace.re ≤ 16 * Fintype.card m := by
  set P := (A - B)ᴴ * (A - B) with hP
  set Q := (A + B)ᴴ * (A + B) with hQ
  have e1 : P = Aᴴ * A + Bᴴ * B - (Aᴴ * B + Bᴴ * A) := by
    rw [hP, Matrix.conjTranspose_sub]; noncomm_ring
  have e2 : Q = Aᴴ * A + Bᴴ * B + (Aᴴ * B + Bᴴ * A) := by
    rw [hQ, Matrix.conjTranspose_add]; noncomm_ring
  have hPQ : P + Q = (4 : ℂ) • (1 : Matrix m m ℂ) := by
    rw [e1, e2, hA, hB]
    rw [show (4 : ℂ) • (1 : Matrix m m ℂ) = 1 + 1 + 1 + 1 by
      rw [show (4 : ℂ) = 1 + 1 + 1 + 1 by norm_num, add_smul, add_smul, add_smul, one_smul]]
    abel
  have hPP : P * P = (4 : ℂ) • P - P * Q := by
    have : Q = (4 : ℂ) • (1 : Matrix m m ℂ) - P := by rw [← hPQ]; abel
    rw [this, Matrix.mul_sub, Matrix.mul_smul, Matrix.mul_one]
    abel
  have hPQtr : 0 ≤ (P * Q).trace.re := by
    have : (P * Q).trace = (((A - B) * (A + B)ᴴ)ᴴ * ((A - B) * (A + B)ᴴ)).trace := by
      rw [hP, hQ, Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose]
      rw [show (A - B)ᴴ * (A - B) * ((A + B)ᴴ * (A + B)) =
          ((A - B)ᴴ * (A - B) * (A + B)ᴴ) * (A + B) by simp only [Matrix.mul_assoc]]
      rw [Matrix.trace_mul_comm]
      simp only [Matrix.mul_assoc]
    rw [this]
    exact re_trace_CC_nonneg _
  have hQtr : 0 ≤ Q.trace.re := by rw [hQ]; exact re_trace_CC_nonneg _
  have hPtr : P.trace.re ≤ 4 * Fintype.card m := by
    have : P = (4 : ℂ) • (1 : Matrix m m ℂ) - Q := by rw [← hPQ]; abel
    rw [this, Matrix.trace_sub, Matrix.trace_smul, Matrix.trace_one]
    simp only [Complex.sub_re, smul_eq_mul, Complex.mul_re, Complex.natCast_re,
      Complex.natCast_im]
    norm_num
    linarith
  rw [hPP, Matrix.trace_sub, Matrix.trace_smul, Complex.sub_re]
  simp only [smul_eq_mul, Complex.mul_re]
  norm_num
  nlinarith

lemma Ym_eq (d1 r : ℕ) (ε : ℝ)
    (Ux Uy : Matrix (Fin (r - eta52 d1 r)) (Fin (r - eta52 d1 r)) ℂ) :
    Ym d1 r ε Ux Uy = (((1 / ((r - eta52 d1 r : ℕ) : ℝ)) * Real.sqrt (1 - ε ^ 2) : ℝ) : ℂ) •
      (Ux.map star - Uy.map star) := by
  ext i j
  simp only [Ym, Matrix.of_apply, Matrix.smul_apply, Matrix.sub_apply, Matrix.map_apply,
    smul_eq_mul]
  push_cast
  ring

lemma map_star_unitary {n : Type} [Fintype n] [DecidableEq n] (U : Matrix n n ℂ)
    (hU : Uᴴ * U = 1) : (U.map star)ᴴ * (U.map star) = 1 := by
  ext i k
  have h := congrFun (congrFun hU i) k
  simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.map_apply, star_star] at h ⊢
  have h2 := congrArg star h
  rw [star_sum] at h2
  simp only [star_mul', star_star] at h2
  rw [h2]
  by_cases hik : i = k
  · subst hik; simp
  · simp [Matrix.one_apply, hik]

lemma unit_hU {n : Type} [Fintype n] [DecidableEq n] (U : Matrix.unitaryGroup n ℂ) :
    (U : Matrix n n ℂ)ᴴ * (U : Matrix n n ℂ) = 1 := by
  rw [← Matrix.star_eq_conjTranspose]
  exact Matrix.mem_unitaryGroup_iff'.mp U.2

lemma smul_quad {n : Type} [Fintype n] (t : ℝ) (X : Matrix n n ℂ) :
    ((t : ℂ) • X)ᴴ * ((t : ℂ) • X) = ((t * t : ℝ) : ℂ) • (Xᴴ * X) := by
  rw [Matrix.conjTranspose_smul, Matrix.smul_mul, Matrix.mul_smul, smul_smul]
  congr 1
  rw [Complex.star_def, Complex.conj_ofReal]
  push_cast
  ring

lemma fourth_bound (d1 d2 r : ℕ) (hm : r - eta52 d1 r ≤ d1) (hd2 : 0 < d2) (ε : ℝ)
    (hε2 : ε ^ 2 ≤ 1) (hm1 : 1 ≤ r - eta52 d1 r)
    (Ux Uy : Matrix.unitaryGroup (Fin (r - eta52 d1 r)) ℂ) :
    trAbsFourth (F59 d1 d2 r ε Ux Uy) ≤ 64 / ((r - eta52 d1 r : ℕ) : ℝ) ^ 3 := by
  rw [F59_eq d1 d2 r hm hd2, trFourth_eq, Ym_eq, smul_quad]
  set t : ℝ := (1 / ((r - eta52 d1 r : ℕ) : ℝ)) * Real.sqrt (1 - ε ^ 2) with ht
  set X := (Ux : Matrix (Fin (r - eta52 d1 r)) (Fin (r - eta52 d1 r)) ℂ).map star -
    (Uy : Matrix (Fin (r - eta52 d1 r)) (Fin (r - eta52 d1 r)) ℂ).map star with hX
  have hq := unitary_quartic _ _ (map_star_unitary _ (unit_hU Ux)) (map_star_unitary _ (unit_hU Uy))
  rw [← hX] at hq
  rw [Matrix.smul_mul, Matrix.mul_smul, smul_smul, Matrix.trace_smul, smul_eq_mul]
  rw [show (((t * t : ℝ) : ℂ) * ((t * t : ℝ) : ℂ)) = (((t * t) * (t * t) : ℝ) : ℂ) by push_cast; ring]
  rw [Complex.re_ofReal_mul]
  simp only [Fintype.card_fin] at hq
  have hm0 : (1 : ℝ) ≤ ((r - eta52 d1 r : ℕ) : ℝ) := by exact_mod_cast hm1
  have hs0 : 0 ≤ Real.sqrt (1 - ε ^ 2) := Real.sqrt_nonneg _
  have hs1 : Real.sqrt (1 - ε ^ 2) ≤ 1 := by
    rw [Real.sqrt_le_one]; linarith [sq_nonneg ε]
  have ht0 : 0 ≤ t * t * (t * t) := by positivity
  have hmain : t * t * (t * t) * ((Xᴴ * X) * (Xᴴ * X)).trace.re ≤
      t * t * (t * t) * (16 * ((r - eta52 d1 r : ℕ) : ℝ)) :=
    mul_le_mul_of_nonneg_left hq ht0
  refine hmain.trans ?_
  set M : ℝ := ((r - eta52 d1 r : ℕ) : ℝ) with hM
  set sq : ℝ := Real.sqrt (1 - ε ^ 2) with hsq
  have hM0 : 0 < M := by linarith
  have ht' : t = sq / M := by rw [ht]; field_simp
  rw [ht']
  have h4 : sq ^ 4 ≤ 1 := by
    have := pow_le_pow_left₀ hs0 hs1 4
    simpa using this
  have hE : sq / M * (sq / M) * (sq / M * (sq / M)) * (16 * M) = 16 * sq ^ 4 / M ^ 3 := by
    rw [eq_div_iff (pow_ne_zero 3 hM0.ne')]
    first
    | (field_simp; ring)
    | field_simp
  rw [hE, div_le_div_iff₀ (by positivity) (by positivity)]
  nlinarith [pow_pos hM0 3]

lemma sq_formula (d1 d2 r : ℕ) (hm : r - eta52 d1 r ≤ d1) (hd2 : 0 < d2) (ε : ℝ)
    (Ux Uy : Matrix.unitaryGroup (Fin (r - eta52 d1 r)) ℂ) :
    trAbsSq (F59 d1 d2 r ε Ux Uy) =
      ((1 / ((r - eta52 d1 r : ℕ) : ℝ)) * Real.sqrt (1 - ε ^ 2)) ^ 2 *
        (2 * ((r - eta52 d1 r : ℕ) : ℝ)) -
      ((1 / ((r - eta52 d1 r : ℕ) : ℝ)) * Real.sqrt (1 - ε ^ 2)) ^ 2 * 2 *
        ∑ i, ∑ j, ((Ux : Matrix (Fin (r - eta52 d1 r)) (Fin (r - eta52 d1 r)) ℂ) j i *
          star ((Uy : Matrix (Fin (r - eta52 d1 r)) (Fin (r - eta52 d1 r)) ℂ) j i)).re := by
  rw [F59_eq d1 d2 r hm hd2, trSq_eq, Ym_eq, smul_quad, Matrix.trace_smul, smul_eq_mul,
    Complex.re_ofReal_mul]
  set t : ℝ := (1 / ((r - eta52 d1 r : ℕ) : ℝ)) * Real.sqrt (1 - ε ^ 2)
  set A := (Ux : Matrix (Fin (r - eta52 d1 r)) (Fin (r - eta52 d1 r)) ℂ).map star with hAdef
  set B := (Uy : Matrix (Fin (r - eta52 d1 r)) (Fin (r - eta52 d1 r)) ℂ).map star with hBdef
  have hA : Aᴴ * A = 1 := map_star_unitary _ (unit_hU Ux)
  have hB : Bᴴ * B = 1 := map_star_unitary _ (unit_hU Uy)
  have e1 : (A - B)ᴴ * (A - B) = Aᴴ * A + Bᴴ * B - (Aᴴ * B + Bᴴ * A) := by
    rw [Matrix.conjTranspose_sub]; noncomm_ring
  have hBA : (Bᴴ * A).trace = star ((Aᴴ * B).trace) := by
    rw [← Matrix.trace_conjTranspose, Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose]
  have hAB : (Aᴴ * B).trace = ∑ i, ∑ j,
      ((Ux : Matrix (Fin (r - eta52 d1 r)) (Fin (r - eta52 d1 r)) ℂ) j i *
        star ((Uy : Matrix (Fin (r - eta52 d1 r)) (Fin (r - eta52 d1 r)) ℂ) j i)) := by
    simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, Matrix.conjTranspose_apply, hAdef,
      hBdef, Matrix.map_apply, star_star]
  rw [e1, hA, hB, Matrix.trace_sub, Matrix.trace_add, Matrix.trace_add, Matrix.trace_one, hBA, hAB]
  simp only [Fintype.card_fin, Complex.sub_re, Complex.add_re, Complex.natCast_re]
  rw [Complex.star_def, Complex.conj_re, Complex.re_sum]
  simp only [Complex.re_sum]
  ring

lemma haar_mean_zero {n : Type} [Fintype n] [DecidableEq n] (j i : n) :
    ∫ U, (U : Matrix n n ℂ) j i ∂QAdvFew.PoQOracle.Supplement.haarU n = 0 := by
  have hmem : (-1 : Matrix n n ℂ) ∈ Matrix.unitaryGroup n ℂ := by
    rw [Matrix.mem_unitaryGroup_iff']; simp
  let g : Matrix.unitaryGroup n ℂ := ⟨-1, hmem⟩
  haveI : (QAdvFew.PoQOracle.Supplement.haarU n).IsMulLeftInvariant :=
    MeasureTheory.Measure.isMulLeftInvariant_haarMeasure _
  have h := integral_mul_left_eq_self (μ := QAdvFew.PoQOracle.Supplement.haarU n)
    (fun U : Matrix.unitaryGroup n ℂ => (U : Matrix n n ℂ) j i) g
  have h2 : ∀ U : Matrix.unitaryGroup n ℂ,
      ((g * U : Matrix.unitaryGroup n ℂ) : Matrix n n ℂ) j i = -((U : Matrix n n ℂ) j i) := by
    intro U
    show ((-1 : Matrix n n ℂ) * (U : Matrix n n ℂ)) j i = _
    simp
  simp only [h2, integral_neg] at h
  have h3 : (2 : ℂ) * ∫ U, (U : Matrix n n ℂ) j i ∂QAdvFew.PoQOracle.Supplement.haarU n = 0 := by
    linear_combination -h
  rcases mul_eq_zero.mp h3 with h4 | h4
  · norm_num at h4
  · exact h4

end L59

open L59 ChanTomoPT in
theorem solution (d1 d2 r : ℕ) (hd1 : 0 < d1) (hr : 0 < r) (hd2 : 2 ≤ d2) (hlo : d1 < r * d2)
    (hhi : r * d2 < d1 + r) (h55 : 2 * r ≤ d1 * d2) (ε : ℝ) (hε0 : 0 < ε) (hε1 : ε < 1 / 2) (hε : ε ≤ 1 / 160) :
    PairLipschitz (Real.sqrt (2 / ((r - eta52 d1 r : ℕ) : ℝ))) (fun Ux Uy : Matrix.unitaryGroup (Fin (r - eta52 d1 r)) ℂ =>
        WildeQIT.traceNorm (F59 d1 d2 r ε Ux Uy)) ∧
      1 / ((r - eta52 d1 r : ℕ) : ℝ) ≤ haarPairExp (fun Ux Uy : Matrix.unitaryGroup (Fin (r - eta52 d1 r)) ℂ => trAbsSq (F59 d1 d2 r ε Ux Uy)) ∧
      HaarPairIntegrable (fun Ux Uy : Matrix.unitaryGroup (Fin (r - eta52 d1 r)) ℂ => trAbsFourth (F59 d1 d2 r ε Ux Uy)) ∧
      haarPairExp (fun Ux Uy : Matrix.unitaryGroup (Fin (r - eta52 d1 r)) ℂ => trAbsFourth (F59 d1 d2 r ε Ux Uy)) ≤ 64 / ((r - eta52 d1 r : ℕ) : ℝ) ^ 3 := by
  have heta : eta52 d1 r < r := by
    unfold eta52
    have h1 := Nat.mod_lt d1 hr
    rw [Nat.mod_def] at h1
    exact h1
  have hm1 : 1 ≤ r - eta52 d1 r := by omega
  have hrd1 : r < d1 := by nlinarith
  have hm : r - eta52 d1 r ≤ d1 := by omega
  have hd2' : 0 < d2 := by omega
  have hM0 : (1 : ℝ) ≤ ((r - eta52 d1 r : ℕ) : ℝ) := by exact_mod_cast hm1
  have hε2 : ε ^ 2 ≤ 1 := by nlinarith
  have hs0 : 0 ≤ Real.sqrt (1 - ε ^ 2) := Real.sqrt_nonneg _
  have hs1 : Real.sqrt (1 - ε ^ 2) ≤ 1 := by
    rw [Real.sqrt_le_one]; linarith [sq_nonneg ε]
  haveI hscM : SecondCountableTopology (Matrix (Fin (r - eta52 d1 r)) (Fin (r - eta52 d1 r)) ℂ) :=
    inferInstanceAs (SecondCountableTopology (Fin (r - eta52 d1 r) → Fin (r - eta52 d1 r) → ℂ))
  haveI hsc : SecondCountableTopology (Matrix.unitaryGroup (Fin (r - eta52 d1 r)) ℂ) :=
    TopologicalSpace.Subtype.secondCountableTopology _
  haveI : IsProbabilityMeasure (haarPair (Fin (r - eta52 d1 r))) := by
    unfold haarPair; infer_instance
  -- continuity facts
  have hc1 : Continuous (fun p : Matrix.unitaryGroup (Fin (r - eta52 d1 r)) ℂ ×
      Matrix.unitaryGroup (Fin (r - eta52 d1 r)) ℂ =>
      (p.1 : Matrix (Fin (r - eta52 d1 r)) (Fin (r - eta52 d1 r)) ℂ)) :=
    continuous_subtype_val.comp continuous_fst
  have hc2 : Continuous (fun p : Matrix.unitaryGroup (Fin (r - eta52 d1 r)) ℂ ×
      Matrix.unitaryGroup (Fin (r - eta52 d1 r)) ℂ =>
      (p.2 : Matrix (Fin (r - eta52 d1 r)) (Fin (r - eta52 d1 r)) ℂ)) :=
    continuous_subtype_val.comp continuous_snd
  have hY : Continuous (fun p : Matrix.unitaryGroup (Fin (r - eta52 d1 r)) ℂ ×
      Matrix.unitaryGroup (Fin (r - eta52 d1 r)) ℂ =>
      Ym d1 r ε (p.1 : Matrix (Fin (r - eta52 d1 r)) (Fin (r - eta52 d1 r)) ℂ)
        (p.2 : Matrix (Fin (r - eta52 d1 r)) (Fin (r - eta52 d1 r)) ℂ)) := by
    simp only [Ym_eq]
    exact ((hc1.matrix_map continuous_star).sub (hc2.matrix_map continuous_star)).const_smul
      ((((1 / ((r - eta52 d1 r : ℕ) : ℝ)) * Real.sqrt (1 - ε ^ 2) : ℝ) : ℂ))
  have hF4c : Continuous (fun p : Matrix.unitaryGroup (Fin (r - eta52 d1 r)) ℂ ×
      Matrix.unitaryGroup (Fin (r - eta52 d1 r)) ℂ => trAbsFourth (F59 d1 d2 r ε p.1 p.2)) := by
    have : (fun p : Matrix.unitaryGroup (Fin (r - eta52 d1 r)) ℂ ×
        Matrix.unitaryGroup (Fin (r - eta52 d1 r)) ℂ => trAbsFourth (F59 d1 d2 r ε p.1 p.2)) =
        fun p => (((Ym d1 r ε (p.1 : Matrix _ _ ℂ) (p.2 : Matrix _ _ ℂ))ᴴ *
          Ym d1 r ε (p.1 : Matrix _ _ ℂ) (p.2 : Matrix _ _ ℂ)) *
          ((Ym d1 r ε (p.1 : Matrix _ _ ℂ) (p.2 : Matrix _ _ ℂ))ᴴ *
          Ym d1 r ε (p.1 : Matrix _ _ ℂ) (p.2 : Matrix _ _ ℂ))).trace.re := by
      funext p
      rw [F59_eq d1 d2 r hm hd2', trFourth_eq]
    rw [this]
    exact Complex.continuous_re.comp (((hY.matrix_conjTranspose.matrix_mul hY).matrix_mul
      (hY.matrix_conjTranspose.matrix_mul hY)).matrix_trace)
  have hF4i : HaarPairIntegrable (fun Ux Uy : Matrix.unitaryGroup (Fin (r - eta52 d1 r)) ℂ =>
      trAbsFourth (F59 d1 d2 r ε Ux Uy)) :=
    hF4c.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  refine ⟨?_, ?_, hF4i, ?_⟩
  · intro Ux Uy Ux' Uy'
    show |WildeQIT.traceNorm (F59 d1 d2 r ε Ux Uy) - WildeQIT.traceNorm (F59 d1 d2 r ε Ux' Uy')| ≤ _
    rw [F59_eq d1 d2 r hm hd2', F59_eq d1 d2 r hm hd2']
    set J := Jm d1 d2 r hm hd2' with hJ
    set K := Km d1 d2 r hm hd2' with hK
    set Y := Ym d1 r ε (Ux : Matrix (Fin (r - eta52 d1 r)) (Fin (r - eta52 d1 r)) ℂ)
      (Uy : Matrix (Fin (r - eta52 d1 r)) (Fin (r - eta52 d1 r)) ℂ) with hYd
    set Y' := Ym d1 r ε (Ux' : Matrix (Fin (r - eta52 d1 r)) (Fin (r - eta52 d1 r)) ℂ)
      (Uy' : Matrix (Fin (r - eta52 d1 r)) (Fin (r - eta52 d1 r)) ℂ) with hYd'
    have e1 : J * Y * Kᴴ - J * Y' * Kᴴ = J * (Y - Y') * Kᴴ := by
      rw [Matrix.mul_sub, Matrix.sub_mul]
    have e2 : J * Y' * Kᴴ - J * Y * Kᴴ = J * (Y' - Y) * Kᴴ := by
      rw [Matrix.mul_sub, Matrix.sub_mul]
    have a1 := tn_sub_le (J * Y * Kᴴ) (J * Y' * Kᴴ)
    have a2 := tn_sub_le (J * Y' * Kᴴ) (J * Y * Kᴴ)
    rw [e1] at a1
    rw [e2] at a2
    have b1 := tn_JZK d1 d2 r hm hd2' (Y - Y')
    have b2 := tn_JZK d1 d2 r hm hd2' (Y' - Y)
    rw [frob_sub_comm Y' Y] at b2
    have c1 := frob_Y d1 r ε hε2 (Ux : Matrix (Fin (r - eta52 d1 r)) (Fin (r - eta52 d1 r)) ℂ)
      (Uy : Matrix (Fin (r - eta52 d1 r)) (Fin (r - eta52 d1 r)) ℂ)
      (Ux' : Matrix (Fin (r - eta52 d1 r)) (Fin (r - eta52 d1 r)) ℂ)
      (Uy' : Matrix (Fin (r - eta52 d1 r)) (Fin (r - eta52 d1 r)) ℂ)
    rw [← hYd, ← hYd'] at c1
    set R := Real.sqrt (frobNorm ((Ux : Matrix (Fin (r - eta52 d1 r)) (Fin (r - eta52 d1 r)) ℂ) -
      (Ux' : Matrix (Fin (r - eta52 d1 r)) (Fin (r - eta52 d1 r)) ℂ)) ^ 2 +
      frobNorm ((Uy : Matrix (Fin (r - eta52 d1 r)) (Fin (r - eta52 d1 r)) ℂ) -
      (Uy' : Matrix (Fin (r - eta52 d1 r)) (Fin (r - eta52 d1 r)) ℂ)) ^ 2) with hRd
    have hR : 0 ≤ R := Real.sqrt_nonneg _
    set M : ℝ := ((r - eta52 d1 r : ℕ) : ℝ) with hMd
    have hM0 : 0 < M := by linarith
    have hKc : Real.sqrt M * ((1 / M) * Real.sqrt (1 - ε ^ 2) * Real.sqrt 2) ≤ Real.sqrt (2 / M) := by
      have hsM : Real.sqrt M * Real.sqrt M = M := Real.mul_self_sqrt hM0.le
      have hsM0 : 0 < Real.sqrt M := Real.sqrt_pos.mpr hM0
      rw [Real.sqrt_div (by norm_num : (0:ℝ) ≤ 2) M, le_div_iff₀ hsM0]
      have hcalc : Real.sqrt M * ((1 / M) * Real.sqrt (1 - ε ^ 2) * Real.sqrt 2) * Real.sqrt M =
          Real.sqrt (1 - ε ^ 2) * Real.sqrt 2 := by
        rw [show Real.sqrt M * ((1 / M) * Real.sqrt (1 - ε ^ 2) * Real.sqrt 2) * Real.sqrt M =
          (Real.sqrt M * Real.sqrt M) * (1 / M) * Real.sqrt (1 - ε ^ 2) * Real.sqrt 2 by ring]
        rw [hsM]
        field_simp
      rw [hcalc]
      nlinarith [Real.sqrt_nonneg 2]
    have key : Real.sqrt M * frobNorm (Y - Y') ≤ Real.sqrt (2 / M) * R := by
      calc Real.sqrt M * frobNorm (Y - Y')
          ≤ Real.sqrt M * ((1 / M) * Real.sqrt (1 - ε ^ 2) * Real.sqrt 2 * R) :=
            mul_le_mul_of_nonneg_left c1 (Real.sqrt_nonneg _)
        _ = (Real.sqrt M * ((1 / M) * Real.sqrt (1 - ε ^ 2) * Real.sqrt 2)) * R := by ring
        _ ≤ Real.sqrt (2 / M) * R := mul_le_mul_of_nonneg_right hKc hR
    rw [abs_sub_le_iff]
    constructor <;> linarith
  · unfold haarPairExp
    simp only [sq_formula d1 d2 r hm hd2' ε]
    set M : ℝ := ((r - eta52 d1 r : ℕ) : ℝ) with hMd
    have hM0 : 0 < M := by linarith
    have hg_int : ∀ i j : Fin (r - eta52 d1 r), Integrable (fun p : Matrix.unitaryGroup (Fin (r - eta52 d1 r)) ℂ ×
        Matrix.unitaryGroup (Fin (r - eta52 d1 r)) ℂ =>
        ((p.1 : Matrix (Fin (r - eta52 d1 r)) (Fin (r - eta52 d1 r)) ℂ) j i *
          star ((p.2 : Matrix (Fin (r - eta52 d1 r)) (Fin (r - eta52 d1 r)) ℂ) j i)).re)
        (haarPair (Fin (r - eta52 d1 r))) := by
      intro i j
      exact (Complex.continuous_re.comp ((hc1.matrix_elem j i).mul
        (hc2.matrix_elem j i).star)).integrable_of_hasCompactSupport
        (HasCompactSupport.of_compactSpace _)
    have hzero : ∀ i j : Fin (r - eta52 d1 r), ∫ p, ((p.1 : Matrix (Fin (r - eta52 d1 r)) (Fin (r - eta52 d1 r)) ℂ) j i *
          star ((p.2 : Matrix (Fin (r - eta52 d1 r)) (Fin (r - eta52 d1 r)) ℂ) j i)).re
          ∂haarPair (Fin (r - eta52 d1 r)) = 0 := by
      intro i j
      have hcI : Integrable (fun p : Matrix.unitaryGroup (Fin (r - eta52 d1 r)) ℂ ×
          Matrix.unitaryGroup (Fin (r - eta52 d1 r)) ℂ =>
          (p.1 : Matrix (Fin (r - eta52 d1 r)) (Fin (r - eta52 d1 r)) ℂ) j i *
            star ((p.2 : Matrix (Fin (r - eta52 d1 r)) (Fin (r - eta52 d1 r)) ℂ) j i))
          (haarPair (Fin (r - eta52 d1 r))) :=
        ((hc1.matrix_elem j i).mul (hc2.matrix_elem j i).star).integrable_of_hasCompactSupport
          (HasCompactSupport.of_compactSpace _)
      have h1 := integral_re hcI
      change ∫ p, RCLike.re ((p.1 : Matrix (Fin (r - eta52 d1 r)) (Fin (r - eta52 d1 r)) ℂ) j i *
          star ((p.2 : Matrix (Fin (r - eta52 d1 r)) (Fin (r - eta52 d1 r)) ℂ) j i))
          ∂haarPair (Fin (r - eta52 d1 r)) = 0
      rw [h1]
      unfold haarPair
      rw [integral_prod_mul (fun U : Matrix.unitaryGroup (Fin (r - eta52 d1 r)) ℂ =>
          (U : Matrix (Fin (r - eta52 d1 r)) (Fin (r - eta52 d1 r)) ℂ) j i)
        (fun U : Matrix.unitaryGroup (Fin (r - eta52 d1 r)) ℂ =>
          star ((U : Matrix (Fin (r - eta52 d1 r)) (Fin (r - eta52 d1 r)) ℂ) j i))]
      rw [haar_mean_zero]
      simp
    rw [integral_sub (integrable_const _) ((integrable_finsetSum _ (fun i _ =>
      integrable_finsetSum _ (fun j _ => hg_int i j))).const_mul _)]
    rw [integral_const, integral_const_mul, integral_finsetSum _ (fun i _ =>
      integrable_finsetSum _ (fun j _ => hg_int i j))]
    rw [Finset.sum_congr rfl (fun i _ => integral_finsetSum _ (fun j _ => hg_int i j))]
    simp only [hzero, Finset.sum_const_zero, mul_zero, sub_zero, probReal_univ, one_smul]
    have hs2 : Real.sqrt (1 - ε ^ 2) ^ 2 = 1 - ε ^ 2 := Real.sq_sqrt (by nlinarith)
    rw [mul_pow, hs2]
    have hE : (1 / M) ^ 2 * (1 - ε ^ 2) * (2 * M) = (2 * (1 - ε ^ 2)) / M := by
      field_simp
    rw [hE, div_le_div_iff₀ hM0 hM0]
    have hε4 : 0 ≤ 1 - 2 * ε ^ 2 := by nlinarith
    nlinarith [mul_nonneg hM0.le hε4]
  · unfold haarPairExp
    calc ∫ p, trAbsFourth (F59 d1 d2 r ε p.1 p.2) ∂haarPair (Fin (r - eta52 d1 r))
        ≤ ∫ _p, (64 / ((r - eta52 d1 r : ℕ) : ℝ) ^ 3) ∂haarPair (Fin (r - eta52 d1 r)) :=
          integral_mono hF4i (integrable_const _)
            (fun p => fourth_bound d1 d2 r hm hd2' ε hε2 hm1 p.1 p.2)
      _ = _ := by simp [haarPair]
