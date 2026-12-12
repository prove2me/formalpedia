-- Prove2me | solution 1 for SymBoolFunc.twoSidedHankel_det_ne_zero
-- status  : ACCEPTED   (prove)
-- author  : @Chengu Wang
-- created : 2026-12-12T20:48:48.941818+00:00
-- url     : https://prove2.me/submissions/475cd2ed-9462-4e16-92ef-47ea616f7801

import Mathlib
import Definitions.hex_3f.hex_7c.Def_SymBoolFunc_HankelRank
import Definitions.hex_f8.hex_27.Def_SymBoolFunc_FiniteRecurrence
import Definitions.hex_cf.hex_7a.Def_SymBoolFunc_TwoSidedRecurrence
import Definitions.hex_97.hex_af.Def_SymBoolFunc_SequencePolynomial
import Definitions.hex_34.hex_21.Def_SymBoolFunc_MinimalPolynomial

section

namespace SymBoolFunc

open Polynomial Finset

variable {R : Type*} [CommRing R]

theorem recurrenceState_add_one {d : ℕ} (c : Fin (d + 1) → R)
    (h0 : IsUnit (c 0)) (v : Fin (d + 1) → R) (k : ℤ) :
    recurrenceState c h0 v (k + 1) = recurrenceTupleEquiv c h0 (recurrenceState c h0 v k) := by
  simp only [recurrenceState, add_comm k (1 : ℤ), zpow_add, zpow_one, Equiv.Perm.mul_apply]

/-- Reading the first coordinate after `j` shifts reads coordinate `j` of the old state. -/
theorem recurrenceState_coordinate {d : ℕ} (c : Fin (d + 1) → R)
    (h0 : IsUnit (c 0)) (v : Fin (d + 1) → R) (k : ℤ) (j : Fin (d + 1)) :
    recurrenceState c h0 v (k + j.val) 0 = recurrenceState c h0 v k j := by
  induction j using Fin.induction generalizing k with
  | zero => simp
  | @succ j ih =>
    have he : k + (j.succ.val : ℤ) = (k + 1) + (j.castSucc.val : ℤ) := by
      simp only [Fin.val_succ, Fin.val_castSucc, Nat.cast_add, Nat.cast_one]
      ring
    rw [he, ih, recurrenceState_add_one, recurrenceTupleEquiv_castSucc]

/-- The coefficient-vector recurrence at every integer position. -/
def TwoSidedRecurrence {d : ℕ} (y : ℤ → R) (c : Fin d → R) : Prop :=
  ∀ k : ℤ, (∑ j : Fin d, y (k + j.val) * c j) = y (k + d)

/-- The two-sided extension supplied by the reversible shift. -/
noncomputable def recurrenceExtension {d : ℕ} (c : Fin (d + 1) → R)
    (h0 : IsUnit (c 0)) (v : Fin (d + 1) → R) (k : ℤ) : R :=
  recurrenceState c h0 v k 0

theorem recurrenceExtension_initial {d : ℕ} (c : Fin (d + 1) → R)
    (h0 : IsUnit (c 0)) (v : Fin (d + 1) → R) (j : Fin (d + 1)) :
    recurrenceExtension c h0 v j.val = v j := by
  simpa only [recurrenceExtension, zero_add, recurrenceState_zero] using
    recurrenceState_coordinate c h0 v 0 j

theorem recurrenceExtension_recurrence {d : ℕ} (c : Fin (d + 1) → R)
    (h0 : IsUnit (c 0)) (v : Fin (d + 1) → R) :
    TwoSidedRecurrence (recurrenceExtension c h0 v) c := by
  intro k
  simp only [recurrenceExtension, recurrenceState_coordinate]
  rw [← recurrenceTupleEquiv_last c h0, ← recurrenceState_add_one,
    ← recurrenceState_coordinate c h0 v (k + 1) (Fin.last d)]
  congr 1
  simp only [Fin.val_last, Nat.cast_add, Nat.cast_one]
  ring

/-- The state associated with any solution follows the same reversible shift. -/
theorem TwoSidedRecurrence.state_add_one {d : ℕ} {y : ℤ → R} {c : Fin (d + 1) → R}
    (hy : TwoSidedRecurrence y c) (h0 : IsUnit (c 0)) (k : ℤ) :
    (fun j : Fin (d + 1) ↦ y (k + 1 + j.val)) =
      recurrenceTupleEquiv c h0 (fun j ↦ y (k + j.val)) := by
  ext j
  cases j using Fin.lastCases with
  | last =>
    rw [recurrenceTupleEquiv_last, hy k]
    congr 1
    simp only [Fin.val_last, Nat.cast_add, Nat.cast_one]
    ring
  | cast j =>
    rw [recurrenceTupleEquiv_castSucc]
    congr 1
    simp only [Fin.val_castSucc, Fin.val_succ, Nat.cast_add, Nat.cast_one]
    ring

/-- Consecutive initial values determine every positive and negative index. -/
theorem TwoSidedRecurrence.eq_of_initial {d : ℕ} {y z : ℤ → R}
    {c : Fin (d + 1) → R} (hy : TwoSidedRecurrence y c) (hz : TwoSidedRecurrence z c)
    (h0 : IsUnit (c 0)) (hinit : ∀ j : Fin (d + 1), y j.val = z j.val) : y = z := by
  have hstate (k : ℤ) : (fun j : Fin (d + 1) ↦ y (k + j.val)) =
      (fun j : Fin (d + 1) ↦ z (k + j.val)) := by
    induction k using Int.induction_on with
    | zero => simpa only [zero_add] using funext hinit
    | succ k ih => rw [hy.state_add_one h0, hz.state_add_one h0, ih]
    | pred k ih =>
      apply (recurrenceTupleEquiv c h0).injective
      rw [← hy.state_add_one h0, ← hz.state_add_one h0]
      simpa only [sub_add_cancel] using ih
  ext k
  simpa using congrFun (hstate k) 0

theorem exists_unique_twoSidedRecurrence {d : ℕ} (c : Fin (d + 1) → R)
    (h0 : IsUnit (c 0)) (v : Fin (d + 1) → R) :
    ∃! y : ℤ → R, TwoSidedRecurrence y c ∧ ∀ j : Fin (d + 1), y j.val = v j := by
  refine ⟨recurrenceExtension c h0 v,
    ⟨recurrenceExtension_recurrence c h0 v, recurrenceExtension_initial c h0 v⟩, ?_⟩
  intro y hy
  exact hy.1.eq_of_initial (recurrenceExtension_recurrence c h0 v) h0
    (fun j ↦ (hy.2 j).trans (recurrenceExtension_initial c h0 v j).symm)

/-- The actual monic polynomial and the solved coefficient-vector convention agree. -/
theorem twoSidedPolynomialRecurrence_iff {y : ℤ → R} {P : R[X]} (hP : P.Monic) :
    TwoSidedPolynomialRecurrence y P ↔
      TwoSidedRecurrence y (fun j : Fin P.natDegree ↦ -P.coeff j.val) := by
  have hsum (k : ℤ) : P.sum (fun j a ↦ y (k + j) * a) =
      (∑ j : Fin P.natDegree, y (k + j.val) * P.coeff j.val) + y (k + P.natDegree) := by
    rw [← Polynomial.sum_fin (fun j a ↦ y (k + j) * a) (fun _ ↦ mul_zero _)
      (show P.degree < (P.natDegree + 1 : ℕ) from
        degree_le_natDegree.trans_lt (by exact_mod_cast Nat.lt_succ_self P.natDegree)),
      Fin.sum_univ_castSucc]
    simp only [Fin.val_castSucc, Fin.val_last, coeff_natDegree, hP.leadingCoeff, mul_one]
  simp only [TwoSidedPolynomialRecurrence, TwoSidedRecurrence, hsum, mul_neg,
    Finset.sum_neg_distrib]
  exact forall_congr' (fun _ ↦ by constructor <;> intro h <;> linear_combination -h)

/-- A monic polynomial with unit constant coefficient has a unique two-sided
solution for arbitrary consecutive initial data over its coefficient ring. -/
theorem exists_unique_twoSidedPolynomialRecurrence (P : R[X]) (hP : P.Monic)
    (hdegree : 0 < P.natDegree) (hzero : IsUnit (P.coeff 0)) (v : Fin P.natDegree → R) :
    ∃! y : ℤ → R, TwoSidedPolynomialRecurrence y P ∧
      ∀ j : Fin P.natDegree, y j.val = v j := by
  generalize hd : P.natDegree = d at v ⊢
  cases d with
  | zero => omega
  | succ d =>
    let c : Fin (d + 1) → R := fun j ↦ -P.coeff j.val
    have h0 : IsUnit (c 0) := hzero.neg
    have hiff (y : ℤ → R) : TwoSidedPolynomialRecurrence y P ↔ TwoSidedRecurrence y c := by
      have h := twoSidedPolynomialRecurrence_iff (y := y) hP
      rw [hd] at h
      exact h
    simpa only [hiff] using exists_unique_twoSidedRecurrence c h0 v

end SymBoolFunc

end

section

namespace SymBoolFunc

open Polynomial

variable {K : Type*} [Field K]

theorem sequenceShift_pow_apply (n : ℕ) (y : ℤ → K) (k : ℤ) :
    (sequenceShift ^ n) y k = y (k + n) := by
  induction n generalizing k with
  | zero => simp
  | succ n ih =>
    rw [pow_succ', Module.End.mul_apply]
    change (sequenceShift ^ n) y (k + 1) = _
    rw [ih]
    congr 1
    push_cast
    ring

/-- Evaluating a polynomial at the shift gives the coefficient sum used in recurrences. -/
theorem aeval_sequenceShift_apply (P : K[X]) (y : ℤ → K) (k : ℤ) :
    (aeval sequenceShift P) y k = P.sum (fun j a ↦ y (k + j) * a) := by
  have hd : P.degree < (P.natDegree + 1 : ℕ) :=
    degree_le_natDegree.trans_lt (by exact_mod_cast Nat.lt_succ_self P.natDegree)
  rw [aeval_eq_sum_range' (Nat.lt_succ_self P.natDegree),
    ← Polynomial.sum_fin (fun j a ↦ y (k + j) * a) (fun _ ↦ mul_zero _) hd,
    ← Fin.sum_univ_eq_sum_range]
  simp only [LinearMap.sum_apply, Finset.sum_apply, LinearMap.smul_apply, Pi.smul_apply,
    smul_eq_mul, sequenceShift_pow_apply, mul_comm]

theorem twoSidedPolynomialRecurrence_iff_aeval {P : K[X]} {y : ℤ → K} :
    TwoSidedPolynomialRecurrence y P ↔ (aeval sequenceShift P) y = 0 := by
  simp only [TwoSidedPolynomialRecurrence, funext_iff, aeval_sequenceShift_apply, Pi.zero_apply]

end SymBoolFunc

end

section

namespace SymBoolFunc

open Polynomial

variable {K : Type*} [Field K]

theorem shift_eq_zero {w : ℤ → K} (h : sequenceShift w = 0) : w = 0 := by
  funext k
  have := congrFun h (k - 1)
  simpa [sequenceShift] using this

/-- The minimal polynomial of a two-sided sequence does not vanish at zero. -/
theorem IsMinimalPolynomial.coeff_zero_ne_zero {y : ℤ → K} {P : K[X]}
    (hP : IsMinimalPolynomial y P) : P.coeff 0 ≠ 0 := by
  intro h0
  obtain ⟨Q, hQ⟩ : X ∣ P := X_dvd_iff.mpr h0
  have hQrec : TwoSidedPolynomialRecurrence y Q := by
    have hy := twoSidedPolynomialRecurrence_iff_aeval.mp hP.2.1
    rw [hQ, map_mul, Module.End.mul_apply, aeval_X] at hy
    exact twoSidedPolynomialRecurrence_iff_aeval.mpr (shift_eq_zero hy)
  have hdvd := hP.2.2 Q hQrec
  have hQ0 : Q ≠ 0 := by rintro rfl; rw [mul_zero] at hQ; exact hP.1.ne_zero hQ
  have hle := natDegree_le_of_dvd hdvd hQ0
  rw [hQ, natDegree_mul X_ne_zero hQ0, natDegree_X] at hle
  omega

/-- A solution of a regular monic recurrence vanishing at `deg P` consecutive integers is zero. -/
theorem TwoSidedPolynomialRecurrence.eq_zero_of_consecutive {P : K[X]} (hP : P.Monic)
    (h0 : P.coeff 0 ≠ 0) {w : ℤ → K} (hw : TwoSidedPolynomialRecurrence w P) (k : ℤ)
    (hz : ∀ i : ℕ, i < P.natDegree → w (k + i) = 0) : w = 0 := by
  by_cases hd : P.natDegree = 0
  · have hP1 : P = 1 := Polynomial.eq_one_of_monic_natDegree_zero hP hd
    funext m
    have := hw m
    rw [hP1, show (1 : K[X]) = C 1 from C_1.symm, Polynomial.sum_C_index] at this
    · simpa using this
    · simp
  have hshift : TwoSidedPolynomialRecurrence (fun m ↦ w (k + m)) P := by
    intro m
    have := hw (k + m)
    simpa only [add_assoc] using this
  obtain ⟨z, _, huniq⟩ := exists_unique_twoSidedPolynomialRecurrence P hP
    (Nat.pos_of_ne_zero hd) (isUnit_iff_ne_zero.mpr h0) (fun _ ↦ 0)
  have h1 := huniq (fun m ↦ w (k + m)) ⟨hshift, fun j ↦ hz j.val j.isLt⟩
  have h2 := huniq 0 ⟨fun m ↦ by simp [Polynomial.sum_def], fun _ ↦ rfl⟩
  funext m
  have := congrFun (h1.trans h2.symm) (m - k)
  simpa using this

/-- Lemma `lem:nonsingular-hankel`, first part: every `d × d` Hankel matrix of a sequence
with minimal polynomial of degree `d ≥ 1` is nonsingular. -/
theorem twoSidedHankel_det_ne_zero__sol {y : ℤ → K} {P : K[X]} (hP : IsMinimalPolynomial y P)
    (_hd : 1 ≤ P.natDegree) (k : ℤ) : (twoSidedHankel y k P.natDegree).det ≠ 0 := by
  classical
  set d := P.natDegree with hdd
  intro hdet
  obtain ⟨g, hg0, hg⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr hdet
  set G : K[X] := ∑ j : Fin d, C (g j) * X ^ j.val with hG
  have hcoeff : ∀ j : Fin d, G.coeff j.val = g j := by
    intro j
    rw [hG, finsetSum_coeff]
    simp only [coeff_C_mul_X_pow]
    rw [Finset.sum_eq_single j]
    · simp
    · intro i _ hij
      rw [ite_eq_right_iff]
      intro h
      exact absurd (Fin.ext h).symm hij
    · simp
  have hGdeg : G.degree < d := by
    rw [hG]
    exact degree_sum_fin_lt g
  have hGne : G ≠ 0 := by
    intro h; apply hg0; funext j; rw [← hcoeff j, h, coeff_zero]; rfl
  set w := aeval sequenceShift G y with hwdef
  have hw : TwoSidedPolynomialRecurrence w P := by
    rw [twoSidedPolynomialRecurrence_iff_aeval, hwdef, ← Module.End.mul_apply, ← map_mul,
      mul_comm, map_mul, Module.End.mul_apply,
      twoSidedPolynomialRecurrence_iff_aeval.mp hP.2.1, map_zero]
  have hz : ∀ i : ℕ, i < d → w (k + i) = 0 := by
    intro i hi
    have h := congrFun hg ⟨i, hi⟩
    simp only [Matrix.mulVec, dotProduct, twoSidedHankel, Matrix.of_apply,
      Pi.zero_apply] at h
    rw [hwdef, aeval_sequenceShift_apply,
      ← Polynomial.sum_fin (fun j a ↦ y (k + i + j) * a) (fun _ ↦ mul_zero _) hGdeg, ← h]
    apply Finset.sum_congr rfl
    intro j _
    rw [hcoeff]
  have hw0 := hw.eq_zero_of_consecutive hP.1 hP.coeff_zero_ne_zero k hz
  have hdiv := hP.2.2 G (twoSidedPolynomialRecurrence_iff_aeval.mpr hw0)
  have h1 := natDegree_le_of_dvd hdiv hGne
  have h2 := (natDegree_lt_iff_degree_lt hGne).mpr hGdeg
  omega

end SymBoolFunc

end

theorem solution.{u_1} : type_of% @SymBoolFunc.twoSidedHankel_det_ne_zero__sol.{u_1} := @SymBoolFunc.twoSidedHankel_det_ne_zero__sol.{u_1}
