-- Prove2me | solution 1 for CollectiveDFS.mix_any_su2
-- status  : ACCEPTED   (prove)
-- author  : @fl-39
-- created : 2026-12-08T03:30:12.589458+00:00
-- url     : https://prove2.me/submissions/b160833f-d70e-48d6-a186-95be99811669

import Mathlib
import Definitions.hex_68.hex_6d.Def_CollectiveDFS_SectorUniversal
import Theorems.hex_9b.hex_29.Thm_CollectiveDFS_exchange_commute_collective
import Theorems.hex_ca.hex_08.Thm_CollectiveDFS_dfs_finrank
import Theorems.hex_a0.hex_fc.Thm_CollectiveDFS_path_basis
import Theorems.hex_27.hex_ce.Thm_CollectiveDFS_mix_partner_su2
import Theorems.hex_36.hex_2d.Thm_CollectiveDFS_conj_mem_exchangeLie

attribute [local instance 100] LieRing.ofAssociativeRing

open QAlgorithms CollectiveDFS
open scoped Matrix

namespace MixAnySu2Aux

/-! ### Part 1: Basic matrix, Hermitian, and `rankOne` helpers -/

private lemma toEuclideanLin_one_apply {ι : Type*} [Fintype ι] [DecidableEq ι]
    (v : EuclideanSpace ℂ ι) :
    Matrix.toEuclideanLin (1 : Matrix ι ι ℂ) v = v := by
  ext x; simp

private lemma toEuclideanLin_mul_apply {ι : Type*} [Fintype ι] [DecidableEq ι]
    (A B : Matrix ι ι ℂ) (ψ : EuclideanSpace ℂ ι) :
    Matrix.toEuclideanLin (A * B) ψ = Matrix.toEuclideanLin A (Matrix.toEuclideanLin B ψ) := by
  ext x; simp [Matrix.toLpLin_apply, Matrix.mulVec_mulVec]

private lemma toEuclideanLin_pow_apply {ι : Type*} [Fintype ι] [DecidableEq ι]
    (A : Matrix ι ι ℂ) (k : ℕ) (ψ : EuclideanSpace ℂ ι) :
    Matrix.toEuclideanLin (A ^ k) ψ = (Matrix.toEuclideanLin A)^[k] ψ := by
  induction k with
  | zero => simp [toEuclideanLin_one_apply]
  | succ k ih =>
    rw [pow_succ', toEuclideanLin_mul_apply, ih, Function.iterate_succ_apply']

private lemma inner_toEuclideanLin_left {ι : Type*} [Fintype ι] [DecidableEq ι]
    (A : Matrix ι ι ℂ) (u v : EuclideanSpace ℂ ι) :
    inner ℂ (Matrix.toEuclideanLin A u) v = inner ℂ u (Matrix.toEuclideanLin Aᴴ v) := by
  simp only [EuclideanSpace.inner_eq_star_dotProduct, Matrix.toLpLin_apply,
    dotProduct, Pi.star_apply, Matrix.mulVec, Matrix.conjTranspose_apply,
    star_sum, star_mul', Finset.sum_mul, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  ring

private lemma toEuclideanLin_hermitian_inner {ι : Type*} [Fintype ι] [DecidableEq ι]
    {A : Matrix ι ι ℂ} (hA : A.IsHermitian) (u v : EuclideanSpace ℂ ι) :
    inner ℂ (Matrix.toEuclideanLin A u) v = inner ℂ u (Matrix.toEuclideanLin A v) := by
  rw [inner_toEuclideanLin_left, hA.eq]

private noncomputable def rankOne {ι : Type*} [Fintype ι] [DecidableEq ι]
    (u v : EuclideanSpace ℂ ι) : Matrix ι ι ℂ :=
  Matrix.of fun x y => u x * star (v y)

private lemma rankOne_apply {ι : Type*} [Fintype ι] [DecidableEq ι]
    (u v ψ : EuclideanSpace ℂ ι) :
    Matrix.toEuclideanLin (rankOne u v) ψ = inner ℂ v ψ • u := by
  ext x
  simp only [Matrix.toLpLin_apply, Matrix.mulVec, dotProduct, rankOne, Matrix.of_apply,
    PiLp.smul_apply, smul_eq_mul, EuclideanSpace.inner_eq_star_dotProduct, Pi.star_apply]
  rw [Finset.sum_mul]
  refine Finset.sum_congr rfl fun y _ => ?_
  ring

private lemma rankOne_conjTranspose {ι : Type*} [Fintype ι] [DecidableEq ι]
    (u v : EuclideanSpace ℂ ι) : (rankOne u v)ᴴ = rankOne v u := by
  ext x y; simp [rankOne, Matrix.conjTranspose_apply, mul_comm]

private lemma rankOne_trace {ι : Type*} [Fintype ι] [DecidableEq ι]
    (u v : EuclideanSpace ℂ ι) : (rankOne u v).trace = inner ℂ v u := by
  simp only [Matrix.trace, Matrix.diag, rankOne, Matrix.of_apply,
    EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Pi.star_apply]

/-! ### Part 2: `su(2)` ladder algebra (`sz`, `sPlus`, `sMinus`) -/

private lemma pauli_isHermitian (α : Fin 3) : (pauli α).IsHermitian := by
  fin_cases α <;>
  · ext a b; cases a <;> cases b <;>
      simp [Matrix.conjTranspose_apply, pauli, pauliX, pauliY, pauliZ]

private lemma onWire_isHermitian {n : ℕ} (i : Fin n) {A : Matrix Bool Bool ℂ}
    (hA : A.IsHermitian) : (onWire i A).IsHermitian := by
  ext x y
  simp only [Matrix.conjTranspose_apply, onWire, Matrix.of_apply]
  have hiff : (∀ k, k ≠ i → y k = x k) ↔ (∀ k, k ≠ i → x k = y k) :=
    ⟨fun h k hk => (h k hk).symm, fun h k hk => (h k hk).symm⟩
  by_cases h : ∀ k, k ≠ i → x k = y k
  · rw [if_pos (hiff.mpr h), if_pos h]
    simpa [Matrix.conjTranspose_apply] using congrFun (congrFun hA (x i)) (y i)
  · rw [if_neg (mt hiff.mp h), if_neg h, star_zero]

private lemma partialS_isHermitian (n k : ℕ) (α : Fin 3) :
    (partialS n k α).IsHermitian := by
  unfold partialS
  rw [Matrix.IsHermitian, Matrix.conjTranspose_sum]
  exact Finset.sum_congr rfl fun i _ => onWire_isHermitian i (pauli_isHermitian α)

private lemma partialCasimir_isHermitian (n k : ℕ) : (partialCasimir n k).IsHermitian := by
  unfold partialCasimir
  rw [Matrix.IsHermitian, Matrix.conjTranspose_sum]
  refine Finset.sum_congr rfl fun α _ => ?_
  rw [sq, Matrix.conjTranspose_mul, Matrix.conjTranspose_smul]
  have hhalf : star (1 / 2 : ℂ) = (1 / 2 : ℂ) := by simp
  rw [hhalf, partialS_isHermitian n k α]

private lemma onWire_mul_same {n : ℕ} (i : Fin n) (A B : Matrix Bool Bool ℂ) :
    onWire i A * onWire i B = onWire i (A * B) := by
  ext x y
  simp only [Matrix.mul_apply, onWire, Matrix.of_apply]
  by_cases hxy : ∀ k, k ≠ i → x k = y k
  · rw [if_pos hxy]
    have hsplit : ∀ z : Qubits n,
        (if ∀ k, k ≠ i → x k = z k then A (x i) (z i) else 0) *
          (if ∀ k, k ≠ i → z k = y k then B (z i) (y i) else 0) =
        if z = Function.update x i (z i) then A (x i) (z i) * B (z i) (y i) else 0 := by
      intro z
      have hiff : (∀ k, k ≠ i → x k = z k) ↔ z = Function.update x i (z i) := by
        constructor
        · intro h; ext k
          by_cases hk : k = i
          · subst hk; simp
          · simp [Function.update_of_ne hk, (h k hk).symm]
        · intro h k hk
          have := congrFun h k
          simpa [Function.update_of_ne hk] using this.symm
      by_cases hz : ∀ k, k ≠ i → x k = z k
      · have hzy : ∀ k, k ≠ i → z k = y k := fun k hk => (hz k hk).symm.trans (hxy k hk)
        rw [if_pos hz, if_pos hzy, if_pos (hiff.mp hz)]
      · rw [if_neg hz, zero_mul, if_neg (mt hiff.mpr hz)]
    simp_rw [hsplit]
    rw [Finset.sum_eq_add (Function.update x i false) (Function.update x i true)]
    · simp [add_comm]
    · intro h; have := congrFun h i; simp at this
    · intro z _ ⟨hzf, hzt⟩
      have hne : z ≠ Function.update x i (z i) := by
        cases hzi : z i
        · simpa [hzi] using hzf
        · simpa [hzi] using hzt
      simp [hne]
    · intro h; exact absurd (Finset.mem_univ _) h
    · intro h; exact absurd (Finset.mem_univ _) h
  · rw [if_neg hxy]
    refine Finset.sum_eq_zero fun z _ => ?_
    by_cases h1 : ∀ k, k ≠ i → x k = z k
    · have h2 : ¬ ∀ k, k ≠ i → z k = y k := fun h2 =>
        hxy (fun k hk => (h1 k hk).trans (h2 k hk))
      simp [h2]
    · simp [h1]

private lemma onWire_commute_of_ne {n : ℕ} {i j : Fin n} (hij : i ≠ j)
    (A B : Matrix Bool Bool ℂ) :
    Commute (onWire i A) (onWire j B) := by
  unfold Commute SemiconjBy
  ext x y
  simp only [Matrix.mul_apply, onWire, Matrix.of_apply]
  have h1 : ∑ z : Qubits n,
      (if ∀ k, k ≠ i → x k = z k then A (x i) (z i) else 0) *
      (if ∀ k, k ≠ j → z k = y k then B (z j) (y j) else 0) =
      if ∀ k, k ≠ i → k ≠ j → x k = y k then A (x i) (y i) * B (x j) (y j) else 0 := by
    by_cases hxy : ∀ k, k ≠ i → k ≠ j → x k = y k
    · rw [if_pos hxy]
      let z0 : Qubits n := Function.update x i (y i)
      rw [Finset.sum_eq_single z0]
      · have hx : ∀ k, k ≠ i → x k = z0 k := fun k hk => by simp [z0, Function.update_of_ne hk]
        have hy : ∀ k, k ≠ j → z0 k = y k := fun k hk => by
          by_cases hki : k = i
          · subst hki; simp [z0]
          · simp [z0, Function.update_of_ne hki, hxy k hki hk]
        rw [if_pos hx, if_pos hy]; simp [z0, Function.update_of_ne hij.symm]
      · intro z _ hz
        by_cases hxz : ∀ k, k ≠ i → x k = z k
        · by_cases hzy : ∀ k, k ≠ j → z k = y k
          · exfalso; apply hz; ext k
            by_cases hki : k = i
            · rw [hki]; simp [z0, hzy i hij]
            · simp [z0, Function.update_of_ne hki, (hxz k hki).symm]
          · simp [hzy]
        · simp [hxz]
      · intro h; exact absurd (Finset.mem_univ _) h
    · rw [if_neg hxy]
      refine Finset.sum_eq_zero fun z _ => ?_
      by_cases hxz : ∀ k, k ≠ i → x k = z k
      · have hzy : ¬ ∀ k, k ≠ j → z k = y k := fun h =>
          hxy (fun k hki hkj => (hxz k hki).trans (h k hkj))
        simp [hzy]
      · simp [hxz]
  have h2 : ∑ z : Qubits n,
      (if ∀ k, k ≠ j → x k = z k then B (x j) (z j) else 0) *
      (if ∀ k, k ≠ i → z k = y k then A (z i) (y i) else 0) =
      if ∀ k, k ≠ j → k ≠ i → x k = y k then B (x j) (y j) * A (x i) (y i) else 0 := by
    by_cases hxy : ∀ k, k ≠ j → k ≠ i → x k = y k
    · rw [if_pos hxy]
      let z0 : Qubits n := Function.update x j (y j)
      rw [Finset.sum_eq_single z0]
      · have hx : ∀ k, k ≠ j → x k = z0 k := fun k hk => by simp [z0, Function.update_of_ne hk]
        have hy : ∀ k, k ≠ i → z0 k = y k := fun k hk => by
          by_cases hkj : k = j
          · subst hkj; simp [z0]
          · simp [z0, Function.update_of_ne hkj, hxy k hkj hk]
        rw [if_pos hx, if_pos hy]; simp [z0, Function.update_of_ne hij]
      · intro z _ hz
        by_cases hxz : ∀ k, k ≠ j → x k = z k
        · by_cases hzy : ∀ k, k ≠ i → z k = y k
          · exfalso; apply hz; ext k
            by_cases hkj : k = j
            · rw [hkj]; simp [z0, hzy j hij.symm]
            · simp [z0, Function.update_of_ne hkj, (hxz k hkj).symm]
          · simp [hzy]
        · simp [hxz]
      · intro h; exact absurd (Finset.mem_univ _) h
    · rw [if_neg hxy]
      refine Finset.sum_eq_zero fun z _ => ?_
      by_cases hxz : ∀ k, k ≠ j → x k = z k
      · have hzy : ¬ ∀ k, k ≠ i → z k = y k := fun h =>
          hxy (fun k hkj hki => (hxz k hkj).trans (h k hki))
        simp [hzy]
      · simp [hxz]
  rw [h1, h2]
  have hiff : (∀ k, k ≠ i → k ≠ j → x k = y k) ↔ (∀ k, k ≠ j → k ≠ i → x k = y k) :=
    ⟨fun h k h1 h2 => h k h2 h1, fun h k h1 h2 => h k h2 h1⟩
  by_cases h : ∀ k, k ≠ i → k ≠ j → x k = y k
  · rw [if_pos h, if_pos (hiff.mp h), mul_comm]
  · rw [if_neg h, if_neg (mt hiff.mpr h)]

private lemma onWire_smul {n : ℕ} (i : Fin n) (c : ℂ) (A : Matrix Bool Bool ℂ) :
    onWire i (c • A) = c • onWire i A := by
  ext x y; simp only [onWire, Matrix.of_apply, Matrix.smul_apply, smul_eq_mul]; split_ifs <;> simp

private lemma onWire_sub {n : ℕ} (i : Fin n) (A B : Matrix Bool Bool ℂ) :
    onWire i (A - B) = onWire i A - onWire i B := by
  ext x y; simp only [onWire, Matrix.of_apply, Matrix.sub_apply]; split_ifs <;> simp

private lemma pauli_comm_01 : pauli 0 * pauli 1 - pauli 1 * pauli 0 = (2 * Complex.I) • pauli 2 := by
  ext a b; cases a <;> cases b <;>
    simp [pauli, pauliX, pauliY, pauliZ, Matrix.mul_apply] <;> ring

private lemma pauli_comm_12 : pauli 1 * pauli 2 - pauli 2 * pauli 1 = (2 * Complex.I) • pauli 0 := by
  ext a b; cases a <;> cases b <;>
    simp [pauli, pauliX, pauliY, pauliZ, Matrix.mul_apply] <;> ring

private lemma pauli_comm_20 : pauli 2 * pauli 0 - pauli 0 * pauli 2 = (2 * Complex.I) • pauli 1 := by
  ext a b; cases a <;> cases b <;>
    simp [pauli, pauliX, pauliY, pauliZ, Matrix.mul_apply] <;>
    (rw [mul_assoc, Complex.I_mul_I]; ring)

private lemma partialS_comm_gen (n k : ℕ) (α β γ : Fin 3)
    (hcomm : pauli α * pauli β - pauli β * pauli α = (2 * Complex.I) • pauli γ) :
    partialS n k α * partialS n k β - partialS n k β * partialS n k α =
      (2 * Complex.I) • partialS n k γ := by
  unfold partialS
  set S := Finset.univ.filter (fun i : Fin n => (i : ℕ) < k)
  rw [Finset.sum_mul, Finset.sum_mul]
  simp_rw [Finset.mul_sum]
  rw [Finset.sum_comm (s := S) (t := S) (f := fun i j => onWire i (pauli β) * onWire j (pauli α))]
  rw [← Finset.sum_sub_distrib]
  have hinner : ∀ i ∈ S,
      (∑ j ∈ S, onWire i (pauli α) * onWire j (pauli β)) -
      (∑ j ∈ S, onWire j (pauli β) * onWire i (pauli α)) =
      (2 * Complex.I) • onWire i (pauli γ) := by
    intro i hi
    rw [← Finset.sum_sub_distrib, Finset.sum_eq_single i]
    · rw [onWire_mul_same, onWire_mul_same, ← onWire_sub, hcomm, onWire_smul]
    · intro j _ hji
      rw [(onWire_commute_of_ne (Ne.symm hji) (pauli α) (pauli β)).eq, sub_self]
    · intro h; exact absurd hi h
  rw [Finset.sum_congr rfl hinner, ← Finset.smul_sum]

private lemma casimir_comm_helper {R : Type*} [Ring R] [Module ℂ R] [IsScalarTower ℂ R R]
    [SMulCommClass ℂ R R] (X Y Z : R) (c : ℂ)
    (hXY : X * Y - Y * X = c • Z) (hZX : Z * X - X * Z = c • Y) :
    Commute (X ^ 2 + Y ^ 2 + Z ^ 2) X := by
  unfold Commute SemiconjBy
  have h1 : Y ^ 2 * X - X * Y ^ 2 = -(c • (Y * Z + Z * Y)) := by
    have hYX : Y * X - X * Y = -(c • Z) := by
      have := congrArg Neg.neg hXY; simpa [sub_eq_add_neg, add_comm] using this
    calc Y ^ 2 * X - X * Y ^ 2
        = Y * (Y * X - X * Y) + (Y * X - X * Y) * Y := by noncomm_ring
      _ = Y * (-(c • Z)) + (-(c • Z)) * Y := by rw [hYX]
      _ = -(c • (Y * Z + Z * Y)) := by
          simp only [mul_neg, neg_mul, mul_smul_comm, smul_mul_assoc, smul_add]; abel
  have h2 : Z ^ 2 * X - X * Z ^ 2 = c • (Z * Y + Y * Z) := by
    calc Z ^ 2 * X - X * Z ^ 2
        = Z * (Z * X - X * Z) + (Z * X - X * Z) * Z := by noncomm_ring
      _ = Z * (c • Y) + (c • Y) * Z := by rw [hZX]
      _ = c • (Z * Y + Y * Z) := by simp [smul_add, mul_smul_comm, smul_mul_assoc]
  have hdiff : (X ^ 2 + Y ^ 2 + Z ^ 2) * X - X * (X ^ 2 + Y ^ 2 + Z ^ 2) = 0 := by
    have hX : X ^ 2 * X - X * X ^ 2 = 0 := by noncomm_ring
    calc (X ^ 2 + Y ^ 2 + Z ^ 2) * X - X * (X ^ 2 + Y ^ 2 + Z ^ 2)
        = (X ^ 2 * X - X * X ^ 2) + (Y ^ 2 * X - X * Y ^ 2) + (Z ^ 2 * X - X * Z ^ 2) := by
            noncomm_ring
      _ = 0 + -(c • (Y * Z + Z * Y)) + c • (Z * Y + Y * Z) := by rw [hX, h1, h2]
      _ = 0 := by rw [add_comm (Z * Y) (Y * Z)]; abel
  exact sub_eq_zero.mp hdiff

private lemma partialCasimir_commute_partialS_same (n k : ℕ) (α : Fin 3) :
    Commute (partialCasimir n k) (partialS n k α) := by
  have hC : partialCasimir n k =
      (1 / 4 : ℂ) • (partialS n k 0 ^ 2 + partialS n k 1 ^ 2 + partialS n k 2 ^ 2) := by
    unfold partialCasimir; rw [Fin.sum_univ_three]
    simp only [sq, smul_mul_smul_comm, ← smul_add]; congr 1; norm_num
  rw [hC]; refine Commute.smul_left ?_ (1 / 4 : ℂ)
  fin_cases α
  · exact casimir_comm_helper _ _ _ _ (partialS_comm_gen n k 0 1 2 pauli_comm_01)
      (partialS_comm_gen n k 2 0 1 pauli_comm_20)
  · have h := casimir_comm_helper _ _ _ _ (partialS_comm_gen n k 1 2 0 pauli_comm_12)
      (partialS_comm_gen n k 0 1 2 pauli_comm_01)
    have heq : partialS n k 0 ^ 2 + partialS n k 1 ^ 2 + partialS n k 2 ^ 2 =
        partialS n k 1 ^ 2 + partialS n k 2 ^ 2 + partialS n k 0 ^ 2 := by abel
    rwa [heq]
  · have h := casimir_comm_helper _ _ _ _ (partialS_comm_gen n k 2 0 1 pauli_comm_20)
      (partialS_comm_gen n k 1 2 0 pauli_comm_12)
    have heq : partialS n k 0 ^ 2 + partialS n k 1 ^ 2 + partialS n k 2 ^ 2 =
        partialS n k 2 ^ 2 + partialS n k 0 ^ 2 + partialS n k 1 ^ 2 := by abel
    rwa [heq]

private lemma partialCasimir_commute_partialS_total (n k : ℕ) (α : Fin 3) :
    Commute (partialCasimir n k) (partialS n n α) := by
  have hsplit : partialS n n α = partialS n k α +
      ∑ i ∈ Finset.univ.filter (fun i : Fin n => ¬ (i : ℕ) < k), onWire i (pauli α) := by
    unfold partialS
    have hfilt : Finset.univ.filter (fun i : Fin n => (i : ℕ) < n) = Finset.univ := by
      ext i; simp
    rw [hfilt]
    exact (Finset.sum_filter_add_sum_filter_not Finset.univ
      (fun i : Fin n => (i : ℕ) < k) (fun i => onWire i (pauli α))).symm
  rw [hsplit]
  refine (partialCasimir_commute_partialS_same n k α).add_right ?_
  refine Commute.sum_right _ _ _ fun i hi => ?_
  simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi
  unfold partialCasimir
  refine Commute.sum_left _ _ _ fun β _ => ?_
  refine ((Commute.sum_left _ _ _ fun j hj => ?_).smul_left (1 / 2 : ℂ)).pow_left 2
  simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj
  have hji : j ≠ i := fun h => hi (by subst h; exact hj)
  exact onWire_commute_of_ne hji (pauli β) (pauli α)

private noncomputable def sz (n : ℕ) : Matrix (Qubits n) (Qubits n) ℂ :=
  (1 / 2 : ℂ) • partialS n n 2

private noncomputable def sPlus (n : ℕ) : Matrix (Qubits n) (Qubits n) ℂ :=
  (1 / 2 : ℂ) • (partialS n n 0 + Complex.I • partialS n n 1)

private noncomputable def sMinus (n : ℕ) : Matrix (Qubits n) (Qubits n) ℂ :=
  (1 / 2 : ℂ) • (partialS n n 0 - Complex.I • partialS n n 1)

private lemma sPlus_conjTranspose (n : ℕ) : (sPlus n)ᴴ = sMinus n := by
  unfold sPlus sMinus
  rw [Matrix.conjTranspose_smul, Matrix.conjTranspose_add, Matrix.conjTranspose_smul,
    partialS_isHermitian n n 0, partialS_isHermitian n n 1]
  have hhalf : star (1 / 2 : ℂ) = (1 / 2 : ℂ) := by simp
  have hI : star Complex.I = -Complex.I := by simp
  rw [hhalf, hI, neg_smul, ← sub_eq_add_neg]

private lemma sMinus_conjTranspose (n : ℕ) : (sMinus n)ᴴ = sPlus n := by
  rw [← sPlus_conjTranspose, Matrix.conjTranspose_conjTranspose]

private lemma partialCasimir_commute_sMinus (n k : ℕ) :
    Commute (partialCasimir n k) (sMinus n) := by
  unfold sMinus
  exact ((partialCasimir_commute_partialS_total n k 0).sub_right
    ((partialCasimir_commute_partialS_total n k 1).smul_right Complex.I)).smul_right (1 / 2 : ℂ)

private lemma commute_partialS_of_mem_exchangeLie {n : ℕ}
    {M : Matrix (Qubits n) (Qubits n) ℂ} (hM : Complex.I • M ∈ exchangeLie n) (α : Fin 3) :
    Commute M (partialS n n α) := by
  have hc := (exchange_commute_collective n).2.2.2 (Complex.I • M) hM α
  change (Complex.I • M) * partialS n n α = partialS n n α * (Complex.I • M) at hc
  rw [smul_mul_assoc, mul_smul_comm] at hc
  exact smul_right_injective _ Complex.I_ne_zero hc

private lemma commute_partialCasimir_of_mem_exchangeLie {n : ℕ}
    {M : Matrix (Qubits n) (Qubits n) ℂ} (hM : Complex.I • M ∈ exchangeLie n) :
    Commute M (partialCasimir n n) := by
  unfold partialCasimir
  refine Commute.sum_right _ _ _ fun α _ => ?_
  exact ((commute_partialS_of_mem_exchangeLie hM α).smul_right (1 / 2 : ℂ)).pow_right 2

private lemma commute_sMinus_of_mem_exchangeLie {n : ℕ}
    {M : Matrix (Qubits n) (Qubits n) ℂ} (hM : Complex.I • M ∈ exchangeLie n) :
    Commute M (sMinus n) := by
  unfold sMinus
  exact ((commute_partialS_of_mem_exchangeLie hM 0).sub_right
    ((commute_partialS_of_mem_exchangeLie hM 1).smul_right Complex.I)).smul_right (1 / 2 : ℂ)

private lemma sz_mul_sMinus (n : ℕ) : sz n * sMinus n = sMinus n * (sz n - 1) := by
  unfold sz sMinus
  set X := partialS n n 0
  set Y := partialS n n 1
  set Z := partialS n n 2
  have hZX : Z * X - X * Z = (2 * Complex.I) • Y := partialS_comm_gen n n 2 0 1 pauli_comm_20
  have hZY : Z * Y - Y * Z = -(2 * Complex.I) • X := by
    have := congrArg Neg.neg (partialS_comm_gen n n 1 2 0 pauli_comm_12)
    simpa [sub_eq_add_neg, add_comm, neg_smul] using this
  have hcomm : Z * (X - Complex.I • Y) - (X - Complex.I • Y) * Z = (-2 : ℂ) • (X - Complex.I • Y) := by
    have hstep1 : Z * (X - Complex.I • Y) - (X - Complex.I • Y) * Z =
        (Z * X - X * Z) - Complex.I • (Z * Y - Y * Z) := by
      simp only [mul_sub, sub_mul, mul_smul_comm, smul_mul_assoc, smul_sub]; abel
    rw [hstep1, hZX, hZY, smul_smul, smul_sub, smul_smul]
    have h1 : Complex.I * -(2 * Complex.I) = 2 := by
      calc Complex.I * -(2 * Complex.I) = -2 * (Complex.I * Complex.I) := by ring
        _ = -2 * (-1) := by rw [Complex.I_mul_I]
        _ = 2 := by ring
    have h2 : (-2 : ℂ) * Complex.I = -(2 * Complex.I) := by ring
    rw [h1, h2, neg_smul, neg_smul]; abel
  have hscaled := congrArg ((1 / 4 : ℂ) • ·) hcomm
  have hlhs : (1 / 4 : ℂ) • (Z * (X - Complex.I • Y) - (X - Complex.I • Y) * Z) =
      (1 / 2 : ℂ) • Z * ((1 / 2 : ℂ) • (X - Complex.I • Y)) -
      (1 / 2 : ℂ) • (X - Complex.I • Y) * ((1 / 2 : ℂ) • Z) := by
    rw [smul_sub, smul_mul_smul_comm, smul_mul_smul_comm]; norm_num
  have hrhs : (1 / 4 : ℂ) • ((-2 : ℂ) • (X - Complex.I • Y)) =
      -((1 / 2 : ℂ) • (X - Complex.I • Y)) := by
    rw [smul_smul, ← neg_smul]; congr 1; norm_num
  rw [hlhs, hrhs] at hscaled
  rw [mul_sub, mul_one, sub_eq_iff_eq_add.mp hscaled]; abel

private lemma sPlus_mul_sMinus_sub (n : ℕ) :
    sPlus n * sMinus n - sMinus n * sPlus n = (2 : ℂ) • sz n := by
  unfold sPlus sMinus sz
  set X := partialS n n 0
  set Y := partialS n n 1
  set Z := partialS n n 2
  have hXY : X * Y - Y * X = (2 * Complex.I) • Z := partialS_comm_gen n n 0 1 2 pauli_comm_01
  rw [smul_mul_smul_comm, smul_mul_smul_comm, ← smul_sub]
  have h1 : (X + Complex.I • Y) * (X - Complex.I • Y) -
      (X - Complex.I • Y) * (X + Complex.I • Y) = (-2 * Complex.I) • (X * Y - Y * X) := by
    simp only [add_mul, mul_sub, sub_mul, mul_add, mul_smul_comm, smul_mul_assoc, smul_sub,
      smul_add]
    have hc : (-2 * Complex.I : ℂ) = -(Complex.I + Complex.I) := by ring
    rw [hc, neg_smul, neg_smul, add_smul, add_smul]; abel
  rw [h1, hXY, smul_smul, smul_smul, smul_smul]
  congr 1
  calc (1 / 2 : ℂ) * (1 / 2) * (-2 * Complex.I) * (2 * Complex.I)
      = -(Complex.I * Complex.I) := by ring
    _ = -(-1) := by rw [Complex.I_mul_I]
    _ = 2 * (1 / 2) := by norm_num

private lemma sMinus_mul_sPlus (n : ℕ) :
    sMinus n * sPlus n = partialCasimir n n - sz n ^ 2 - sz n := by
  unfold sMinus sPlus sz partialCasimir
  rw [Fin.sum_univ_three]
  set X := partialS n n 0
  set Y := partialS n n 1
  set Z := partialS n n 2
  have hXY : X * Y - Y * X = (2 * Complex.I) • Z := partialS_comm_gen n n 0 1 2 pauli_comm_01
  have hI2 : Complex.I * Complex.I = -1 := Complex.I_mul_I
  have hexp : (X - Complex.I • Y) * (X + Complex.I • Y) =
      X ^ 2 + Y ^ 2 + Complex.I • (X * Y - Y * X) := by
    simp only [sub_mul, mul_add, mul_smul_comm, smul_mul_assoc, smul_smul, hI2, neg_smul, one_smul,
      sq, smul_sub]; abel
  rw [smul_mul_smul_comm, hexp, hXY, smul_smul]
  have hII : Complex.I * (2 * Complex.I) = -2 := by
    calc Complex.I * (2 * Complex.I) = 2 * (Complex.I * Complex.I) := by ring
      _ = 2 * (-1) := by rw [hI2]
      _ = -2 := by ring
  rw [hII]
  have hsq : ∀ A : Matrix (Qubits n) (Qubits n) ℂ, ((1 / 2 : ℂ) • A) ^ 2 = (1 / 4 : ℂ) • A ^ 2 := by
    intro A; rw [sq, sq, smul_mul_smul_comm]; norm_num
  rw [hsq X, hsq Y, hsq Z]
  have hq : (1 / 2 : ℂ) * (1 / 2) = 1 / 4 := by norm_num
  rw [hq, smul_add, smul_add, smul_smul]
  have h2 : (1 / 4 : ℂ) * (-2) = -(1 / 2) := by norm_num
  rw [h2, neg_smul]; abel

private lemma mem_casimirEigenspace_iff {n k j2 : ℕ} {v : EuclideanSpace ℂ (Qubits n)} :
    v ∈ casimirEigenspace n k j2 ↔
      Matrix.toEuclideanLin (partialCasimir n k) v =
        (((j2 : ℂ) / 2) * ((j2 : ℂ) / 2 + 1)) • v := by
  simp only [casimirEigenspace, LinearMap.mem_ker, map_sub, map_smul, LinearMap.sub_apply,
    LinearMap.smul_apply, toEuclideanLin_one_apply, sub_eq_zero]

private lemma mem_szEigenspace_iff {n : ℕ} {m2 : ℤ} {v : EuclideanSpace ℂ (Qubits n)} :
    v ∈ szEigenspace n m2 ↔
      Matrix.toEuclideanLin (sz n) v = ((m2 : ℂ) / 2) • v := by
  simp only [szEigenspace, sz, LinearMap.mem_ker, map_sub, map_smul, LinearMap.sub_apply,
    LinearMap.smul_apply, toEuclideanLin_one_apply, sub_eq_zero]

private lemma mem_pathSpace_iff {n : ℕ} {p : Fin n → ℕ} {m2 : ℤ}
    {v : EuclideanSpace ℂ (Qubits n)} :
    v ∈ pathSpace p m2 ↔
      (∀ k : Fin n, Matrix.toEuclideanLin (partialCasimir n ((k : ℕ) + 1)) v =
        (((p k : ℂ) / 2) * ((p k : ℂ) / 2 + 1)) • v) ∧
      Matrix.toEuclideanLin (sz n) v = ((m2 : ℂ) / 2) • v := by
  simp only [pathSpace, Submodule.mem_inf, Submodule.mem_iInf, mem_casimirEigenspace_iff,
    mem_szEigenspace_iff]

private lemma casimirEigenspace_orthogonal (n k j2 j2' : ℕ) (hne : j2 ≠ j2') :
    casimirEigenspace n k j2 ⟂ casimirEigenspace n k j2' := by
  rw [Submodule.isOrtho_iff_inner_eq]
  intro u hu v hv
  have h1 := toEuclideanLin_hermitian_inner (partialCasimir_isHermitian n k) u v
  rw [mem_casimirEigenspace_iff.mp hu, mem_casimirEigenspace_iff.mp hv,
    inner_smul_left, inner_smul_right] at h1
  have hconj : starRingEnd ℂ (((j2 : ℂ) / 2) * ((j2 : ℂ) / 2 + 1)) =
      ((j2 : ℂ) / 2) * ((j2 : ℂ) / 2 + 1) := by
    have hreal : (((j2 : ℂ) / 2) * ((j2 : ℂ) / 2 + 1)) =
        ((((j2 : ℝ) / 2) * ((j2 : ℝ) / 2 + 1) : ℝ) : ℂ) := by push_cast; rfl
    rw [hreal, Complex.conj_ofReal]
  rw [hconj] at h1
  have hmul : (((j2 : ℂ) / 2) * ((j2 : ℂ) / 2 + 1) -
      ((j2' : ℂ) / 2) * ((j2' : ℂ) / 2 + 1)) * inner ℂ u v = 0 := by linear_combination h1
  have hneC : (((j2 : ℂ) / 2) * ((j2 : ℂ) / 2 + 1) -
      ((j2' : ℂ) / 2) * ((j2' : ℂ) / 2 + 1)) ≠ 0 := by
    intro h0
    have hf' : ((j2 : ℂ) - (j2' : ℂ)) * ((j2 : ℂ) + (j2' : ℂ) + 2) = 0 := by
      linear_combination 4 * h0
    rcases mul_eq_zero.mp hf' with hsub | hsum'
    · exact hne (Nat.cast_injective (sub_eq_zero.mp hsub))
    · have hre := congrArg Complex.re hsum'; simp at hre; linarith
  exact (mul_eq_zero.mp hmul).resolve_left hneC

private lemma sMinus_mem_dfs {n j2 : ℕ} {m2 : ℤ} {v : EuclideanSpace ℂ (Qubits n)}
    (hv : v ∈ dfs n j2 m2) :
    Matrix.toEuclideanLin (sMinus n) v ∈ dfs n j2 (m2 - 2) := by
  refine ⟨?_, ?_⟩
  · change Matrix.toEuclideanLin (sMinus n) v ∈ casimirEigenspace n n j2
    rw [mem_casimirEigenspace_iff, ← toEuclideanLin_mul_apply, (partialCasimir_commute_sMinus n n).eq,
      toEuclideanLin_mul_apply, mem_casimirEigenspace_iff.mp hv.1, map_smul]
  · change Matrix.toEuclideanLin (sMinus n) v ∈ szEigenspace n (m2 - 2)
    rw [mem_szEigenspace_iff, ← toEuclideanLin_mul_apply, sz_mul_sMinus, toEuclideanLin_mul_apply,
      map_sub, LinearMap.sub_apply, toEuclideanLin_one_apply, mem_szEigenspace_iff.mp hv.2]
    have hsub : ((m2 : ℂ) / 2) • v - v = (((m2 - 2 : ℤ) : ℂ) / 2) • v := by
      have : (((m2 - 2 : ℤ) : ℂ) / 2) = (m2 : ℂ) / 2 - 1 := by push_cast; ring
      rw [this, sub_smul, one_smul]
    rw [hsub, map_smul]

private lemma sMinus_mem_casimirEigenspace {n k j : ℕ} {v : EuclideanSpace ℂ (Qubits n)}
    (hv : v ∈ casimirEigenspace n k j) :
    Matrix.toEuclideanLin (sMinus n) v ∈ casimirEigenspace n k j := by
  rw [mem_casimirEigenspace_iff] at hv ⊢
  rw [← toEuclideanLin_mul_apply, (partialCasimir_commute_sMinus n k).eq,
    toEuclideanLin_mul_apply, hv, map_smul]

private lemma sPlus_eq_zero_of_dfs_highest {n j2 : ℕ} {v : EuclideanSpace ℂ (Qubits n)}
    (hv : v ∈ dfs n j2 j2) :
    Matrix.toEuclideanLin (sPlus n) v = 0 := by
  have hcas := mem_casimirEigenspace_iff.mp hv.1
  have hsz := mem_szEigenspace_iff.mp hv.2
  simp only [Int.cast_natCast] at hsz
  have hinner : inner ℂ (Matrix.toEuclideanLin (sPlus n) v) (Matrix.toEuclideanLin (sPlus n) v) = 0 := by
    rw [inner_toEuclideanLin_left, sPlus_conjTranspose, ← toEuclideanLin_mul_apply, sMinus_mul_sPlus]
    have hsz2 : Matrix.toEuclideanLin (sz n ^ 2) v =
        (((j2 : ℂ) / 2) * ((j2 : ℂ) / 2)) • v := by
      rw [sq, toEuclideanLin_mul_apply, hsz, map_smul, hsz, smul_smul]
    simp only [map_sub, LinearMap.sub_apply, hcas, hsz2, hsz, ← sub_smul]
    have hzero : ((j2 : ℂ) / 2) * ((j2 : ℂ) / 2 + 1) -
        ((j2 : ℂ) / 2) * ((j2 : ℂ) / 2) - ((j2 : ℂ) / 2) = 0 := by ring
    rw [hzero, zero_smul, inner_zero_right]
  exact inner_self_eq_zero.mp hinner

private lemma ladder_mem_dfs {n j2 : ℕ} {v0 : EuclideanSpace ℂ (Qubits n)}
    (hv0 : v0 ∈ dfs n j2 j2) :
    ∀ r : ℕ, (Matrix.toEuclideanLin (sMinus n))^[r] v0 ∈ dfs n j2 ((j2 : ℤ) - 2 * (r : ℤ)) := by
  intro r
  induction r with
  | zero => simpa using hv0
  | succ r ih =>
    have hstep := sMinus_mem_dfs ih
    have heq : (j2 : ℤ) - 2 * (r : ℤ) - 2 = (j2 : ℤ) - 2 * ((r + 1 : ℕ) : ℤ) := by push_cast; ring
    rw [heq] at hstep
    simpa [Function.iterate_succ_apply'] using hstep

private lemma ladder_sPlus_dfs {n j2 : ℕ} {v0 : EuclideanSpace ℂ (Qubits n)}
    (hv0 : v0 ∈ dfs n j2 j2) :
    ∀ r : ℕ, Matrix.toEuclideanLin (sPlus n) ((Matrix.toEuclideanLin (sMinus n))^[r + 1] v0) =
      (((r + 1 : ℕ) : ℂ) * ((j2 : ℂ) - (r : ℂ))) •
        (Matrix.toEuclideanLin (sMinus n))^[r] v0 := by
  have hcomm : sPlus n * sMinus n = sMinus n * sPlus n + (2 : ℂ) • sz n :=
    sub_eq_iff_eq_add'.mp (sPlus_mul_sMinus_sub n)
  intro r
  induction r with
  | zero =>
    have hsp := sPlus_eq_zero_of_dfs_highest hv0
    have hsz := mem_szEigenspace_iff.mp hv0.2
    rw [Function.iterate_one, Function.iterate_zero_apply, ← toEuclideanLin_mul_apply, hcomm,
      map_add, map_smul, LinearMap.add_apply, LinearMap.smul_apply, toEuclideanLin_mul_apply,
      hsp, map_zero, zero_add, hsz, smul_smul]
    congr 1; push_cast; ring
  | succ r ih =>
    have hsz := mem_szEigenspace_iff.mp (ladder_mem_dfs hv0 (r + 1)).2
    rw [Function.iterate_succ_apply' (Matrix.toEuclideanLin (sMinus n)) (r + 1),
      ← toEuclideanLin_mul_apply, hcomm, map_add, map_smul, LinearMap.add_apply,
      LinearMap.smul_apply, toEuclideanLin_mul_apply, ih, map_smul, hsz, smul_smul]
    have hstep : Matrix.toEuclideanLin (sMinus n) ((Matrix.toEuclideanLin (sMinus n))^[r] v0) =
        (Matrix.toEuclideanLin (sMinus n))^[r + 1] v0 :=
      (Function.iterate_succ_apply' _ r v0).symm
    rw [hstep, ← add_smul]
    congr 1; push_cast; ring

private noncomputable def ladderFactor (j2 r : ℕ) : ℝ :=
  ∏ t ∈ Finset.range r, (((t + 1 : ℕ) : ℝ) * ((j2 : ℝ) - (t : ℝ)))

private lemma ladderFactor_pos {j2 r : ℕ} (hr : r ≤ j2) : 0 < ladderFactor j2 r := by
  unfold ladderFactor
  refine Finset.prod_pos fun t ht => ?_
  have htr : t < r := Finset.mem_range.mp ht
  have h1 : (0 : ℝ) < ((t + 1 : ℕ) : ℝ) := by positivity
  have h2 : (0 : ℝ) < (j2 : ℝ) - (t : ℝ) := by
    have : (t : ℝ) < (j2 : ℝ) := Nat.cast_lt.mpr (by omega)
    linarith
  exact mul_pos h1 h2

private lemma inner_ladder_dfs {n j2 : ℕ} {v w : EuclideanSpace ℂ (Qubits n)}
    (hv : v ∈ dfs n j2 j2) (hw : w ∈ dfs n j2 j2) :
    ∀ r : ℕ, inner ℂ ((Matrix.toEuclideanLin (sMinus n))^[r] v)
        ((Matrix.toEuclideanLin (sMinus n))^[r] w) =
      (ladderFactor j2 r : ℂ) * inner ℂ v w := by
  intro r
  induction r with
  | zero => simp [ladderFactor]
  | succ r ih =>
    rw [Function.iterate_succ_apply' (Matrix.toEuclideanLin (sMinus n)) r v,
      inner_toEuclideanLin_left, sMinus_conjTranspose, ladder_sPlus_dfs hw r,
      inner_smul_right, ih]
    simp only [ladderFactor, Finset.prod_range_succ, Complex.ofReal_mul]
    push_cast; ring

private lemma ladderSteps_spec {j2 : ℕ} {m2 : ℤ} (hm2 : LegalM j2 m2) :
    ∃ r : ℕ, r ≤ j2 ∧ (j2 : ℤ) - 2 * (r : ℤ) = m2 := by
  obtain ⟨k, hk⟩ := hm2.2
  have ⟨h1, h2⟩ := abs_le.mp hm2.1
  refine ⟨k.toNat, by omega, by omega⟩

private noncomputable def ladderMap (n j2 r : ℕ) :
    EuclideanSpace ℂ (Qubits n) →ₗ[ℂ] EuclideanSpace ℂ (Qubits n) :=
  ((Real.sqrt (ladderFactor j2 r)⁻¹ : ℝ) : ℂ) • (Matrix.toEuclideanLin (sMinus n)) ^ r

private lemma ladderMap_apply (n j2 r : ℕ) (v : EuclideanSpace ℂ (Qubits n)) :
    ladderMap n j2 r v =
      ((Real.sqrt (ladderFactor j2 r)⁻¹ : ℝ) : ℂ) • (Matrix.toEuclideanLin (sMinus n))^[r] v := by
  simp only [ladderMap, LinearMap.smul_apply, Module.End.pow_apply]

private lemma ladderMap_inner {n j2 r : ℕ} (hr : r ≤ j2) {v w : EuclideanSpace ℂ (Qubits n)}
    (hv : v ∈ dfs n j2 j2) (hw : w ∈ dfs n j2 j2) :
    inner ℂ (ladderMap n j2 r v) (ladderMap n j2 r w) = inner ℂ v w := by
  rw [ladderMap_apply, ladderMap_apply, inner_smul_left, inner_smul_right,
    inner_ladder_dfs hv hw r, Complex.conj_ofReal]
  have hpos : 0 < ladderFactor j2 r := ladderFactor_pos hr
  have hsq : Real.sqrt (ladderFactor j2 r)⁻¹ * Real.sqrt (ladderFactor j2 r)⁻¹ * ladderFactor j2 r = 1 := by
    rw [Real.mul_self_sqrt (inv_nonneg.mpr hpos.le), inv_mul_cancel₀ hpos.ne']
  have hsqC : ((Real.sqrt (ladderFactor j2 r)⁻¹ : ℝ) : ℂ) *
      ((Real.sqrt (ladderFactor j2 r)⁻¹ : ℝ) : ℂ) * (ladderFactor j2 r : ℂ) = 1 := by
    exact_mod_cast hsq
  calc ((Real.sqrt (ladderFactor j2 r)⁻¹ : ℝ) : ℂ) *
        (((Real.sqrt (ladderFactor j2 r)⁻¹ : ℝ) : ℂ) * ((ladderFactor j2 r : ℂ) * inner ℂ v w))
      = (((Real.sqrt (ladderFactor j2 r)⁻¹ : ℝ) : ℂ) *
          ((Real.sqrt (ladderFactor j2 r)⁻¹ : ℝ) : ℂ) * (ladderFactor j2 r : ℂ)) * inner ℂ v w := by ring
    _ = 1 * inner ℂ v w := by rw [hsqC]
    _ = inner ℂ v w := one_mul _

private lemma ladderMap_commute_exchangeLie {n j2 r : ℕ}
    {M : Matrix (Qubits n) (Qubits n) ℂ} (hM : Complex.I • M ∈ exchangeLie n)
    (v : EuclideanSpace ℂ (Qubits n)) :
    Matrix.toEuclideanLin M (ladderMap n j2 r v) = ladderMap n j2 r (Matrix.toEuclideanLin M v) := by
  rw [ladderMap_apply, ladderMap_apply, map_smul]
  congr 1
  induction r with
  | zero => rfl
  | succ r ih =>
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply',
      ← toEuclideanLin_mul_apply, (commute_sMinus_of_mem_exchangeLie hM).eq,
      toEuclideanLin_mul_apply, ih]

private lemma ladderMap_mem_pathSpace {n j2 r : ℕ} {p : Fin n → ℕ}
    {v : EuclideanSpace ℂ (Qubits n)} (hv : v ∈ pathSpace p (j2 : ℤ)) :
    ladderMap n j2 r v ∈ pathSpace p ((j2 : ℤ) - 2 * (r : ℤ)) := by
  rw [ladderMap_apply]
  refine Submodule.smul_mem _ _ ?_
  induction r with
  | zero => simpa using hv
  | succ r ih =>
    have hstep : Matrix.toEuclideanLin (sMinus n) ((Matrix.toEuclideanLin (sMinus n))^[r] v) ∈
        pathSpace p ((j2 : ℤ) - 2 * (r : ℤ) - 2) := by
      rw [mem_pathSpace_iff] at ih ⊢
      refine ⟨fun k => ?_, ?_⟩
      · rw [← toEuclideanLin_mul_apply, (partialCasimir_commute_sMinus n ((k : ℕ) + 1)).eq,
          toEuclideanLin_mul_apply, ih.1 k, map_smul]
      · rw [← toEuclideanLin_mul_apply, sz_mul_sMinus, toEuclideanLin_mul_apply, map_sub,
          LinearMap.sub_apply, toEuclideanLin_one_apply, ih.2]
        have hsub : ((((j2 : ℤ) - 2 * (r : ℤ) : ℤ) : ℂ) / 2) • ((Matrix.toEuclideanLin (sMinus n))^[r] v) -
            (Matrix.toEuclideanLin (sMinus n))^[r] v =
            ((((j2 : ℤ) - 2 * (r : ℤ) - 2 : ℤ) : ℂ) / 2) • ((Matrix.toEuclideanLin (sMinus n))^[r] v) := by
          have : (((j2 : ℤ) - 2 * (r : ℤ) - 2 : ℤ) : ℂ) / 2 =
              (((j2 : ℤ) - 2 * (r : ℤ) : ℤ) : ℂ) / 2 - 1 := by push_cast; ring
          rw [this, sub_smul, one_smul]
        rw [hsub, map_smul]
    have heq : (j2 : ℤ) - 2 * (r : ℤ) - 2 = (j2 : ℤ) - 2 * ((r + 1 : ℕ) : ℤ) := by push_cast; ring
    rw [heq] at hstep
    simpa [Function.iterate_succ_apply'] using hstep

/-! ### Part 3: Lifting, `embed`, and Clebsch–Gordan isometries `phiB` and `phiT` -/

private def snocBits {m : ℕ} (x : Qubits m) (b : Bool) : Qubits (m + 1) :=
  Fin.snoc (α := fun _ => Bool) x b

private def splitQubits (m : ℕ) : Qubits (m + 1) ≃ Qubits m × Bool where
  toFun x := (Fin.init x, x (Fin.last m))
  invFun p := snocBits p.1 p.2
  left_inv x := Fin.snoc_init_self x
  right_inv p := Prod.ext (by ext i; simp [Fin.init, snocBits]) (by simp [snocBits])

private def lift {m : ℕ} (M : Matrix (Qubits m) (Qubits m) ℂ) :
    Matrix (Qubits (m + 1)) (Qubits (m + 1)) ℂ :=
  Matrix.of fun x y => if x (Fin.last m) = y (Fin.last m) then M (Fin.init x) (Fin.init y) else 0

private noncomputable def embed {m : ℕ} (b : Bool) :
    EuclideanSpace ℂ (Qubits m) →ₗ[ℂ] EuclideanSpace ℂ (Qubits (m + 1)) where
  toFun ψ := WithLp.toLp 2 (fun x : Qubits (m + 1) => if x (Fin.last m) = b then ψ (Fin.init x) else 0)
  map_add' ψ φ := by ext x; simp only [PiLp.add_apply]; split_ifs <;> simp
  map_smul' c ψ := by ext x; simp only [PiLp.smul_apply, RingHom.id_apply]; split_ifs <;> simp

private lemma embed_apply {m : ℕ} (b : Bool) (ψ : EuclideanSpace ℂ (Qubits m)) (x : Qubits (m + 1)) :
    embed b ψ x = if x (Fin.last m) = b then ψ (Fin.init x) else 0 := rfl

private lemma inner_embed_same {m : ℕ} (b : Bool) (ψ φ : EuclideanSpace ℂ (Qubits m)) :
    inner ℂ (embed b ψ) (embed b φ) = inner ℂ ψ φ := by
  simp only [EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Pi.star_apply, embed_apply]
  have heq :
      ∑ x : Qubits (m + 1),
        (if x (Fin.last m) = b then φ (Fin.init x) else 0) *
          star (if x (Fin.last m) = b then ψ (Fin.init x) else 0) =
      ∑ p : Qubits m × Bool,
        (if p.2 = b then φ p.1 else 0) * star (if p.2 = b then ψ p.1 else 0) :=
    Fintype.sum_equiv (splitQubits m) _ _ (fun _ => rfl)
  rw [heq, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun z _ => ?_
  cases b <;> simp

private lemma inner_embed_ne {m : ℕ} {b b' : Bool} (hne : b ≠ b')
    (ψ φ : EuclideanSpace ℂ (Qubits m)) :
    inner ℂ (embed b ψ) (embed b' φ) = 0 := by
  simp only [EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Pi.star_apply, embed_apply]
  refine Finset.sum_eq_zero fun x _ => ?_
  by_cases h1 : x (Fin.last m) = b'
  · rw [if_pos h1, if_neg (by rw [h1]; exact hne.symm)]; simp
  · rw [if_neg h1, zero_mul]

private lemma lift_embed {m : ℕ} (M : Matrix (Qubits m) (Qubits m) ℂ) (b : Bool)
    (ψ : EuclideanSpace ℂ (Qubits m)) :
    Matrix.toEuclideanLin (lift M) (embed b ψ) = embed b (Matrix.toEuclideanLin M ψ) := by
  ext x
  simp only [Matrix.toLpLin_apply, Matrix.mulVec, dotProduct, lift, Matrix.of_apply, embed_apply]
  have heq :
      ∑ y : Qubits (m + 1),
        (if x (Fin.last m) = y (Fin.last m) then M (Fin.init x) (Fin.init y) else 0) *
          (if y (Fin.last m) = b then ψ (Fin.init y) else 0) =
      ∑ p : Qubits m × Bool,
        (if x (Fin.last m) = p.2 then M (Fin.init x) p.1 else 0) *
          (if p.2 = b then ψ p.1 else 0) :=
    Fintype.sum_equiv (splitQubits m) _ _ (fun _ => rfl)
  rw [heq, Fintype.sum_prod_type]
  by_cases hx : x (Fin.last m) = b
  · rw [if_pos hx]
    refine Finset.sum_congr rfl fun z _ => ?_
    rw [hx]; cases b <;> simp
  · rw [if_neg hx]
    refine Finset.sum_eq_zero fun z _ => ?_
    cases hb : b <;> cases hxl : x (Fin.last m) <;> simp_all

private lemma lift_add {m : ℕ} (A B : Matrix (Qubits m) (Qubits m) ℂ) :
    lift (A + B) = lift A + lift B := by
  ext x y; simp only [lift, Matrix.of_apply, Matrix.add_apply]; split_ifs <;> simp

private lemma lift_smul {m : ℕ} (c : ℂ) (A : Matrix (Qubits m) (Qubits m) ℂ) :
    lift (c • A) = c • lift A := by
  ext x y; simp only [lift, Matrix.of_apply, Matrix.smul_apply, smul_eq_mul]; split_ifs <;> simp

private lemma lift_mul {m : ℕ} (A B : Matrix (Qubits m) (Qubits m) ℂ) :
    lift (A * B) = lift A * lift B := by
  ext x y
  simp only [lift, Matrix.mul_apply, Matrix.of_apply]
  have heq :
      ∑ z : Qubits (m + 1),
        (if x (Fin.last m) = z (Fin.last m) then A (Fin.init x) (Fin.init z) else 0) *
          (if z (Fin.last m) = y (Fin.last m) then B (Fin.init z) (Fin.init y) else 0) =
      ∑ p : Qubits m × Bool,
        (if x (Fin.last m) = p.2 then A (Fin.init x) p.1 else 0) *
          (if p.2 = y (Fin.last m) then B p.1 (Fin.init y) else 0) :=
    Fintype.sum_equiv (splitQubits m) _ _ (fun _ => rfl)
  rw [heq, Fintype.sum_prod_type]
  by_cases hxy : x (Fin.last m) = y (Fin.last m)
  · rw [if_pos hxy]
    refine Finset.sum_congr rfl fun z _ => ?_
    rw [hxy]; cases y (Fin.last m) <;> simp
  · rw [if_neg hxy]
    symm
    refine Finset.sum_eq_zero fun z _ => ?_
    cases hx : x (Fin.last m) <;> cases hy : y (Fin.last m) <;> simp_all

private lemma lift_isHermitian {m : ℕ} {A : Matrix (Qubits m) (Qubits m) ℂ}
    (hA : A.IsHermitian) : (lift A).IsHermitian := by
  change (lift A)ᴴ = lift A
  ext x y
  simp only [Matrix.conjTranspose_apply, lift, Matrix.of_apply]
  by_cases h : x (Fin.last m) = y (Fin.last m)
  · rw [if_pos h.symm, if_pos h]
    simpa [Matrix.conjTranspose_apply] using congrFun (congrFun hA (Fin.init x)) (Fin.init y)
  · rw [if_neg (Ne.symm h), if_neg h, star_zero]

private lemma lift_exchange {m : ℕ} (a b : Fin m) :
    lift (exchange a b) = exchange a.castSucc b.castSucc := by
  ext x y
  simp only [lift, exchange, Matrix.of_apply]
  have hiff : (x (Fin.last m) = y (Fin.last m) ∧ Fin.init x = Fin.init y ∘ Equiv.swap a b) ↔
      x = y ∘ Equiv.swap a.castSucc b.castSucc := by
    constructor
    · rintro ⟨hlast, hinit⟩; ext i
      refine Fin.lastCases ?_ (fun j => ?_) i
      · simp only [Function.comp_apply]
        rw [Equiv.swap_apply_of_ne_of_ne (Fin.castSucc_lt_last a).ne' (Fin.castSucc_lt_last b).ne']
        exact hlast
      · have hj := congrFun hinit j
        simp only [Fin.init, Function.comp_apply] at hj ⊢
        rw [hj]
        by_cases hja : j = a
        · subst hja; simp
        · by_cases hjb : j = b
          · subst hjb; simp
          · have h1 : j.castSucc ≠ a.castSucc := fun h => hja (Fin.castSucc_inj.mp h)
            have h2 : j.castSucc ≠ b.castSucc := fun h => hjb (Fin.castSucc_inj.mp h)
            simp [Equiv.swap_apply_of_ne_of_ne hja hjb, Equiv.swap_apply_of_ne_of_ne h1 h2]
    · intro h; refine ⟨?_, ?_⟩
      · have hl := congrFun h (Fin.last m)
        simp only [Function.comp_apply] at hl
        rwa [Equiv.swap_apply_of_ne_of_ne (Fin.castSucc_lt_last a).ne' (Fin.castSucc_lt_last b).ne'] at hl
      · ext j
        have hj := congrFun h j.castSucc
        simp only [Fin.init, Function.comp_apply] at hj ⊢
        rw [hj]
        by_cases hja : j = a
        · subst hja; simp
        · by_cases hjb : j = b
          · subst hjb; simp
          · have h1 : j.castSucc ≠ a.castSucc := fun h => hja (Fin.castSucc_inj.mp h)
            have h2 : j.castSucc ≠ b.castSucc := fun h => hjb (Fin.castSucc_inj.mp h)
            simp [Equiv.swap_apply_of_ne_of_ne hja hjb, Equiv.swap_apply_of_ne_of_ne h1 h2]
  by_cases h1 : x (Fin.last m) = y (Fin.last m)
  · by_cases h2 : Fin.init x = Fin.init y ∘ Equiv.swap a b
    · rw [if_pos h1, if_pos h2, if_pos (hiff.mp ⟨h1, h2⟩)]
    · rw [if_pos h1, if_neg h2, if_neg (fun hc => h2 (hiff.mpr hc).2)]
  · rw [if_neg h1, if_neg (fun hc => h1 (hiff.mpr hc).1)]

private lemma lift_mem_exchangeLie {m : ℕ} {A : Matrix (Qubits m) (Qubits m) ℂ}
    (hA : Complex.I • A ∈ exchangeLie m) :
    Complex.I • lift A ∈ exchangeLie (m + 1) := by
  let φ : LieHom ℝ (Matrix (Qubits m) (Qubits m) ℂ) (Matrix (Qubits (m + 1)) (Qubits (m + 1)) ℂ) :=
    { toFun := lift
      map_add' := lift_add
      map_smul' := fun r M => by
        change lift ((r : ℂ) • M) = (r : ℂ) • lift M
        exact lift_smul (r : ℂ) M
      map_lie' := fun {X Y} => by
        change lift (X * Y - Y * X) = lift X * lift Y - lift Y * lift X
        rw [sub_eq_add_neg, lift_add, ← neg_one_smul ℂ, lift_smul, neg_one_smul, ← sub_eq_add_neg,
          lift_mul, lift_mul] }
  have hle : exchangeLie m ≤ (exchangeLie (m + 1)).comap φ := by
    rw [exchangeLie, LieSubalgebra.lieSpan_le]
    rintro _ ⟨a, b, hab, rfl⟩
    change lift (Complex.I • exchange a b) ∈ exchangeLie (m + 1)
    rw [lift_smul, lift_exchange]
    exact LieSubalgebra.subset_lieSpan ⟨a.castSucc, b.castSucc,
      fun h => hab (Fin.castSucc_inj.mp h), rfl⟩
  rw [← lift_smul]
  exact hle hA

private lemma lift_onWire {m : ℕ} (i : Fin m) (A : Matrix Bool Bool ℂ) :
    lift (onWire i A) = onWire i.castSucc A := by
  ext x y
  simp only [lift, onWire, Matrix.of_apply]
  have hiff : (x (Fin.last m) = y (Fin.last m) ∧ ∀ k : Fin m, k ≠ i → Fin.init x k = Fin.init y k) ↔
      ∀ k : Fin (m + 1), k ≠ i.castSucc → x k = y k := by
    constructor
    · rintro ⟨hl, hi⟩ k
      refine Fin.lastCases (fun _ => hl) (fun j hj => ?_) k
      exact hi j (fun h => hj (by rw [h]))
    · intro h
      refine ⟨h (Fin.last m) (Fin.castSucc_lt_last i).ne', fun j hj => ?_⟩
      exact h j.castSucc (fun hc => hj (Fin.castSucc_inj.mp hc))
  by_cases h1 : x (Fin.last m) = y (Fin.last m)
  · by_cases h2 : ∀ k : Fin m, k ≠ i → Fin.init x k = Fin.init y k
    · rw [if_pos h1, if_pos h2, if_pos (hiff.mp ⟨h1, h2⟩)]; rfl
    · rw [if_pos h1, if_neg h2, if_neg (fun hc => h2 (hiff.mpr hc).2)]
  · rw [if_neg h1, if_neg (fun hc => h1 (hiff.mpr hc).1)]

private lemma lift_partialS {m k : ℕ} (hk : k ≤ m) (α : Fin 3) :
    lift (partialS m k α) = partialS (m + 1) k α := by
  unfold partialS
  have hsum : ∀ (s : Finset (Fin m)) (f : Fin m → Matrix (Qubits m) (Qubits m) ℂ),
      lift (∑ i ∈ s, f i) = ∑ i ∈ s, lift (f i) := by
    intro s f
    induction s using Finset.induction_on with
    | empty => ext x y; simp [lift]
    | insert a s ha ih => rw [Finset.sum_insert ha, Finset.sum_insert ha, lift_add, ih]
  rw [hsum]
  refine Finset.sum_nbij (fun i : Fin m => i.castSucc) ?_ ?_ ?_ ?_
  · intro i hi
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Fin.val_castSucc] at hi ⊢; exact hi
  · intro a _ b _ h; exact Fin.castSucc_inj.mp h
  · intro j hj
    simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and] at hj
    refine ⟨⟨j.1, by omega⟩, ?_, by ext; simp⟩
    simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and]; exact hj
  · intro i _; exact lift_onWire i (pauli α)

private lemma lift_partialCasimir {m k : ℕ} (hk : k ≤ m) :
    lift (partialCasimir m k) = partialCasimir (m + 1) k := by
  unfold partialCasimir
  rw [Fin.sum_univ_three, Fin.sum_univ_three, lift_add, lift_add]
  simp only [sq, lift_mul, lift_smul, lift_partialS hk]

private lemma partialS_succ_split (m : ℕ) (α : Fin 3) :
    partialS (m + 1) (m + 1) α = lift (partialS m m α) + onWire (Fin.last m) (pauli α) := by
  rw [lift_partialS (le_refl m)]
  unfold partialS
  have hfilt1 : Finset.univ.filter (fun i : Fin (m + 1) => (i : ℕ) < m + 1) = Finset.univ := by
    ext i; simp only [Finset.mem_filter, Finset.mem_univ, true_and, iff_true]; exact i.isLt
  have hfilt2 : Finset.univ.filter (fun i : Fin (m + 1) => (i : ℕ) < m) =
      Finset.univ.erase (Fin.last m) := by
    ext i
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, and_true, Finset.mem_erase, ne_eq,
      Fin.ext_iff, Fin.val_last]
    have hi : (i : ℕ) < m + 1 := i.isLt
    constructor <;> intro h <;> omega
  rw [hfilt1, hfilt2, Finset.sum_erase_add _ _ (Finset.mem_univ _)]

private lemma onWire_last_embed {m : ℕ} (A : Matrix Bool Bool ℂ) (b : Bool)
    (ψ : EuclideanSpace ℂ (Qubits m)) :
    Matrix.toEuclideanLin (onWire (Fin.last m) A) (embed b ψ) =
      A false b • embed false ψ + A true b • embed true ψ := by
  ext x
  simp only [Matrix.toLpLin_apply, Matrix.mulVec, dotProduct, onWire, Matrix.of_apply,
    PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, embed_apply]
  have heq :
      ∑ y : Qubits (m + 1),
        (if ∀ k, k ≠ Fin.last m → x k = y k then A (x (Fin.last m)) (y (Fin.last m)) else 0) *
          (if y (Fin.last m) = b then ψ (Fin.init y) else 0) =
      A (x (Fin.last m)) b * ψ (Fin.init x) := by
    let y0 : Qubits (m + 1) := snocBits (Fin.init x) b
    rw [Finset.sum_eq_single y0]
    · have h1 : ∀ k, k ≠ Fin.last m → x k = y0 k := fun k =>
        Fin.lastCases (fun h => absurd rfl h) (fun j _ => by simp [y0, snocBits, Fin.init]) k
      have h2 : y0 (Fin.last m) = b := by simp [y0, snocBits]
      have h3 : Fin.init y0 = Fin.init x := by ext i; simp [y0, snocBits, Fin.init]
      rw [if_pos h1, h2, if_pos rfl, h3]
    · intro y _ hy
      by_cases h1 : ∀ k, k ≠ Fin.last m → x k = y k
      · by_cases h2 : y (Fin.last m) = b
        · exfalso; apply hy; ext k
          refine Fin.lastCases ?_ (fun j => ?_) k
          · simp [y0, snocBits, h2]
          · simp [y0, snocBits, Fin.init, (h1 j.castSucc (Fin.castSucc_lt_last j).ne).symm]
        · simp [h2]
      · simp [h1]
    · intro h; exact absurd (Finset.mem_univ _) h
  rw [heq]
  cases x (Fin.last m) <;> simp

private lemma sz_embed {m : ℕ} (b : Bool) (ψ : EuclideanSpace ℂ (Qubits m)) :
    Matrix.toEuclideanLin (sz (m + 1)) (embed b ψ) =
      embed b (Matrix.toEuclideanLin (sz m) ψ) +
        (if b then (-1 / 2 : ℂ) else (1 / 2 : ℂ)) • embed b ψ := by
  have hsplit : sz (m + 1) = lift (sz m) + (1 / 2 : ℂ) • onWire (Fin.last m) (pauli 2) := by
    unfold sz; rw [lift_smul, ← smul_add, partialS_succ_split]
  rw [hsplit, map_add, map_smul, LinearMap.add_apply, LinearMap.smul_apply, lift_embed,
    onWire_last_embed]
  cases b
  · simp [pauli, pauliZ]
  · simp [pauli, pauliZ]; rw [neg_div, neg_smul, one_div]

private lemma sPlus_embed_false {m : ℕ} (ψ : EuclideanSpace ℂ (Qubits m)) :
    Matrix.toEuclideanLin (sPlus (m + 1)) (embed false ψ) =
      embed false (Matrix.toEuclideanLin (sPlus m) ψ) := by
  have hsplit : sPlus (m + 1) = lift (sPlus m) +
      (1 / 2 : ℂ) • (onWire (Fin.last m) (pauli 0) + Complex.I • onWire (Fin.last m) (pauli 1)) := by
    unfold sPlus
    rw [lift_smul, lift_add, lift_smul, partialS_succ_split m 0, partialS_succ_split m 1,
      smul_add, smul_add, smul_add, smul_add, smul_add, smul_add]
    abel
  rw [hsplit, map_add, map_smul, map_add, map_smul, LinearMap.add_apply, LinearMap.smul_apply,
    LinearMap.add_apply, LinearMap.smul_apply, lift_embed, onWire_last_embed, onWire_last_embed]
  simp only [pauli, Matrix.cons_val_zero, Matrix.cons_val_one,
    pauliX, pauliY, Matrix.of_apply, ↓reduceIte, Bool.true_eq_false,
    zero_smul, one_smul, zero_add, add_zero, smul_smul, Complex.I_mul_I, neg_one_smul,
    add_neg_cancel, smul_zero]

private lemma sPlus_embed_true {m : ℕ} (ψ : EuclideanSpace ℂ (Qubits m)) :
    Matrix.toEuclideanLin (sPlus (m + 1)) (embed true ψ) =
      embed true (Matrix.toEuclideanLin (sPlus m) ψ) + embed false ψ := by
  have hsplit : sPlus (m + 1) = lift (sPlus m) +
      (1 / 2 : ℂ) • (onWire (Fin.last m) (pauli 0) + Complex.I • onWire (Fin.last m) (pauli 1)) := by
    unfold sPlus
    rw [lift_smul, lift_add, lift_smul, partialS_succ_split m 0, partialS_succ_split m 1,
      smul_add, smul_add, smul_add, smul_add, smul_add, smul_add]
    abel
  rw [hsplit, map_add, map_smul, map_add, map_smul, LinearMap.add_apply, LinearMap.smul_apply,
    LinearMap.add_apply, LinearMap.smul_apply, lift_embed, onWire_last_embed, onWire_last_embed]
  simp only [pauli, Matrix.cons_val_zero, Matrix.cons_val_one,
    pauliX, pauliY, Matrix.of_apply, ↓reduceIte, Bool.false_eq_true,
    zero_smul, one_smul, add_zero, smul_smul, mul_neg, Complex.I_mul_I, neg_neg,
    ← two_smul ℂ (embed false ψ)]
  norm_num

private lemma mem_dfs_highest_of_sPlus_zero {n j2 : ℕ} {v : EuclideanSpace ℂ (Qubits n)}
    (hsp : Matrix.toEuclideanLin (sPlus n) v = 0)
    (hsz : Matrix.toEuclideanLin (sz n) v = ((j2 : ℂ) / 2) • v) :
    v ∈ dfs n j2 j2 := by
  refine ⟨?_, mem_szEigenspace_iff.mpr (by simpa using hsz)⟩
  change v ∈ casimirEigenspace n n j2
  rw [mem_casimirEigenspace_iff]
  have hcas : partialCasimir n n = sMinus n * sPlus n + sz n ^ 2 + sz n := by
    rw [sMinus_mul_sPlus]; abel
  rw [hcas, map_add, map_add, LinearMap.add_apply, LinearMap.add_apply,
    toEuclideanLin_mul_apply, hsp, map_zero, zero_add, sq, toEuclideanLin_mul_apply,
    hsz, map_smul, hsz, smul_smul, ← add_smul]
  congr 1; ring

private lemma lift_mem_casimirEigenspace_of_embed {m k j : ℕ} (hk : k ≤ m) (b : Bool)
    {v : EuclideanSpace ℂ (Qubits m)} (hv : v ∈ casimirEigenspace m k j) :
    embed b v ∈ casimirEigenspace (m + 1) k j := by
  rw [mem_casimirEigenspace_iff] at hv ⊢
  rw [← lift_partialCasimir hk, lift_embed, hv, map_smul]

private lemma lift_vanish_of_mem_sectorSet {m j j' : ℕ}
    {M : Matrix (Qubits m) (Qubits m) ℂ} (hM : M ∈ sectorSet m j) (hne : j' ≠ j)
    {ψ : EuclideanSpace ℂ (Qubits (m + 1))} (hψ : ψ ∈ casimirEigenspace (m + 1) m j') :
    Matrix.toEuclideanLin (lift M) ψ = 0 := by
  -- Decompose ψ = embed false (slice false ψ) + embed true (slice true ψ)
  let sf : EuclideanSpace ℂ (Qubits m) := WithLp.toLp 2 (fun x => ψ (snocBits x false))
  let st : EuclideanSpace ℂ (Qubits m) := WithLp.toLp 2 (fun x => ψ (snocBits x true))
  have hdecomp : ψ = embed false sf + embed true st := by
    ext x
    simp only [PiLp.add_apply, embed_apply, sf, st]
    have hx : snocBits (Fin.init x) (x (Fin.last m)) = x := Fin.snoc_init_self x
    cases hb : x (Fin.last m) <;> simp [← hb, hx]
  have hcas_split : ∀ (u : EuclideanSpace ℂ (Qubits m)) (b : Bool),
      Matrix.toEuclideanLin (partialCasimir (m + 1) m) (embed b u) =
        embed b (Matrix.toEuclideanLin (partialCasimir m m) u) := by
    intro u b; rw [← lift_partialCasimir (le_refl m), lift_embed]
  have hsf_mem : sf ∈ spinSector m j' := by
    rw [spinSector, mem_casimirEigenspace_iff]
    have h1 := mem_casimirEigenspace_iff.mp hψ
    rw [hdecomp, map_add, hcas_split, hcas_split, smul_add, ← map_smul, ← map_smul] at h1
    ext x
    have hx := congrFun (congrArg WithLp.ofLp h1) (snocBits x false)
    have hinit : Fin.init (snocBits x false) = x := by ext i; simp [Fin.init, snocBits]
    have hlast : snocBits x false (Fin.last m) = false := by simp [snocBits]
    simpa [embed_apply, hinit, hlast] using hx
  have hst_mem : st ∈ spinSector m j' := by
    rw [spinSector, mem_casimirEigenspace_iff]
    have h1 := mem_casimirEigenspace_iff.mp hψ
    rw [hdecomp, map_add, hcas_split, hcas_split, smul_add, ← map_smul, ← map_smul] at h1
    ext x
    have hx := congrFun (congrArg WithLp.ofLp h1) (snocBits x true)
    have hinit : Fin.init (snocBits x true) = x := by ext i; simp [Fin.init, snocBits]
    have hlast : snocBits x true (Fin.last m) = true := by simp [snocBits]
    simpa [embed_apply, hinit, hlast] using hx
  have hsf_orth : sf ∈ (spinSector m j)ᗮ := by
    rw [Submodule.mem_orthogonal]; intro u hu
    exact (Submodule.isOrtho_iff_inner_eq.mp (casimirEigenspace_orthogonal m m j j' hne.symm)) u hu sf hsf_mem
  have hst_orth : st ∈ (spinSector m j)ᗮ := by
    rw [Submodule.mem_orthogonal]; intro u hu
    exact (Submodule.isOrtho_iff_inner_eq.mp (casimirEigenspace_orthogonal m m j j' hne.symm)) u hu st hst_mem
  rw [hdecomp, map_add, lift_embed, lift_embed, hM.2.2.1 sf hsf_orth, hM.2.2.1 st hst_orth,
    map_zero, map_zero, add_zero]

/-! ### Part 4: Generic surjective-isometry lifting from `SectorUniversal m` -/

private lemma pathSpace_le_dfs {n : ℕ} (hn : 1 ≤ n) {p : Fin n → ℕ} {m2 : ℤ} :
    pathSpace p m2 ≤ dfs n (p ⟨n - 1, by omega⟩) m2 := by
  intro v hv
  refine ⟨?_, hv.2⟩
  have h1 := (mem_pathSpace_iff.mp hv).1 ⟨n - 1, by omega⟩
  have hn1 : (⟨n - 1, by omega⟩ : Fin n).1 + 1 = n := by dsimp; omega
  rw [hn1] at h1
  exact mem_casimirEigenspace_iff.mpr h1

private lemma pathSpace_le_dfs_of_end {n j2 : ℕ} (hn : 1 ≤ n) {p : Fin n → ℕ}
    (hend : p ⟨n - 1, by omega⟩ = j2) {m2 : ℤ} :
    pathSpace p m2 ≤ dfs n j2 m2 :=
  hend ▸ pathSpace_le_dfs hn

private lemma legalM_self (j2 : ℕ) : LegalM j2 (j2 : ℤ) := ⟨by simp, ⟨0, by ring⟩⟩

private lemma eq_smul_of_finrank_eq_one {ι : Type*} [Fintype ι] [DecidableEq ι]
    {U : Submodule ℂ (EuclideanSpace ℂ ι)} (hdim : Module.finrank ℂ U = 1)
    {u : EuclideanSpace ℂ ι} (hu : u ∈ U) (hne : u ≠ 0)
    {v : EuclideanSpace ℂ ι} (hv : v ∈ U) :
    ∃ c : ℂ, v = c • u := by
  have hspan : Submodule.span ℂ {u} = U := by
    refine Submodule.eq_of_le_of_finrank_eq ?_ ?_
    · rw [Submodule.span_singleton_le_iff_mem]; exact hu
    · rw [finrank_span_singleton hne, hdim]
  rw [← hspan, Submodule.mem_span_singleton] at hv
  rcases hv with ⟨c, rfl⟩; exact ⟨c, rfl⟩

private lemma exists_unit_of_finrank_eq_one {ι : Type*} [Fintype ι] [DecidableEq ι]
    {U : Submodule ℂ (EuclideanSpace ℂ ι)} (hdim : Module.finrank ℂ U = 1) :
    ∃ u ∈ U, ‖u‖ = 1 := by
  have hne : U ≠ ⊥ := by intro h; rw [h, finrank_bot] at hdim; omega
  obtain ⟨v, hv, hv0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hne
  refine ⟨(((‖v‖⁻¹ : ℝ) : ℂ)) • v, U.smul_mem _ hv, ?_⟩
  rw [norm_smul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (inv_nonneg.mpr (norm_nonneg v)),
    inv_mul_cancel₀ (norm_ne_zero_iff.mpr hv0)]

private lemma legalJ_of_ne_zero_mem_dfs {n j2 : ℕ} {m2 : ℤ}
    {v : EuclideanSpace ℂ (Qubits n)} (hv : v ∈ dfs n j2 m2) (hne : v ≠ 0) :
    LegalJ n j2 := by
  by_contra hnot
  have htop := (dfs_finrank n).2.2.1
  have hle : (⊤ : Submodule ℂ (EuclideanSpace ℂ (Qubits n))) ≤ LinearMap.ker ((innerSL ℂ v).toLinearMap) := by
    rw [← htop, iSup_le_iff]; intro j'; rw [iSup_le_iff]; intro hj'
    intro u hu
    have hne' : j' ≠ j2 := fun h => hnot (h ▸ hj')
    exact (Submodule.isOrtho_iff_inner_eq.mp (casimirEigenspace_orthogonal n n j2 j' hne'.symm)) v hv.1 u hu
  exact hne (inner_self_eq_zero.mp (hle trivial))

private lemma legalM_of_ne_zero_mem_dfs {n j2 : ℕ} (hJ : LegalJ n j2) {m2 : ℤ}
    {v : EuclideanSpace ℂ (Qubits n)} (hv : v ∈ dfs n j2 m2) (hne : v ≠ 0) :
    LegalM j2 m2 := by
  by_contra hnot
  have hspan := (dfs_finrank n).2.2.2.2 j2 hJ
  have hle : spinSector n j2 ≤ LinearMap.ker ((innerSL ℂ v).toLinearMap) := by
    rw [← hspan, iSup_le_iff]; intro m'; rw [iSup_le_iff]; intro hm'
    intro u hu
    have hne' : m' ≠ m2 := fun h => hnot (h ▸ hm')
    have ho := (dfs_finrank n).2.2.2.1 m2 m' hne'.symm
    exact (Submodule.isOrtho_iff_inner_eq.mp ho) v hv.2 u hu.2
  exact hne (inner_self_eq_zero.mp (hle hv.1))

private lemma isPath_init {m : ℕ} {p : Fin (m + 1) → ℕ} (hp : IsPath p) :
    IsPath (Fin.init p) := by
  refine ⟨fun h => hp.1 (by omega), fun k hk => ?_⟩
  have h2 := hp.2 k.castSucc (by dsimp; omega)
  simpa [Fin.init] using h2

private lemma dfs_inter_casimir_eq_iSup_pathSpace {m j2 j : ℕ} (hm : 1 ≤ m)
    (hJ : LegalJ (m + 1) j2) {m2 : ℤ} (hm2 : LegalM j2 m2) :
    dfs (m + 1) j2 m2 ⊓ casimirEigenspace (m + 1) m j =
      ⨆ (p : Fin (m + 1) → ℕ)
        (_ : IsPath p ∧ p ⟨m, by omega⟩ = j2 ∧ p ⟨m - 1, by omega⟩ = j), pathSpace p m2 := by
  set S_in : Submodule ℂ (EuclideanSpace ℂ (Qubits (m + 1))) :=
    ⨆ (p : Fin (m + 1) → ℕ)
      (_ : IsPath p ∧ p ⟨m, by omega⟩ = j2 ∧ p ⟨m - 1, by omega⟩ = j), pathSpace p m2
  set S_out : Submodule ℂ (EuclideanSpace ℂ (Qubits (m + 1))) :=
    ⨆ (p : Fin (m + 1) → ℕ)
      (_ : IsPath p ∧ p ⟨m, by omega⟩ = j2 ∧ p ⟨m - 1, by omega⟩ ≠ j), pathSpace p m2
  have hSin_le : S_in ≤ dfs (m + 1) j2 m2 ⊓ casimirEigenspace (m + 1) m j := by
    rw [iSup_le_iff]; intro p; rw [iSup_le_iff]; rintro ⟨_, h1, h2⟩
    intro v hv
    refine ⟨pathSpace_le_dfs_of_end (by omega) h1 hv, ?_⟩
    have hk := (mem_pathSpace_iff.mp hv).1 ⟨m - 1, by omega⟩
    have hm1 : (⟨m - 1, by omega⟩ : Fin (m + 1)).1 + 1 = m := by dsimp; omega
    rw [hm1, h2] at hk
    exact mem_casimirEigenspace_iff.mpr hk
  have hSout_orth : S_out ≤ (casimirEigenspace (m + 1) m j)ᗮ := by
    rw [iSup_le_iff]; intro p; rw [iSup_le_iff]; rintro ⟨_, _, hne⟩
    intro v hv; rw [Submodule.mem_orthogonal]; intro u hu
    have hv_cas : v ∈ casimirEigenspace (m + 1) m (p ⟨m - 1, by omega⟩) := by
      have hk := (mem_pathSpace_iff.mp hv).1 ⟨m - 1, by omega⟩
      have hm1 : (⟨m - 1, by omega⟩ : Fin (m + 1)).1 + 1 = m := by dsimp; omega
      rw [hm1] at hk; exact mem_casimirEigenspace_iff.mpr hk
    exact (Submodule.isOrtho_iff_inner_eq.mp (casimirEigenspace_orthogonal (m + 1) m j _ hne.symm)) u hu v hv_cas
  have hsup : S_in ⊔ S_out = dfs (m + 1) j2 m2 := by
    apply le_antisymm
    · refine sup_le (hSin_le.trans inf_le_left) ?_
      rw [iSup_le_iff]; intro p; rw [iSup_le_iff]; rintro ⟨_, h1, _⟩
      exact pathSpace_le_dfs_of_end (by omega) h1
    · rw [← (path_basis (m + 1) (by omega)).2.2 j2 hJ m2 hm2, iSup_le_iff]
      intro p; rw [iSup_le_iff]; rintro ⟨hp, h1⟩
      by_cases h2 : p ⟨m - 1, by omega⟩ = j
      · have hle : pathSpace p m2 ≤ S_in :=
          le_iSup₂_of_le p (⟨hp, h1, h2⟩ : IsPath p ∧ p ⟨m, by omega⟩ = j2 ∧ p ⟨m - 1, by omega⟩ = j) le_rfl
        exact hle.trans le_sup_left
      · have hle : pathSpace p m2 ≤ S_out :=
          le_iSup₂_of_le p (⟨hp, h1, h2⟩ : IsPath p ∧ p ⟨m, by omega⟩ = j2 ∧ p ⟨m - 1, by omega⟩ ≠ j) le_rfl
        exact hle.trans le_sup_right
  apply le_antisymm _ hSin_le
  intro v hv
  have hmem : v ∈ S_in ⊔ S_out := by rw [hsup]; exact hv.1
  rw [Submodule.mem_sup] at hmem; rcases hmem with ⟨u, hu, w, hw, rfl⟩
  have hw_cas : w ∈ casimirEigenspace (m + 1) m j := by
    have : w = (u + w) - u := by abel
    rw [this]; exact (casimirEigenspace (m + 1) m j).sub_mem hv.2 (hSin_le hu).2
  have hw_orth := hSout_orth hw
  rw [Submodule.mem_orthogonal] at hw_orth
  have hw0 : w = 0 := inner_self_eq_zero.mp (hw_orth w hw_cas)
  simpa [hw0] using hu

private lemma lift_reachesSu_of_isometry {m j : ℕ} (hJ : LegalJ m j) (hind : SectorUniversal m)
    (U : Submodule ℂ (EuclideanSpace ℂ (Qubits (m + 1))))
    (Φ : EuclideanSpace ℂ (Qubits m) →ₗ[ℂ] EuclideanSpace ℂ (Qubits (m + 1)))
    (hΦ_mem : ∀ v ∈ dfs m j j, Φ v ∈ U)
    (hΦ_iso : ∀ v ∈ dfs m j j, ∀ w ∈ dfs m j j, inner ℂ (Φ v) (Φ w) = inner ℂ v w)
    (hΦ_surj : ∀ u ∈ U, ∃ v ∈ dfs m j j, Φ v = u)
    (hΦ_int : ∀ M : Matrix (Qubits m) (Qubits m) ℂ, Complex.I • M ∈ exchangeLie m →
      ∀ v ∈ dfs m j j, Matrix.toEuclideanLin (lift M) (Φ v) = Φ (Matrix.toEuclideanLin M v))
    {H0 : Matrix (Qubits (m + 1)) (Qubits (m + 1)) ℂ} (hH0 : IsSuOn U H0) :
    ∃ M ∈ sectorSet m j, ∀ u ∈ U, Matrix.toEuclideanLin (lift M) u = Matrix.toEuclideanLin H0 u := by
  let V := dfs m j j
  let e : OrthonormalBasis (Fin (Module.finrank ℂ V)) ℂ V := stdOrthonormalBasis ℂ V
  let ev : Fin (Module.finrank ℂ V) → EuclideanSpace ℂ (Qubits m) := fun k => (e k : EuclideanSpace ℂ (Qubits m))
  let eu : Fin (Module.finrank ℂ V) → EuclideanSpace ℂ (Qubits (m + 1)) := fun k => Φ (ev k)
  have hev_mem : ∀ k, ev k ∈ V := fun k => (e k).2
  have heu_mem : ∀ k, eu k ∈ U := fun k => hΦ_mem (ev k) (hev_mem k)
  have hev_inner : ∀ k l, inner ℂ (ev k) (ev l) = if k = l then 1 else 0 := by
    intro k l
    have := e.orthonormal.1
    by_cases hkl : k = l
    · subst hkl; rw [if_pos rfl, inner_self_eq_norm_sq_to_K]
      have hn : ‖ev k‖ = 1 := e.orthonormal.1 k
      rw [hn]; simp
    · rw [if_neg hkl]
      simpa [ev] using e.orthonormal.2 hkl
  have heu_inner : ∀ k l, inner ℂ (eu k) (eu l) = if k = l then 1 else 0 := fun k l => by
    rw [hΦ_iso _ (hev_mem k) _ (hev_mem l), hev_inner]
  have hv_expand : ∀ v ∈ V, v = ∑ k, inner ℂ (ev k) v • ev k := by
    intro v hv
    have h1 := e.sum_repr ⟨v, hv⟩
    have h2 := congrArg (Subtype.val : V → EuclideanSpace ℂ (Qubits m)) h1
    simpa [ev, OrthonormalBasis.repr_apply_apply] using h2.symm
  have hu_expand : ∀ u ∈ U, u = ∑ k, inner ℂ (eu k) u • eu k := by
    intro u hu
    obtain ⟨v, hv, rfl⟩ := hΦ_surj u hu
    conv_lhs => rw [hv_expand v hv]
    rw [map_sum]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [map_smul, hΦ_iso _ (hev_mem k) v hv]
  -- Define pullback matrix A on V
  let A : Matrix (Qubits m) (Qubits m) ℂ :=
    ∑ k, ∑ l, inner ℂ (eu k) (Matrix.toEuclideanLin H0 (eu l)) • rankOne (ev k) (ev l)
  have hA_herm : A.IsHermitian := by
    change Aᴴ = A
    simp only [A, Matrix.conjTranspose_sum, Matrix.conjTranspose_smul, rankOne_conjTranspose]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun l _ => ?_
    congr 1
    rw [← inner_conj_symm, toEuclideanLin_hermitian_inner hH0.1, Complex.star_def,
      starRingEnd_self_apply]
  have hA_apply : ∀ ψ, Matrix.toEuclideanLin A ψ =
      ∑ k, ∑ l, (inner ℂ (eu k) (Matrix.toEuclideanLin H0 (eu l)) * inner ℂ (ev l) ψ) • ev k := by
    intro ψ
    simp only [A, map_sum, map_smul, LinearMap.sum_apply, LinearMap.smul_apply, rankOne_apply,
      smul_smul]
  have hA_maps : ∀ ψ ∈ V, Matrix.toEuclideanLin A ψ ∈ V := by
    intro ψ _
    rw [hA_apply]
    exact V.sum_mem fun k _ => V.sum_mem fun l _ => V.smul_mem _ (hev_mem k)
  have hA_orth : ∀ ψ ∈ Vᗮ, Matrix.toEuclideanLin A ψ = 0 := by
    intro ψ hψ
    rw [Submodule.mem_orthogonal] at hψ
    rw [hA_apply]
    refine Finset.sum_eq_zero fun k _ => Finset.sum_eq_zero fun l _ => ?_
    rw [hψ (ev l) (hev_mem l), mul_zero, zero_smul]
  have hA_trace : A.trace = 0 := by
    have htrA : A.trace = ∑ k, inner ℂ (eu k) (Matrix.toEuclideanLin H0 (eu k)) := by
      simp only [A, Matrix.trace_sum, Matrix.trace_smul, rankOne_trace, smul_eq_mul]
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [Finset.sum_eq_single k]
      · rw [hev_inner k k, if_pos rfl, mul_one]
      · intro l _ hlk; rw [hev_inner l k, if_neg hlk, mul_zero]
      · intro hk; exact absurd (Finset.mem_univ k) hk
    -- Compute H0.trace = ∑ k, inner (eu k) (H0 (eu k))!
    have htrH0 : H0.trace = ∑ k, inner ℂ (eu k) (Matrix.toEuclideanLin H0 (eu k)) := by
      have hH0_eq : H0 = ∑ k, ∑ l, inner ℂ (eu k) (Matrix.toEuclideanLin H0 (eu l)) • rankOne (eu k) (eu l) := by
        apply Matrix.toEuclideanLin.injective
        ext ψ : 1
        have hdecomp : ∃ u ∈ U, ∃ w ∈ Uᗮ, ψ = u + w := by
          have htop : U ⊔ Uᗮ = ⊤ := Submodule.sup_orthogonal_of_hasOrthogonalProjection
          have hmem : ψ ∈ U ⊔ Uᗮ := by rw [htop]; trivial
          rw [Submodule.mem_sup] at hmem
          rcases hmem with ⟨u, hu, w, hw, h⟩; exact ⟨u, hu, w, hw, h.symm⟩
        rcases hdecomp with ⟨u, hu, w, hw, rfl⟩
        rw [map_add, hH0.2.2.1 w hw, add_zero]
        simp only [map_sum, map_smul, LinearMap.sum_apply, LinearMap.smul_apply, rankOne_apply,
          smul_smul]
        rw [Submodule.mem_orthogonal] at hw
        have hrhs :
            ∑ k, ∑ l, (inner ℂ (eu k) (Matrix.toEuclideanLin H0 (eu l)) * inner ℂ (eu l) (u + w)) • eu k =
            ∑ k, inner ℂ (eu k) (Matrix.toEuclideanLin H0 u) • eu k := by
          refine Finset.sum_congr rfl fun k _ => ?_
          rw [← Finset.sum_smul]
          congr 1
          conv_rhs => rw [hu_expand u hu]
          rw [map_sum, inner_sum]
          refine Finset.sum_congr rfl fun l _ => ?_
          rw [map_smul, inner_smul_right, inner_add_right, hw (eu l) (heu_mem l), add_zero, mul_comm]
        rw [hrhs]
        exact hu_expand _ (hH0.2.1 u hu)
      conv_lhs => rw [hH0_eq]
      simp only [Matrix.trace_sum, Matrix.trace_smul, rankOne_trace, smul_eq_mul]
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [Finset.sum_eq_single k]
      · rw [heu_inner k k, if_pos rfl, mul_one]
      · intro l _ hlk; rw [heu_inner l k, if_neg hlk, mul_zero]
      · intro hk; exact absurd (Finset.mem_univ k) hk
    rw [htrA, ← htrH0, hH0.2.2.2]
  obtain ⟨M, hM_mem, hM_eq⟩ := hind j hJ j (legalM_self j) A ⟨hA_herm, hA_maps, hA_orth, hA_trace⟩
  refine ⟨M, hM_mem, fun u hu => ?_⟩
  obtain ⟨v, hv, rfl⟩ := hΦ_surj u hu
  rw [hΦ_int M hM_mem.2.1 v hv, hM_eq v hv, hA_apply, map_sum]
  have hrhs : Matrix.toEuclideanLin H0 (Φ v) =
      ∑ k, inner ℂ (eu k) (Matrix.toEuclideanLin H0 (Φ v)) • eu k :=
    hu_expand _ (hH0.2.1 _ (hΦ_mem v hv))
  rw [hrhs]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [map_sum]
  have hterm : ∀ l, Φ ((inner ℂ (eu k) (Matrix.toEuclideanLin H0 (eu l)) * inner ℂ (ev l) v) • ev k) =
      (inner ℂ (eu k) (Matrix.toEuclideanLin H0 (eu l)) * inner ℂ (ev l) v) • eu k := fun l =>
    map_smul Φ _ _
  simp_rw [hterm, ← Finset.sum_smul]
  congr 1
  conv_rhs => rw [hv_expand v hv]
  rw [map_sum, map_sum, inner_sum]
  refine Finset.sum_congr rfl fun l _ => ?_
  rw [map_smul, map_smul, inner_smul_right, mul_comm]

/-! ### Part 5: Explicit `phiB` and `phiT` isometries -/

private lemma lift_reachesSu_B {m j : ℕ} (hm : 1 ≤ m) (hJ : LegalJ m j) (hind : SectorUniversal m)
    {m2 : ℤ} (hm2 : LegalM (j + 1) m2)
    {H0 : Matrix (Qubits (m + 1)) (Qubits (m + 1)) ℂ}
    (hH0 : IsSuOn (dfs (m + 1) (j + 1) m2 ⊓ casimirEigenspace (m + 1) m j) H0) :
    ∃ M ∈ sectorSet m j,
      ∀ u ∈ dfs (m + 1) (j + 1) m2 ⊓ casimirEigenspace (m + 1) m j,
        Matrix.toEuclideanLin (lift M) u = Matrix.toEuclideanLin H0 u := by
  obtain ⟨r, hr_le, hr_eq⟩ := ladderSteps_spec hm2
  let Φ : EuclideanSpace ℂ (Qubits m) →ₗ[ℂ] EuclideanSpace ℂ (Qubits (m + 1)) :=
    (ladderMap (m + 1) (j + 1) r).comp (embed false)
  have hJn : LegalJ (m + 1) (j + 1) := ⟨by have := hJ.1; omega, by have := hJ.2; omega⟩
  have hEmbed_dfs : ∀ v ∈ dfs m j j, embed false v ∈ dfs (m + 1) (j + 1) (j + 1) := by
    intro v hv
    refine mem_dfs_highest_of_sPlus_zero ?_ ?_
    · rw [sPlus_embed_false, sPlus_eq_zero_of_dfs_highest hv, map_zero]
    · rw [sz_embed, mem_szEigenspace_iff.mp hv.2, map_smul, if_neg (by decide), ← add_smul]
      congr 1; push_cast; ring
  refine lift_reachesSu_of_isometry hJ hind _ Φ ?_ ?_ ?_ ?_ hH0
  · intro v hv
    have h1 : Φ v ∈ dfs (m + 1) (j + 1) m2 := by
      dsimp only [Φ, LinearMap.comp_apply]
      rw [ladderMap_apply]
      refine Submodule.smul_mem _ _ ?_
      rw [← hr_eq]
      exact ladder_mem_dfs (hEmbed_dfs v hv) r
    have h2 : Φ v ∈ casimirEigenspace (m + 1) m j := by
      dsimp only [Φ, LinearMap.comp_apply]
      rw [ladderMap_apply]
      refine Submodule.smul_mem _ _ ?_
      have h0 : embed false v ∈ casimirEigenspace (m + 1) m j :=
        lift_mem_casimirEigenspace_of_embed (le_refl m) false hv.1
      clear hr_eq hr_le h1
      induction r with
      | zero => exact h0
      | succ t ih => rw [Function.iterate_succ_apply']; exact sMinus_mem_casimirEigenspace ih
    exact ⟨h1, h2⟩
  · intro v hv w hw
    dsimp only [Φ, LinearMap.comp_apply]
    rw [ladderMap_inner hr_le (hEmbed_dfs v hv) (hEmbed_dfs w hw), inner_embed_same]
  · intro u hu
    rw [dfs_inter_casimir_eq_iSup_pathSpace hm hJn hm2] at hu
    have hle : (⨆ (p : Fin (m + 1) → ℕ)
        (_ : IsPath p ∧ p ⟨m, by omega⟩ = j + 1 ∧ p ⟨m - 1, by omega⟩ = j), pathSpace p m2) ≤
        Submodule.map Φ (dfs m j j) := by
      rw [iSup_le_iff]; intro p; rw [iSup_le_iff]; rintro ⟨hp, hp1, hp2⟩
      have hpi := isPath_init hp
      have hpi_end : Fin.init p ⟨m - 1, by omega⟩ = j := by simpa [Fin.init] using hp2
      have hdim_m : Module.finrank ℂ (pathSpace (Fin.init p) j) = 1 :=
        (path_basis m hm).1 _ hpi j (hpi_end ▸ legalM_self j)
      have hdim_n : Module.finrank ℂ (pathSpace p m2) = 1 :=
        (path_basis (m + 1) (by omega)).1 p hp m2
          (by rw [show p ⟨m + 1 - 1, by omega⟩ = j + 1 from hp1]; exact hm2)
      obtain ⟨v0, hv0, hnv0⟩ := exists_unit_of_finrank_eq_one hdim_m
      have hv0_dfs : v0 ∈ dfs m j j := pathSpace_le_dfs_of_end hm hpi_end hv0
      have hΦv0_path : Φ v0 ∈ pathSpace p m2 := by
        dsimp only [Φ, LinearMap.comp_apply]
        rw [← hr_eq]
        refine ladderMap_mem_pathSpace ?_
        have hcas_all : ∀ k : Fin (m + 1),
            Matrix.toEuclideanLin (partialCasimir (m + 1) ((k : ℕ) + 1)) (embed false v0) =
              (((p k : ℂ) / 2) * ((p k : ℂ) / 2 + 1)) • embed false v0 := by
          intro k
          refine Fin.lastCases ?_ (fun i => ?_) k
          · have hlast : p (Fin.last m) = j + 1 := by convert hp1 using 2; ext; simp
            rw [hlast]; exact mem_casimirEigenspace_iff.mp (hEmbed_dfs v0 hv0_dfs).1
          · exact mem_casimirEigenspace_iff.mp
              (lift_mem_casimirEigenspace_of_embed (by simp) false
                (mem_casimirEigenspace_iff.mpr ((mem_pathSpace_iff.mp hv0).1 i)))
        exact mem_pathSpace_iff.mpr ⟨hcas_all, mem_szEigenspace_iff.mp (hEmbed_dfs v0 hv0_dfs).2⟩
      have hΦv0_ne : Φ v0 ≠ 0 := by
        intro h0
        have hi : inner ℂ (Φ v0) (Φ v0) = inner ℂ v0 v0 := by
          dsimp only [Φ, LinearMap.comp_apply]
          rw [ladderMap_inner hr_le (hEmbed_dfs v0 hv0_dfs) (hEmbed_dfs v0 hv0_dfs), inner_embed_same]
        rw [h0, inner_zero_left, inner_self_eq_norm_sq_to_K, hnv0] at hi
        norm_num at hi
      intro w hw
      obtain ⟨c, rfl⟩ := eq_smul_of_finrank_eq_one hdim_n hΦv0_path hΦv0_ne hw
      exact ⟨c • v0, (dfs m j j).smul_mem c hv0_dfs, map_smul Φ c v0⟩
    exact hle hu
  · intro M hM v _
    dsimp only [Φ, LinearMap.comp_apply]
    rw [ladderMap_commute_exchangeLie (lift_mem_exchangeLie hM), lift_embed]

private noncomputable def cgDown (m j : ℕ) :
    EuclideanSpace ℂ (Qubits m) →ₗ[ℂ] EuclideanSpace ℂ (Qubits (m + 1)) :=
  (j : ℂ) • embed true - (embed false).comp (Matrix.toEuclideanLin (sMinus m))

private lemma cgDown_apply (m j : ℕ) (v : EuclideanSpace ℂ (Qubits m)) :
    cgDown m j v = (j : ℂ) • embed true v - embed false (Matrix.toEuclideanLin (sMinus m) v) := rfl

private lemma cgDown_dfs {m j : ℕ} (hj : 1 ≤ j) {v : EuclideanSpace ℂ (Qubits m)}
    (hv : v ∈ dfs m j j) : cgDown m j v ∈ dfs (m + 1) (j - 1) ((j - 1 : ℕ) : ℤ) := by
  refine mem_dfs_highest_of_sPlus_zero ?_ ?_
  · rw [cgDown_apply, map_sub, map_smul, sPlus_embed_true, sPlus_embed_false,
      sPlus_eq_zero_of_dfs_highest hv, map_zero, zero_add]
    have hsp_sm : Matrix.toEuclideanLin (sPlus m) (Matrix.toEuclideanLin (sMinus m) v) =
        (j : ℂ) • v := by
      simpa using ladder_sPlus_dfs hv 0
    rw [hsp_sm, map_smul, sub_self]
  · rw [cgDown_apply, map_sub, map_smul, sz_embed, sz_embed, mem_szEigenspace_iff.mp hv.2,
      mem_szEigenspace_iff.mp (sMinus_mem_dfs hv).2, map_smul, map_smul,
      if_pos rfl, if_neg (by decide), ← add_smul, ← add_smul, smul_smul]
    have hc1 : (j : ℂ) * (((j : ℤ) : ℂ) / 2 + -1 / 2) = (((j - 1 : ℕ) : ℂ) / 2) * (j : ℂ) := by
      rw [Nat.cast_sub hj, Nat.cast_one, Int.cast_natCast]; ring
    have hc2 : ((((j : ℤ) - 2 : ℤ) : ℂ) / 2 + 1 / 2) = (((j - 1 : ℕ) : ℂ) / 2) := by
      rw [Nat.cast_sub hj, Nat.cast_one]; push_cast; ring
    rw [hc1, hc2, ← smul_smul, ← smul_sub]

private lemma cgDown_inner {m j : ℕ} {v w : EuclideanSpace ℂ (Qubits m)}
    (hv : v ∈ dfs m j j) (hw : w ∈ dfs m j j) :
    inner ℂ (cgDown m j v) (cgDown m j w) = (((j * (j + 1) : ℕ) : ℂ)) * inner ℂ v w := by
  rw [cgDown_apply, cgDown_apply, inner_sub_left, inner_sub_right, inner_sub_right,
    inner_smul_left, inner_smul_right, inner_smul_left, inner_smul_right,
    inner_embed_same, inner_embed_same, inner_embed_ne (by decide), inner_embed_ne (by decide)]
  have hsm : inner ℂ (Matrix.toEuclideanLin (sMinus m) v) (Matrix.toEuclideanLin (sMinus m) w) =
      (j : ℂ) * inner ℂ v w := by
    simpa [ladderFactor] using inner_ladder_dfs hv hw 1
  rw [hsm]
  have hconj : starRingEnd ℂ (j : ℂ) = (j : ℂ) := by simp
  rw [hconj]; push_cast; ring

private lemma cgDown_commute_lift {m j : ℕ} {M : Matrix (Qubits m) (Qubits m) ℂ}
    (hM : Complex.I • M ∈ exchangeLie m) (v : EuclideanSpace ℂ (Qubits m)) :
    Matrix.toEuclideanLin (lift M) (cgDown m j v) = cgDown m j (Matrix.toEuclideanLin M v) := by
  rw [cgDown_apply, cgDown_apply, map_sub, map_smul, lift_embed, lift_embed,
    ← toEuclideanLin_mul_apply, (commute_sMinus_of_mem_exchangeLie hM).eq, toEuclideanLin_mul_apply]

private lemma lift_reachesSu_T {m j : ℕ} (hm : 1 ≤ m) (hj : 1 ≤ j) (hJ : LegalJ m j)
    (hind : SectorUniversal m) {m2 : ℤ} (hm2 : LegalM (j - 1) m2)
    {H0 : Matrix (Qubits (m + 1)) (Qubits (m + 1)) ℂ}
    (hH0 : IsSuOn (dfs (m + 1) (j - 1) m2 ⊓ casimirEigenspace (m + 1) m j) H0) :
    ∃ M ∈ sectorSet m j,
      ∀ u ∈ dfs (m + 1) (j - 1) m2 ⊓ casimirEigenspace (m + 1) m j,
        Matrix.toEuclideanLin (lift M) u = Matrix.toEuclideanLin H0 u := by
  obtain ⟨r, hr_le, hr_eq⟩ := ladderSteps_spec hm2
  set normC : ℝ := Real.sqrt (((j * (j + 1) : ℕ) : ℝ))⁻¹
  let Φ : EuclideanSpace ℂ (Qubits m) →ₗ[ℂ] EuclideanSpace ℂ (Qubits (m + 1)) :=
    ((normC : ℝ) : ℂ) • (ladderMap (m + 1) (j - 1) r).comp (cgDown m j)
  have hJn : LegalJ (m + 1) (j - 1) := ⟨by have := hJ.1; omega, by have := hJ.2; omega⟩
  have hnorm_sq : ((normC : ℝ) : ℂ) * ((normC : ℝ) : ℂ) * (((j * (j + 1) : ℕ) : ℂ)) = 1 := by
    have hpos : (0 : ℝ) < ((j * (j + 1) : ℕ) : ℝ) := by positivity
    have h1 : normC * normC * ((j * (j + 1) : ℕ) : ℝ) = 1 := by
      dsimp only [normC]
      rw [Real.mul_self_sqrt (inv_nonneg.mpr hpos.le), inv_mul_cancel₀ hpos.ne']
    exact_mod_cast h1
  refine lift_reachesSu_of_isometry hJ hind _ Φ ?_ ?_ ?_ ?_ hH0
  · intro v hv
    have h1 : Φ v ∈ dfs (m + 1) (j - 1) m2 := by
      dsimp only [Φ, LinearMap.smul_apply, LinearMap.comp_apply]
      rw [ladderMap_apply]
      refine Submodule.smul_mem _ _ (Submodule.smul_mem _ _ ?_)
      rw [← hr_eq]; exact ladder_mem_dfs (cgDown_dfs hj hv) r
    have h2 : Φ v ∈ casimirEigenspace (m + 1) m j := by
      dsimp only [Φ, LinearMap.smul_apply, LinearMap.comp_apply]
      rw [ladderMap_apply]
      refine Submodule.smul_mem _ _ (Submodule.smul_mem _ _ ?_)
      have h0 : cgDown m j v ∈ casimirEigenspace (m + 1) m j := by
        rw [cgDown_apply]
        exact Submodule.sub_mem _
          (Submodule.smul_mem _ _ (lift_mem_casimirEigenspace_of_embed (le_refl m) true hv.1))
          (lift_mem_casimirEigenspace_of_embed (le_refl m) false (sMinus_mem_casimirEigenspace hv.1))
      clear hr_eq hr_le h1
      induction r with
      | zero => exact h0
      | succ t ih => rw [Function.iterate_succ_apply']; exact sMinus_mem_casimirEigenspace ih
    exact ⟨h1, h2⟩
  · intro v hv w hw
    dsimp only [Φ, LinearMap.smul_apply, LinearMap.comp_apply]
    rw [inner_smul_left, inner_smul_right, Complex.conj_ofReal,
      ladderMap_inner hr_le (cgDown_dfs hj hv) (cgDown_dfs hj hw), cgDown_inner hv hw]
    calc ((normC : ℝ) : ℂ) * (((normC : ℝ) : ℂ) * (((j * (j + 1) : ℕ) : ℂ) * inner ℂ v w))
        = (((normC : ℝ) : ℂ) * ((normC : ℝ) : ℂ) * ((j * (j + 1) : ℕ) : ℂ)) * inner ℂ v w := by ring
      _ = 1 * inner ℂ v w := by rw [hnorm_sq]
      _ = inner ℂ v w := one_mul _
  · intro u hu
    rw [dfs_inter_casimir_eq_iSup_pathSpace hm hJn hm2] at hu
    have hle : (⨆ (p : Fin (m + 1) → ℕ)
        (_ : IsPath p ∧ p ⟨m, by omega⟩ = j - 1 ∧ p ⟨m - 1, by omega⟩ = j), pathSpace p m2) ≤
        Submodule.map Φ (dfs m j j) := by
      rw [iSup_le_iff]; intro p; rw [iSup_le_iff]; rintro ⟨hp, hp1, hp2⟩
      have hpi := isPath_init hp
      have hpi_end : Fin.init p ⟨m - 1, by omega⟩ = j := by simpa [Fin.init] using hp2
      have hdim_m : Module.finrank ℂ (pathSpace (Fin.init p) j) = 1 :=
        (path_basis m hm).1 _ hpi j (hpi_end ▸ legalM_self j)
      have hdim_n : Module.finrank ℂ (pathSpace p m2) = 1 :=
        (path_basis (m + 1) (by omega)).1 p hp m2
          (by rw [show p ⟨m + 1 - 1, by omega⟩ = j - 1 from hp1]; exact hm2)
      obtain ⟨v0, hv0, hnv0⟩ := exists_unit_of_finrank_eq_one hdim_m
      have hv0_dfs : v0 ∈ dfs m j j := pathSpace_le_dfs_of_end hm hpi_end hv0
      have hΦv0_path : Φ v0 ∈ pathSpace p m2 := by
        dsimp only [Φ, LinearMap.smul_apply, LinearMap.comp_apply]
        refine Submodule.smul_mem _ _ ?_
        rw [← hr_eq]
        refine ladderMap_mem_pathSpace ?_
        have hcas_all : ∀ k : Fin (m + 1),
            Matrix.toEuclideanLin (partialCasimir (m + 1) ((k : ℕ) + 1)) (cgDown m j v0) =
              (((p k : ℂ) / 2) * ((p k : ℂ) / 2 + 1)) • cgDown m j v0 := by
          intro k
          refine Fin.lastCases ?_ (fun i => ?_) k
          · have hlast : p (Fin.last m) = j - 1 := by convert hp1 using 2; ext; simp
            rw [hlast]; exact mem_casimirEigenspace_iff.mp (cgDown_dfs hj hv0_dfs).1
          · have h1 := mem_casimirEigenspace_iff.mpr ((mem_pathSpace_iff.mp hv0).1 i)
            have h2 := sMinus_mem_casimirEigenspace h1
            have hcg_cas : cgDown m j v0 ∈ casimirEigenspace (m + 1) ((i : ℕ) + 1) (p i.castSucc) := by
              rw [cgDown_apply]
              exact Submodule.sub_mem _
                (Submodule.smul_mem _ _ (lift_mem_casimirEigenspace_of_embed (by simp) true h1))
                (lift_mem_casimirEigenspace_of_embed (by simp) false h2)
            exact mem_casimirEigenspace_iff.mp hcg_cas
        exact mem_pathSpace_iff.mpr ⟨hcas_all, mem_szEigenspace_iff.mp (cgDown_dfs hj hv0_dfs).2⟩
      have hΦv0_ne : Φ v0 ≠ 0 := by
        intro h0
        have hi : inner ℂ (Φ v0) (Φ v0) = inner ℂ v0 v0 := by
          dsimp only [Φ, LinearMap.smul_apply, LinearMap.comp_apply]
          rw [inner_smul_left, inner_smul_right, Complex.conj_ofReal,
            ladderMap_inner hr_le (cgDown_dfs hj hv0_dfs) (cgDown_dfs hj hv0_dfs),
            cgDown_inner hv0_dfs hv0_dfs]
          calc ((normC : ℝ) : ℂ) * (((normC : ℝ) : ℂ) * (((j * (j + 1) : ℕ) : ℂ) * inner ℂ v0 v0))
              = (((normC : ℝ) : ℂ) * ((normC : ℝ) : ℂ) * ((j * (j + 1) : ℕ) : ℂ)) * inner ℂ v0 v0 := by ring
            _ = 1 * inner ℂ v0 v0 := by rw [hnorm_sq]
            _ = inner ℂ v0 v0 := one_mul _
        rw [h0, inner_zero_left, inner_self_eq_norm_sq_to_K, hnv0] at hi
        norm_num at hi
      intro w hw
      obtain ⟨c, rfl⟩ := eq_smul_of_finrank_eq_one hdim_n hΦv0_path hΦv0_ne hw
      exact ⟨c • v0, (dfs m j j).smul_mem c hv0_dfs, map_smul Φ c v0⟩
    exact hle hu
  · intro M hM v _
    dsimp only [Φ, LinearMap.smul_apply, LinearMap.comp_apply]
    rw [map_smul, ladderMap_commute_exchangeLie (lift_mem_exchangeLie hM), cgDown_commute_lift hM]

/-! ### Part 6: Matrix exponential, conjugation in `sectorSet`, and `SU(2)` state transfer -/

private lemma exp_hasSum_mat {n : ℕ} (M : Matrix (Qubits n) (Qubits n) ℂ) :
    HasSum (fun k : ℕ => ((k.factorial : ℂ)⁻¹) • M ^ k) (NormedSpace.exp M) := by
  let E := EuclideanSpace ℂ (Qubits n) →L[ℂ] EuclideanSpace ℂ (Qubits n)
  let eAlg : Matrix (Qubits n) (Qubits n) ℂ ≃ₐ[ℂ] E := Matrix.toEuclideanCLM.toAlgEquiv
  let eC : Matrix (Qubits n) (Qubits n) ℂ ≃L[ℂ] E := eAlg.toLinearEquiv.toContinuousLinearEquiv
  have he_pow : ∀ k : ℕ, eC (M ^ k) = (eC M) ^ k := fun k => map_pow eAlg M k
  have hsE : HasSum (fun k : ℕ => ((k.factorial : ℂ)⁻¹) • (eC M) ^ k) (NormedSpace.exp (eC M)) := by
    simpa [NormedSpace.exp_eq_tsum ℂ, NormedSpace.expSeries_apply_eq] using
      (NormedSpace.expSeries_summable' (𝕂 := ℂ) (eC M)).hasSum
  have hsM : HasSum (fun k : ℕ => ((k.factorial : ℂ)⁻¹) • M ^ k) (eC.symm (NormedSpace.exp (eC M))) := by
    have h := hsE.map eC.symm.toLinearMap eC.symm.continuous
    refine h.congr_fun fun k => ?_
    change ((k.factorial : ℂ)⁻¹) • M ^ k = eC.symm (((k.factorial : ℂ)⁻¹) • (eC M) ^ k)
    rw [← he_pow, map_smul, ContinuousLinearEquiv.symm_apply_apply]
  have hexp : NormedSpace.exp M = eC.symm (NormedSpace.exp (eC M)) := by
    rw [NormedSpace.exp_eq_tsum ℂ]
    exact hsM.tsum_eq
  rwa [hexp]

private lemma exp_apply_hasSum {n : ℕ} (M : Matrix (Qubits n) (Qubits n) ℂ)
    (ψ : EuclideanSpace ℂ (Qubits n)) :
    HasSum (fun k : ℕ => ((k.factorial : ℂ)⁻¹) • (Matrix.toEuclideanLin M)^[k] ψ)
      (Matrix.toEuclideanLin (NormedSpace.exp M) ψ) := by
  let eval : Matrix (Qubits n) (Qubits n) ℂ →L[ℂ] EuclideanSpace ℂ (Qubits n) :=
    ((LinearMap.applyₗ ψ).comp Matrix.toEuclideanLin.toLinearMap).toContinuousLinearMap
  have h := (exp_hasSum_mat M).map eval.toLinearMap eval.continuous
  refine h.congr_fun fun k => ?_
  change ((k.factorial : ℂ)⁻¹) • (Matrix.toEuclideanLin M)^[k] ψ =
    Matrix.toEuclideanLin (((k.factorial : ℂ)⁻¹) • M ^ k) ψ
  rw [map_smul, LinearMap.smul_apply, toEuclideanLin_pow_apply]

private lemma exp_mul_neg {n : ℕ} (M : Matrix (Qubits n) (Qubits n) ℂ) :
    NormedSpace.exp M * NormedSpace.exp (-M) = 1 := by
  let E := EuclideanSpace ℂ (Qubits n) →L[ℂ] EuclideanSpace ℂ (Qubits n)
  let eAlg : Matrix (Qubits n) (Qubits n) ℂ ≃ₐ[ℂ] E := Matrix.toEuclideanCLM.toAlgEquiv
  let eC : Matrix (Qubits n) (Qubits n) ℂ ≃L[ℂ] E := eAlg.toLinearEquiv.toContinuousLinearEquiv
  have he_exp : ∀ A : Matrix (Qubits n) (Qubits n) ℂ, eC (NormedSpace.exp A) = NormedSpace.exp (eC A) := by
    intro A
    have hs := (exp_hasSum_mat A).map eC.toLinearMap eC.continuous
    have hs2 : HasSum (fun k : ℕ => ((k.factorial : ℂ)⁻¹) • (eC A) ^ k) (NormedSpace.exp (eC A)) := by
      simpa [NormedSpace.exp_eq_tsum ℂ, NormedSpace.expSeries_apply_eq] using
        (NormedSpace.expSeries_summable' (𝕂 := ℂ) (eC A)).hasSum
    have hs' : HasSum (fun k : ℕ => ((k.factorial : ℂ)⁻¹) • (eC A) ^ k) (eC (NormedSpace.exp A)) := by
      refine hs.congr_fun fun k => ?_
      change ((k.factorial : ℂ)⁻¹) • (eC A) ^ k = eC (((k.factorial : ℂ)⁻¹) • A ^ k)
      rw [map_smul]; congr 1; exact (map_pow eAlg A k).symm
    exact hs'.unique hs2
  apply eAlg.injective
  change eC (NormedSpace.exp M * NormedSpace.exp (-M)) = eC 1
  have hmul : eC (NormedSpace.exp M * NormedSpace.exp (-M)) =
      eC (NormedSpace.exp M) * eC (NormedSpace.exp (-M)) := map_mul eAlg _ _
  have hone : eC 1 = 1 := map_one eAlg
  haveI : NormedAlgebra ℚ E := NormedAlgebra.restrictScalars ℚ ℂ E
  rw [hmul, hone, he_exp, he_exp, map_neg,
    ← NormedSpace.exp_add_of_commute (Commute.neg_right (Commute.refl (eC M))),
    add_neg_cancel, NormedSpace.exp_zero]

private lemma exp_conjTranspose {n : ℕ} (M : Matrix (Qubits n) (Qubits n) ℂ) :
    (NormedSpace.exp M)ᴴ = NormedSpace.exp (Mᴴ) := by
  have hcont : Continuous (fun A : Matrix (Qubits n) (Qubits n) ℂ => Aᴴ) := by
    change Continuous (fun A : Matrix (Qubits n) (Qubits n) ℂ => fun x y => star (A y x))
    exact continuous_pi fun x => continuous_pi fun y =>
      continuous_star.comp ((continuous_apply x).comp (continuous_apply y))
  have hmap : HasSum (fun k : ℕ => (((k.factorial : ℂ)⁻¹) • M ^ k)ᴴ) (NormedSpace.exp M)ᴴ := by
    let hadd : Matrix (Qubits n) (Qubits n) ℂ →+ Matrix (Qubits n) (Qubits n) ℂ :=
      { toFun := fun A => Aᴴ
        map_zero' := Matrix.conjTranspose_zero
        map_add' := Matrix.conjTranspose_add }
    exact (exp_hasSum_mat M).map hadd hcont
  have hmap' : HasSum (fun k : ℕ => ((k.factorial : ℂ)⁻¹) • (Mᴴ) ^ k) (NormedSpace.exp M)ᴴ := by
    refine hmap.congr_fun fun k => ?_
    rw [Matrix.conjTranspose_smul, Matrix.conjTranspose_pow]
    have hstar : star ((k.factorial : ℂ)⁻¹) = ((k.factorial : ℂ)⁻¹) := by simp
    rw [hstar]
  exact hmap'.unique (exp_hasSum_mat Mᴴ)

private lemma exp_commute {n : ℕ} {M A : Matrix (Qubits n) (Qubits n) ℂ}
    (hc : Commute M A) : Commute (NormedSpace.exp M) A := by
  have hL : HasSum (fun k : ℕ => (((k.factorial : ℂ)⁻¹) • M ^ k) * A) (NormedSpace.exp M * A) := by
    let f : Matrix (Qubits n) (Qubits n) ℂ →+ Matrix (Qubits n) (Qubits n) ℂ :=
      AddMonoidHom.mulRight A
    exact (exp_hasSum_mat M).map f (continuous_mul_const A)
  have hR : HasSum (fun k : ℕ => A * (((k.factorial : ℂ)⁻¹) • M ^ k)) (A * NormedSpace.exp M) := by
    let f : Matrix (Qubits n) (Qubits n) ℂ →+ Matrix (Qubits n) (Qubits n) ℂ :=
      AddMonoidHom.mulLeft A
    exact (exp_hasSum_mat M).map f (continuous_const_mul A)
  have heq : (fun k : ℕ => (((k.factorial : ℂ)⁻¹) • M ^ k) * A) =
      (fun k : ℕ => A * (((k.factorial : ℂ)⁻¹) • M ^ k)) := by
    ext k; rw [smul_mul_assoc, mul_smul_comm, (hc.pow_left k).eq]
  rw [heq] at hL
  exact hL.unique hR

private lemma exp_conj_mem_sectorSet {n j2 : ℕ} {H K : Matrix (Qubits n) (Qubits n) ℂ}
    (hHherm : H.IsHermitian) (hHlie : Complex.I • H ∈ exchangeLie n)
    (hK : K ∈ sectorSet n j2) (t : ℝ) :
    NormedSpace.exp ((-(Complex.I * (t : ℂ))) • H) * K *
      NormedSpace.exp ((Complex.I * (t : ℂ)) • H) ∈ sectorSet n j2 := by
  set U := NormedSpace.exp ((-(Complex.I * (t : ℂ))) • H)
  set Udag := NormedSpace.exp ((Complex.I * (t : ℂ)) • H)
  have hU_dag : Uᴴ = Udag := by
    dsimp only [U, Udag]
    rw [exp_conjTranspose, Matrix.conjTranspose_smul, hHherm.eq]
    congr 1; simp
  have hUdag_U : Udag * U = 1 := by
    dsimp only [U, Udag]
    have hneg : (-(Complex.I * (t : ℂ))) • H = -((Complex.I * (t : ℂ)) • H) := by rw [neg_smul]
    rw [hneg]; exact exp_mul_neg _
  refine ⟨?_, conj_mem_exchangeLie n H K hHlie hK.2.1 t, ?_, ?_⟩
  · change (U * K * Udag)ᴴ = U * K * Udag
    rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_mul, hK.1.eq, ← hU_dag,
      Matrix.conjTranspose_conjTranspose, mul_assoc]
  · intro ψ hψ
    have hcomm : Commute Udag (partialCasimir n n) :=
      exp_commute ((commute_partialCasimir_of_mem_exchangeLie hHlie).smul_left _)
    have hUdag_maps : ∀ u ∈ spinSector n j2, Matrix.toEuclideanLin Udag u ∈ spinSector n j2 := by
      intro u hu
      rw [spinSector, mem_casimirEigenspace_iff] at hu ⊢
      rw [← toEuclideanLin_mul_apply, ← hcomm.eq, toEuclideanLin_mul_apply, hu, map_smul]
    have hU_maps : ∀ u ∈ spinSector n j2, Matrix.toEuclideanLin U u ∈ spinSector n j2 := by
      intro u hu
      have hcU : Commute U (partialCasimir n n) :=
        exp_commute ((commute_partialCasimir_of_mem_exchangeLie hHlie).smul_left _)
      rw [spinSector, mem_casimirEigenspace_iff] at hu ⊢
      rw [← toEuclideanLin_mul_apply, ← hcU.eq, toEuclideanLin_mul_apply, hu, map_smul]
    have hUdag_orth : Matrix.toEuclideanLin Udag ψ ∈ (spinSector n j2)ᗮ := by
      rw [Submodule.mem_orthogonal]; intro u hu
      rw [← hU_dag, ← inner_toEuclideanLin_left]
      rw [Submodule.mem_orthogonal] at hψ
      exact hψ _ (hU_maps u hu)
    rw [toEuclideanLin_mul_apply, toEuclideanLin_mul_apply, hK.2.2.1 _ hUdag_orth, map_zero]
  · rw [Matrix.trace_mul_cycle, hUdag_U, one_mul, hK.2.2.2]

private lemma exp_apply_eigenvector {n : ℕ} {M : Matrix (Qubits n) (Qubits n) ℂ}
    {v : EuclideanSpace ℂ (Qubits n)} {lam : ℂ}
    (hv : Matrix.toEuclideanLin M v = lam • v) :
    Matrix.toEuclideanLin (NormedSpace.exp M) v = Complex.exp lam • v := by
  have hpow : ∀ k : ℕ, (Matrix.toEuclideanLin M)^[k] v = (lam ^ k) • v := by
    intro k
    induction k with
    | zero => simp
    | succ k ih => rw [Function.iterate_succ_apply', ih, map_smul, hv, smul_smul, pow_succ]
  have hs1 := exp_apply_hasSum M v
  have hs2 : HasSum (fun k : ℕ => ((k.factorial : ℂ)⁻¹ * lam ^ k) • v) (Complex.exp lam • v) := by
    have hcexp : HasSum (fun k : ℕ => (k.factorial : ℂ)⁻¹ * lam ^ k) (Complex.exp lam) := by
      rw [Complex.exp_eq_exp_ℂ]
      simpa [NormedSpace.exp_eq_tsum ℂ, NormedSpace.expSeries_apply_eq] using
        (NormedSpace.expSeries_summable' (𝕂 := ℂ) lam).hasSum
    exact hcexp.smul_const v
  have hfun : (fun k : ℕ => ((k.factorial : ℂ)⁻¹) • (Matrix.toEuclideanLin M)^[k] v) =
      (fun k : ℕ => ((k.factorial : ℂ)⁻¹ * lam ^ k) • v) := by
    ext k; rw [hpow k, smul_smul]
  rw [hfun] at hs1
  exact hs1.unique hs2

private lemma exp_apply_eq_of_eq_on_invariant {n : ℕ}
    {U : Submodule ℂ (EuclideanSpace ℂ (Qubits n))}
    {A B : Matrix (Qubits n) (Qubits n) ℂ}
    (hA : ∀ v ∈ U, Matrix.toEuclideanLin A v ∈ U)
    (heq : ∀ v ∈ U, Matrix.toEuclideanLin A v = Matrix.toEuclideanLin B v)
    {v : EuclideanSpace ℂ (Qubits n)} (hv : v ∈ U) :
    Matrix.toEuclideanLin (NormedSpace.exp A) v = Matrix.toEuclideanLin (NormedSpace.exp B) v := by
  have hpow : ∀ k : ℕ, ∀ u ∈ U,
      (Matrix.toEuclideanLin A)^[k] u = (Matrix.toEuclideanLin B)^[k] u := by
    intro k
    induction k with
    | zero => intro u _; rfl
    | succ k ih =>
      intro u hu
      rw [Function.iterate_succ_apply', Function.iterate_succ_apply', ← ih u hu]
      exact heq _ (by
        clear ih
        induction k with
        | zero => exact hu
        | succ t iht => rw [Function.iterate_succ_apply']; exact hA _ iht)
  have hsA := exp_apply_hasSum A v
  have hsB := exp_apply_hasSum B v
  have hfun : (fun k : ℕ => ((k.factorial : ℂ)⁻¹) • (Matrix.toEuclideanLin A)^[k] v) =
      (fun k : ℕ => ((k.factorial : ℂ)⁻¹) • (Matrix.toEuclideanLin B)^[k] v) := by
    ext k; rw [hpow k v hv]
  rw [hfun] at hsA
  exact hsA.unique hsB

private lemma exists_su_transfer {n : ℕ} {U : Submodule ℂ (EuclideanSpace ℂ (Qubits n))}
    {a u w : EuclideanSpace ℂ (Qubits n)}
    (ha : a ∈ U) (hu : u ∈ U) (hw : w ∈ U)
    (hna : ‖a‖ = 1) (hnu : ‖u‖ = 1) (hnw : ‖w‖ = 1)
    (haw : inner ℂ a w = 0)
    (hu_span : u = inner ℂ a u • a + inner ℂ w u • w) :
    ∃ H0 : Matrix (Qubits n) (Qubits n) ℂ, ∃ t : ℝ, IsSuOn U H0 ∧
      Matrix.toEuclideanLin (NormedSpace.exp ((-(Complex.I * (t : ℂ))) • H0)) a = u := by
  have hwa : inner ℂ w a = 0 := by rw [← inner_conj_symm, haw, map_zero]
  set α : ℂ := inner ℂ a u
  set β : ℂ := inner ℂ w u
  have hnorm_sum : ‖α‖ ^ 2 + ‖β‖ ^ 2 = 1 := by
    have h1 : inner ℂ u u = 1 := by rw [inner_self_eq_norm_sq_to_K, hnu]; simp
    conv_lhs at h1 => rw [hu_span]
    rw [inner_add_left, inner_add_right, inner_add_right, inner_smul_left, inner_smul_right,
      inner_smul_left, inner_smul_right, inner_smul_left, inner_smul_right,
      inner_smul_left, inner_smul_right, inner_self_eq_norm_sq_to_K, inner_self_eq_norm_sq_to_K,
      hna, hnw, haw, hwa] at h1
    simp only [RCLike.ofReal_one, one_pow, mul_one, mul_zero, add_zero, zero_add] at h1
    have hre := congrArg Complex.re h1
    simp only [Complex.add_re, Complex.mul_re, Complex.conj_re, Complex.conj_im, Complex.one_re] at hre
    have hα : ‖α‖ ^ 2 = α.re * α.re + α.im * α.im := by rw [Complex.sq_norm, Complex.normSq_apply]
    have hβ : ‖β‖ ^ 2 = β.re * β.re + β.im * β.im := by rw [Complex.sq_norm, Complex.normSq_apply]
    linarith
  -- Let x0 = β.im, y0 = β.re, z0 = α.im, c0 = α.re; c0^2 + x0^2 + y0^2 + z0^2 = 1
  set c0 : ℝ := α.re
  set z0 : ℝ := α.im
  set y0 : ℝ := β.re
  set x0 : ℝ := β.im
  have hsq : c0 ^ 2 + (x0 ^ 2 + y0 ^ 2 + z0 ^ 2) = 1 := by
    have hα : ‖α‖ ^ 2 = c0 ^ 2 + z0 ^ 2 := by rw [Complex.sq_norm, Complex.normSq_apply]; ring
    have hβ : ‖β‖ ^ 2 = y0 ^ 2 + x0 ^ 2 := by rw [Complex.sq_norm, Complex.normSq_apply]; ring
    linarith
  set s : ℝ := Real.sqrt (x0 ^ 2 + y0 ^ 2 + z0 ^ 2)
  have hs_nonneg : 0 ≤ s := Real.sqrt_nonneg _
  have hs_sq : s ^ 2 = x0 ^ 2 + y0 ^ 2 + z0 ^ 2 := Real.sq_sqrt (by positivity)
  have hc0_le : -1 ≤ c0 ∧ c0 ≤ 1 := by
    have hle1 : c0 ^ 2 ≤ 1 := by nlinarith
    constructor <;> nlinarith
  by_cases hs0 : s = 0
  · -- s = 0 means x0 = y0 = z0 = 0 and c0 = ±1
    have hx0 : x0 = 0 := by nlinarith
    have hy0 : y0 = 0 := by nlinarith
    have hz0 : z0 = 0 := by nlinarith
    have hβ0 : β = 0 := Complex.ext hy0 hx0
    have hc0_sq : c0 ^ 2 = 1 := by nlinarith
    rcases sq_eq_one_iff.mp hc0_sq with hc1 | hcm1
    · -- α = 1, β = 0, so u = a
      have hα1 : α = 1 := Complex.ext hc1 hz0
      have hua : u = a := by rw [hu_span, hα1, hβ0, one_smul, zero_smul, add_zero]
      refine ⟨0, 0, ⟨by simp [Matrix.IsHermitian], fun _ _ => by simp, fun _ _ => by simp, by simp⟩, ?_⟩
      simp [hua, NormedSpace.exp_zero, toEuclideanLin_one_apply]
    · -- α = -1, β = 0, so u = -a; take H0 = |a⟩⟨a| - |w⟩⟨w|, t = π
      have hαm1 : α = -1 := Complex.ext (by simp [c0, hcm1]) (by simp [z0, hz0])
      have hua : u = -a := by rw [hu_span, hαm1, hβ0, neg_one_smul, zero_smul, add_zero]
      let H0 := rankOne a a - rankOne w w
      have hH0_su : IsSuOn U H0 := by
        refine ⟨?_, ?_, ?_, ?_⟩
        · change (rankOne a a - rankOne w w)ᴴ = rankOne a a - rankOne w w
          rw [Matrix.conjTranspose_sub, rankOne_conjTranspose, rankOne_conjTranspose]
        · intro ψ _; simp only [H0, map_sub, LinearMap.sub_apply, rankOne_apply]
          exact U.sub_mem (U.smul_mem _ ha) (U.smul_mem _ hw)
        · intro ψ hψ; rw [Submodule.mem_orthogonal] at hψ
          simp [H0, rankOne_apply, hψ a ha, hψ w hw]
        · rw [Matrix.trace_sub, rankOne_trace, rankOne_trace,
            inner_self_eq_norm_sq_to_K, inner_self_eq_norm_sq_to_K, hna, hnw, sub_self]
      refine ⟨H0, Real.pi, hH0_su, ?_⟩
      have hH0a : Matrix.toEuclideanLin ((-(Complex.I * (Real.pi : ℂ))) • H0) a =
          (-(Complex.I * (Real.pi : ℂ))) • a := by
        simp [H0, rankOne_apply, inner_self_eq_norm_sq_to_K, hna, hwa]
      rw [exp_apply_eigenvector hH0a, hua]
      have hexp : Complex.exp (-(Complex.I * (Real.pi : ℂ))) = -1 := by
        rw [Complex.exp_neg, mul_comm, Complex.exp_pi_mul_I, inv_neg, inv_one]
      rw [hexp, neg_one_smul]
  · -- s > 0: take θ = Real.arccos c0, n = (-x0/s, -y0/s, -z0/s)
    have hs_pos : 0 < s := lt_of_le_of_ne hs_nonneg (Ne.symm hs0)
    set θ : ℝ := Real.arccos c0
    have hcosθ : Real.cos θ = c0 := Real.cos_arccos hc0_le.1 hc0_le.2
    have hsinθ : Real.sin θ = s := by
      rw [Real.sin_arccos]; dsimp only [s]; congr 1; linarith
    let nx : ℝ := -x0 / s
    let ny : ℝ := -y0 / s
    let nz : ℝ := -z0 / s
    have hn_sq : nx ^ 2 + ny ^ 2 + nz ^ 2 = 1 := by
      dsimp only [nx, ny, nz]
      field_simp [hs_pos.ne']
      linarith
    let Xaw := rankOne a w + rankOne w a
    let Yaw := Complex.I • (rankOne a w - rankOne w a)
    let Zaw := rankOne a a - rankOne w w
    let H0 : Matrix (Qubits n) (Qubits n) ℂ :=
      (nx : ℂ) • Xaw + (ny : ℂ) • Yaw + (nz : ℂ) • Zaw
    have hH0_su : IsSuOn U H0 := by
      have hX_h : Xaw.IsHermitian := by
        change (rankOne a w + rankOne w a)ᴴ = _
        rw [Matrix.conjTranspose_add, rankOne_conjTranspose, rankOne_conjTranspose, add_comm]
      have hY_h : Yaw.IsHermitian := by
        change (Complex.I • (rankOne a w - rankOne w a))ᴴ = _
        rw [Matrix.conjTranspose_smul, Matrix.conjTranspose_sub, rankOne_conjTranspose,
          rankOne_conjTranspose]
        have hI : star Complex.I = -Complex.I := by simp
        rw [hI, neg_smul, ← smul_neg, neg_sub]
      have hZ_h : Zaw.IsHermitian := by
        change (rankOne a a - rankOne w w)ᴴ = _
        rw [Matrix.conjTranspose_sub, rankOne_conjTranspose, rankOne_conjTranspose]
      have hsmul_h : ∀ (r : ℝ) (M : Matrix (Qubits n) (Qubits n) ℂ),
          M.IsHermitian → ((r : ℂ) • M).IsHermitian := by
        intro r M hM; change ((r : ℂ) • M)ᴴ = _
        rw [Matrix.conjTranspose_smul, Complex.star_def, Complex.conj_ofReal, hM.eq]
      refine ⟨((hsmul_h _ _ hX_h).add (hsmul_h _ _ hY_h)).add (hsmul_h _ _ hZ_h), ?_, ?_, ?_⟩
      · intro ψ _
        simp only [H0, Xaw, Yaw, Zaw, map_add, map_sub, map_smul, LinearMap.add_apply,
          LinearMap.sub_apply, LinearMap.smul_apply, rankOne_apply]
        refine U.add_mem (U.add_mem ?_ ?_) ?_
        · exact U.smul_mem _ (U.add_mem (U.smul_mem _ ha) (U.smul_mem _ hw))
        · exact U.smul_mem _ (U.smul_mem _ (U.sub_mem (U.smul_mem _ ha) (U.smul_mem _ hw)))
        · exact U.smul_mem _ (U.sub_mem (U.smul_mem _ ha) (U.smul_mem _ hw))
      · intro ψ hψ; rw [Submodule.mem_orthogonal] at hψ
        simp only [H0, Xaw, Yaw, Zaw, map_add, map_sub, map_smul, LinearMap.add_apply,
          LinearMap.sub_apply, LinearMap.smul_apply, rankOne_apply, hψ a ha, hψ w hw,
          zero_smul, smul_zero, add_zero, sub_self]
      · simp only [H0, Xaw, Yaw, Zaw, Matrix.trace_add, Matrix.trace_sub, Matrix.trace_smul,
          rankOne_trace, haw, hwa, inner_self_eq_norm_sq_to_K, hna, hnw]
        simp
    -- Compute H0 a and H0 w, and verify H0 (H0 a) = a!
    have hH0a : Matrix.toEuclideanLin H0 a = (nz : ℂ) • a + ((nx : ℂ) - Complex.I * (ny : ℂ)) • w := by
      simp only [H0, Xaw, Yaw, Zaw, map_add, map_sub, map_smul, LinearMap.add_apply,
        LinearMap.sub_apply, LinearMap.smul_apply, rankOne_apply, hwa, inner_self_eq_norm_sq_to_K,
        hna, RCLike.ofReal_one, one_pow, zero_smul, zero_add, sub_zero, zero_sub, one_smul,
        smul_neg, smul_smul, sub_smul]
      rw [mul_comm (ny : ℂ) Complex.I]; abel
    have hH0w : Matrix.toEuclideanLin H0 w = ((nx : ℂ) + Complex.I * (ny : ℂ)) • a - (nz : ℂ) • w := by
      simp only [H0, Xaw, Yaw, Zaw, map_add, map_sub, map_smul, LinearMap.add_apply,
        LinearMap.sub_apply, LinearMap.smul_apply, rankOne_apply, haw, inner_self_eq_norm_sq_to_K,
        hnw, RCLike.ofReal_one, one_pow, zero_smul, add_zero, sub_zero, zero_sub, one_smul,
        smul_neg, smul_smul, add_smul]
      rw [mul_comm (ny : ℂ) Complex.I]; abel
    have hH0_sq_a : Matrix.toEuclideanLin H0 (Matrix.toEuclideanLin H0 a) = a := by
      rw [hH0a, map_add, map_smul, map_smul, hH0a, hH0w]
      have h1 : (nz : ℂ) • ((nz : ℂ) • a + ((nx : ℂ) - Complex.I * (ny : ℂ)) • w) +
          ((nx : ℂ) - Complex.I * (ny : ℂ)) • (((nx : ℂ) + Complex.I * (ny : ℂ)) • a - (nz : ℂ) • w) =
          (((nz : ℂ) ^ 2 + ((nx : ℂ) - Complex.I * (ny : ℂ)) * ((nx : ℂ) + Complex.I * (ny : ℂ))) • a) := by
        simp only [smul_add, smul_sub, smul_smul]
        have hwa_c : (nz : ℂ) * ((nx : ℂ) - Complex.I * (ny : ℂ)) =
            ((nx : ℂ) - Complex.I * (ny : ℂ)) * (nz : ℂ) := mul_comm _ _
        rw [hwa_c, add_smul, sq]; abel
      rw [h1]
      have hc : (nz : ℂ) ^ 2 + ((nx : ℂ) - Complex.I * (ny : ℂ)) * ((nx : ℂ) + Complex.I * (ny : ℂ)) = 1 := by
        have hI2 : Complex.I * Complex.I = -1 := Complex.I_mul_I
        calc (nz : ℂ) ^ 2 + ((nx : ℂ) - Complex.I * (ny : ℂ)) * ((nx : ℂ) + Complex.I * (ny : ℂ))
            = (nz : ℂ) ^ 2 + (nx : ℂ) ^ 2 - (Complex.I * Complex.I) * (ny : ℂ) ^ 2 := by ring
          _ = (nz : ℂ) ^ 2 + (nx : ℂ) ^ 2 - (-1) * (ny : ℂ) ^ 2 := by rw [hI2]
          _ = ((nx ^ 2 + ny ^ 2 + nz ^ 2 : ℝ) : ℂ) := by push_cast; ring
          _ = 1 := by rw [hn_sq]; simp
      rw [hc, one_smul]
    -- Split a = ep + em into +1 and -1 eigenvectors of H0!
    let ep := (1 / 2 : ℂ) • (a + Matrix.toEuclideanLin H0 a)
    let em := (1 / 2 : ℂ) • (a - Matrix.toEuclideanLin H0 a)
    have ha_split : a = ep + em := by
      dsimp only [ep, em]; rw [← smul_add, add_add_sub_cancel, ← two_smul ℂ a, smul_smul]; norm_num
    have hep_eig : Matrix.toEuclideanLin ((-(Complex.I * (θ : ℂ))) • H0) ep =
        (-(Complex.I * (θ : ℂ))) • ep := by
      have h1 : Matrix.toEuclideanLin H0 ep = ep := by
        dsimp only [ep]; rw [map_smul, map_add, hH0_sq_a, add_comm]
      rw [map_smul (Matrix.toEuclideanLin), LinearMap.smul_apply, h1]
    have hem_eig : Matrix.toEuclideanLin ((-(Complex.I * (θ : ℂ))) • H0) em =
        (Complex.I * (θ : ℂ)) • em := by
      have h1 : Matrix.toEuclideanLin H0 em = -em := by
        dsimp only [em]; rw [map_smul, map_sub, hH0_sq_a, ← smul_neg, neg_sub]
      rw [map_smul (Matrix.toEuclideanLin), LinearMap.smul_apply, h1, smul_neg, neg_smul, neg_neg]
    refine ⟨H0, θ, hH0_su, ?_⟩
    conv_lhs => rw [ha_split]
    rw [map_add, exp_apply_eigenvector hep_eig, exp_apply_eigenvector hem_eig]
    -- Combine ep and em into cos θ • a - i sin θ • H0 a
    have hcomb : Complex.exp (-(Complex.I * (θ : ℂ))) • ep + Complex.exp (Complex.I * (θ : ℂ)) • em =
        (Complex.cos (θ : ℂ)) • a - (Complex.I * Complex.sin (θ : ℂ)) • Matrix.toEuclideanLin H0 a := by
      dsimp only [ep, em]
      rw [smul_smul, smul_smul, smul_add, smul_sub]
      have h1 : (Complex.exp (-(Complex.I * (θ : ℂ))) * (1 / 2)) • a +
          (Complex.exp (Complex.I * (θ : ℂ)) * (1 / 2)) • a = Complex.cos (θ : ℂ) • a := by
        rw [← add_smul, Complex.cos]; congr 1; ring
      have h2 : (Complex.exp (-(Complex.I * (θ : ℂ))) * (1 / 2)) • Matrix.toEuclideanLin H0 a -
          (Complex.exp (Complex.I * (θ : ℂ)) * (1 / 2)) • Matrix.toEuclideanLin H0 a =
          -(Complex.I * Complex.sin (θ : ℂ)) • Matrix.toEuclideanLin H0 a := by
        rw [← sub_smul, Complex.sin]
        congr 1
        field_simp [Complex.I_ne_zero]
        ring_nf; rw [Complex.I_sq]; ring
      calc (Complex.exp (-(Complex.I * (θ : ℂ))) * (1 / 2)) • a +
            (Complex.exp (-(Complex.I * (θ : ℂ))) * (1 / 2)) • Matrix.toEuclideanLin H0 a +
            ((Complex.exp (Complex.I * (θ : ℂ)) * (1 / 2)) • a -
              (Complex.exp (Complex.I * (θ : ℂ)) * (1 / 2)) • Matrix.toEuclideanLin H0 a)
          = ((Complex.exp (-(Complex.I * (θ : ℂ))) * (1 / 2)) • a +
              (Complex.exp (Complex.I * (θ : ℂ)) * (1 / 2)) • a) +
            ((Complex.exp (-(Complex.I * (θ : ℂ))) * (1 / 2)) • Matrix.toEuclideanLin H0 a -
              (Complex.exp (Complex.I * (θ : ℂ)) * (1 / 2)) • Matrix.toEuclideanLin H0 a) := by abel
        _ = Complex.cos (θ : ℂ) • a + -(Complex.I * Complex.sin (θ : ℂ)) • Matrix.toEuclideanLin H0 a := by
            rw [h1, h2]
        _ = Complex.cos (θ : ℂ) • a - (Complex.I * Complex.sin (θ : ℂ)) • Matrix.toEuclideanLin H0 a := by
            rw [neg_smul, ← sub_eq_add_neg]
    rw [hcomb, ← Complex.ofReal_cos, ← Complex.ofReal_sin, hcosθ, hsinθ, hH0a, smul_add,
      smul_smul, smul_smul, sub_add_eq_sub_sub, ← sub_smul, hu_span]
    have hcoeff_a : (c0 : ℂ) - Complex.I * (s : ℂ) * (nz : ℂ) = α := by
      dsimp only [nz]; push_cast
      have hsC : (s : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hs_pos.ne'
      field_simp [hsC]
      have hα_re : α = (c0 : ℂ) + (z0 : ℂ) * Complex.I := (Complex.re_add_im α).symm
      rw [hα_re]; ring
    have hcoeff_w : -(Complex.I * (s : ℂ) * ((nx : ℂ) - Complex.I * (ny : ℂ))) = β := by
      dsimp only [nx, ny]; push_cast
      have hsC : (s : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hs_pos.ne'
      have hβ_re : β = (y0 : ℂ) + (x0 : ℂ) * Complex.I := (Complex.re_add_im β).symm
      rw [hβ_re]
      field_simp [hsC]
      ring_nf; rw [Complex.I_sq]; ring
    rw [hcoeff_a, sub_eq_add_neg, ← neg_smul, hcoeff_w]

private lemma exists_orth_unit_span {n : ℕ} {U : Submodule ℂ (EuclideanSpace ℂ (Qubits n))}
    {a u : EuclideanSpace ℂ (Qubits n)} (ha : a ∈ U) (hu : u ∈ U) (hna : ‖a‖ = 1)
    (hdim : 2 ≤ Module.finrank ℂ U) :
    ∃ w ∈ U, ‖w‖ = 1 ∧ inner ℂ a w = 0 ∧ u = inner ℂ a u • a + inner ℂ w u • w := by
  let r := u - inner ℂ a u • a
  have hr_mem : r ∈ U := U.sub_mem hu (U.smul_mem _ ha)
  have hr_orth : inner ℂ a r = 0 := by
    simp [r, inner_sub_right, inner_smul_right, inner_self_eq_norm_sq_to_K, hna]
  by_cases hr0 : r = 0
  · -- u = inner a u • a; pick any unit vector w ∈ U orthogonal to a using finrank ≥ 2
    have hne : U ⊓ (Submodule.span ℂ {a})ᗮ ≠ ⊥ := by
      intro hbot
      -- If U ⊓ (span {a})ᗮ = ⊥, then finrank U ≤ 1
      have hle : Module.finrank ℂ U ≤ Module.finrank ℂ (Submodule.span ℂ {a}) := by
        have h1 := Submodule.finrank_sup_add_finrank_inf_eq U (Submodule.span ℂ {a})ᗮ
        rw [hbot, finrank_bot, add_zero] at h1
        have h2 := Submodule.finrank_le (U ⊔ (Submodule.span ℂ {a})ᗮ)
        have h3 := Submodule.finrank_add_finrank_orthogonal (Submodule.span ℂ {a})
        omega
      have h4 : Module.finrank ℂ (Submodule.span ℂ {a}) ≤ 1 := finrank_span_le_card {a} |> le_trans <| by simp
      omega
    obtain ⟨v, hv, hv0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hne
    let w := (((‖v‖⁻¹ : ℝ) : ℂ)) • v
    have hw_mem : w ∈ U := U.smul_mem _ hv.1
    have hnw : ‖w‖ = 1 := by
      dsimp only [w]
      rw [norm_smul, Complex.norm_real, Real.norm_eq_abs,
        abs_of_nonneg (inv_nonneg.mpr (norm_nonneg v)), inv_mul_cancel₀ (norm_ne_zero_iff.mpr hv0)]
    have haw : inner ℂ a w = 0 := by
      have hv_orth : v ∈ (Submodule.span ℂ {a})ᗮ := hv.2
      rw [Submodule.mem_orthogonal] at hv_orth
      dsimp only [w]; rw [inner_smul_right, hv_orth a (Submodule.mem_span_singleton_self a), mul_zero]
    have hu_eq : u = inner ℂ a u • a := sub_eq_zero.mp hr0
    have hwu : inner ℂ w u = 0 := by
      rw [hu_eq, inner_smul_right, ← inner_conj_symm w a, haw, map_zero, mul_zero]
    exact ⟨w, hw_mem, hnw, haw, by rw [hwu, zero_smul, add_zero, ← hu_eq]⟩
  · let w := (((‖r‖⁻¹ : ℝ) : ℂ)) • r
    have hw_mem : w ∈ U := U.smul_mem _ hr_mem
    have hnw : ‖w‖ = 1 := by
      dsimp only [w]
      rw [norm_smul, Complex.norm_real, Real.norm_eq_abs,
        abs_of_nonneg (inv_nonneg.mpr (norm_nonneg r)), inv_mul_cancel₀ (norm_ne_zero_iff.mpr hr0)]
    have haw : inner ℂ a w = 0 := by dsimp only [w]; rw [inner_smul_right, hr_orth, mul_zero]
    have hwu : inner ℂ w u = (‖r‖ : ℂ) := by
      have hru : inner ℂ r u = inner ℂ r r := by
        have hu' : u = inner ℂ a u • a + r := by simp [r]
        conv_lhs => rw [hu']
        rw [inner_add_right, inner_smul_right, ← inner_conj_symm r a, hr_orth, map_zero, mul_zero, zero_add]
      dsimp only [w]
      rw [inner_smul_left, hru, inner_self_eq_norm_sq_to_K, Complex.conj_ofReal]
      have hnr : (‖r‖ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr hr0)
      change ((‖r‖⁻¹ : ℝ) : ℂ) * ((‖r‖ : ℂ) ^ 2) = (‖r‖ : ℂ)
      push_cast; field_simp [hnr]
    have hu_span : u = inner ℂ a u • a + inner ℂ w u • w := by
      rw [hwu]; dsimp only [w]; rw [smul_smul]
      have hnr : (‖r‖ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr hr0)
      have hc : (‖r‖ : ℂ) * ((‖r‖⁻¹ : ℝ) : ℂ) = 1 := by push_cast; field_simp [hnr]
      rw [hc, one_smul]; simp [r]
    exact ⟨w, hw_mem, hnw, haw, hu_span⟩

private lemma exists_path_of_legalJ {k s : ℕ} (hk : 1 ≤ k) (hJ : LegalJ k s) :
    ∃ p : Fin k → ℕ, IsPath p ∧ p ⟨k - 1, by omega⟩ = s := by
  have hdim := (dfs_finrank k).1 s hJ s (legalM_self s)
  have hpos : 0 < Module.finrank ℂ (dfs k s s) := by
    by_contra h0
    have hz : Module.finrank ℂ (dfs k s s) = 0 := by omega
    rw [hz, zero_mul] at hdim
    have hr : 0 < (s + 1) * k.factorial := Nat.mul_pos (Nat.succ_pos s) (Nat.factorial_pos k)
    omega
  have hne : dfs k s s ≠ ⊥ := by intro h; rw [h, finrank_bot] at hpos; omega
  have hspan := (path_basis k hk).2.2 s hJ s (legalM_self s)
  by_contra hall
  push Not at hall
  have hbot : (⨆ (p : Fin k → ℕ) (_ : IsPath p ∧ p ⟨k - 1, by omega⟩ = s), pathSpace p s) = ⊥ := by
    rw [iSup_eq_bot]; intro p; rw [iSup_eq_bot]; rintro ⟨hp, hend⟩
    exact absurd hend (hall p hp)
  rw [hbot] at hspan
  exact hne hspan.symm

private lemma exists_two_paths_of_bounds {k s : ℕ} (hs1 : 1 ≤ s) (hsk : s + 2 ≤ k)
    (hpar : s % 2 = k % 2) :
    ∃ p1 p2 : Fin k → ℕ, IsPath p1 ∧ IsPath p2 ∧
      p1 ⟨k - 1, by omega⟩ = s ∧ p2 ⟨k - 1, by omega⟩ = s ∧ p1 ≠ p2 := by
  set a : ℕ := (k - s) / 2
  have ha : 1 ≤ a := by omega
  let p1 : Fin k → ℕ := fun i =>
    if (i : ℕ) < 2 * a then (if (i : ℕ) % 2 = 0 then 1 else 0) else (i : ℕ) + 1 - 2 * a
  have hp1 : IsPath p1 := by
    refine ⟨fun _ => by simp [p1]; omega, fun i hi => ?_⟩
    dsimp [p1]
    by_cases h1 : (i : ℕ) + 1 < 2 * a
    · have h0 : (i : ℕ) < 2 * a := by omega
      rw [if_pos h1, if_pos h0]
      by_cases he : (i : ℕ) % 2 = 0
      · rw [if_pos he, if_neg (by omega)]; right; rfl
      · rw [if_neg he, if_pos (by omega)]; left; rfl
    · by_cases h0 : (i : ℕ) < 2 * a
      · rw [if_neg h1, if_pos h0, if_neg (by omega)]; left; omega
      · rw [if_neg h1, if_neg h0]; left; omega
  have hp1_end : p1 ⟨k - 1, by omega⟩ = s := by dsimp [p1]; rw [if_neg (by omega)]; omega
  have hp1_one : p1 ⟨1, by omega⟩ = 0 := by dsimp [p1]; rw [if_pos (by omega)]
  by_cases hs2 : 2 ≤ s
  · let p2 : Fin k → ℕ := fun i =>
      if (i : ℕ) < s then (i : ℕ) + 1 else if ((i : ℕ) + 1 - s) % 2 = 0 then s else s - 1
    have hp2 : IsPath p2 := by
      refine ⟨fun _ => by simp [p2]; omega, fun i hi => ?_⟩
      dsimp [p2]
      by_cases h1 : (i : ℕ) + 1 < s
      · rw [if_pos h1, if_pos (by omega)]; left; rfl
      · by_cases h0 : (i : ℕ) < s
        · rw [if_neg h1, if_pos h0, if_neg (by omega)]; right; omega
        · rw [if_neg h1, if_neg h0]
          by_cases he : ((i : ℕ) + 1 - s) % 2 = 0
          · rw [if_pos he, if_neg (by omega)]; right; omega
          · rw [if_neg he, if_pos (by omega)]; left; omega
    have hp2_end : p2 ⟨k - 1, by omega⟩ = s := by dsimp [p2]; rw [if_neg (by omega), if_pos (by omega)]
    have hp2_one : p2 ⟨1, by omega⟩ = 2 := by dsimp [p2]; rw [if_pos (by omega)]
    refine ⟨p1, p2, hp1, hp2, hp1_end, hp2_end, fun h => ?_⟩
    have := congrFun h ⟨1, by omega⟩; omega
  · let p2 : Fin k → ℕ := fun i => if (i : ℕ) % 2 = 0 then 1 else 2
    have hp2 : IsPath p2 := by
      refine ⟨fun _ => by simp [p2], fun i hi => ?_⟩
      dsimp [p2]
      by_cases he : (i : ℕ) % 2 = 0
      · rw [if_pos he, if_neg (by omega)]; left; rfl
      · rw [if_neg he, if_pos (by omega)]; right; rfl
    have hp2_end : p2 ⟨k - 1, by omega⟩ = s := by dsimp [p2]; rw [if_pos (by omega)]; omega
    have hp2_one : p2 ⟨1, by omega⟩ = 2 := by dsimp [p2]
    refine ⟨p1, p2, hp1, hp2, hp1_end, hp2_end, fun h => ?_⟩
    have := congrFun h ⟨1, by omega⟩; omega

private lemma finrank_ge_two_of_two_orth_units {ι : Type*} [Fintype ι] [DecidableEq ι]
    {U : Submodule ℂ (EuclideanSpace ℂ ι)} {v1 v2 : EuclideanSpace ℂ ι}
    (hv1 : v1 ∈ U) (hv2 : v2 ∈ U) (hn1 : ‖v1‖ = 1) (hn2 : ‖v2‖ = 1) (horth : inner ℂ v1 v2 = 0) :
    2 ≤ Module.finrank ℂ U := by
  have hli : LinearIndependent ℂ (![⟨v1, hv1⟩, ⟨v2, hv2⟩] : Fin 2 → U) := by
    rw [Fintype.linearIndependent_iff]
    intro g hg
    have hval := congrArg (Subtype.val : U → EuclideanSpace ℂ ι) hg
    simp only [Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons,
      Submodule.coe_add, Submodule.coe_smul_of_tower, ZeroMemClass.coe_zero] at hval
    have h1 := congrArg (inner ℂ v1) hval
    rw [inner_add_right, inner_smul_right, inner_smul_right, inner_self_eq_norm_sq_to_K, hn1,
      horth, inner_zero_right] at h1
    have h2 := congrArg (inner ℂ v2) hval
    rw [inner_add_right, inner_smul_right, inner_smul_right, inner_self_eq_norm_sq_to_K, hn2,
      ← inner_conj_symm, horth, map_zero, inner_zero_right] at h2
    simp only [RCLike.ofReal_one, one_pow, mul_one, mul_zero, add_zero, zero_add] at h1 h2
    intro i; fin_cases i
    · exact h1
    · exact h2
  have := hli.fintype_card_le_finrank
  simpa using this

private lemma conj_xyz_step {n j2 : ℕ} {m2 : ℤ} {a a' b b' : EuclideanSpace ℂ (Qubits n)}
    {X Y Z H : Matrix (Qubits n) (Qubits n) ℂ} (t : ℝ)
    (hX : X ∈ sectorSet n j2) (hY : Y ∈ sectorSet n j2) (hZ : Z ∈ sectorSet n j2)
    (hHherm : H.IsHermitian) (hHlie : Complex.I • H ∈ exchangeLie n)
    (haction : ∀ ψ ∈ dfs n j2 m2,
      Matrix.toEuclideanLin X ψ = inner ℂ a' ψ • a + inner ℂ a ψ • a' ∧
      Matrix.toEuclideanLin Y ψ = Complex.I • (inner ℂ a' ψ • a - inner ℂ a ψ • a') ∧
      Matrix.toEuclideanLin Z ψ = inner ℂ a ψ • a - inner ℂ a' ψ • a')
    (hUa : Matrix.toEuclideanLin (NormedSpace.exp ((-(Complex.I * (t : ℂ))) • H)) a = b)
    (hUa' : Matrix.toEuclideanLin (NormedSpace.exp ((-(Complex.I * (t : ℂ))) • H)) a' = b') :
    let U := NormedSpace.exp ((-(Complex.I * (t : ℂ))) • H)
    let Udag := NormedSpace.exp ((Complex.I * (t : ℂ)) • H)
    (U * X * Udag ∈ sectorSet n j2) ∧
    (U * Y * Udag ∈ sectorSet n j2) ∧
    (U * Z * Udag ∈ sectorSet n j2) ∧
    (∀ ψ ∈ dfs n j2 m2,
      Matrix.toEuclideanLin (U * X * Udag) ψ = inner ℂ b' ψ • b + inner ℂ b ψ • b' ∧
      Matrix.toEuclideanLin (U * Y * Udag) ψ = Complex.I • (inner ℂ b' ψ • b - inner ℂ b ψ • b') ∧
      Matrix.toEuclideanLin (U * Z * Udag) ψ = inner ℂ b ψ • b - inner ℂ b' ψ • b') := by
  intro U Udag
  have hU_dag : Uᴴ = Udag := by
    dsimp only [U, Udag]; rw [exp_conjTranspose, Matrix.conjTranspose_smul, hHherm.eq]; congr 1; simp
  have hUdag_dfs : ∀ ψ ∈ dfs n j2 m2, Matrix.toEuclideanLin Udag ψ ∈ dfs n j2 m2 := by
    intro ψ hψ
    have hcC : Commute Udag (partialCasimir n n) :=
      exp_commute ((commute_partialCasimir_of_mem_exchangeLie hHlie).smul_left _)
    have hcZ : Commute Udag (sz n) :=
      exp_commute (((commute_partialS_of_mem_exchangeLie hHlie 2).smul_right (1 / 2 : ℂ)).smul_left _)
    refine ⟨?_, ?_⟩
    · change Matrix.toEuclideanLin Udag ψ ∈ casimirEigenspace n n j2
      rw [mem_casimirEigenspace_iff, ← toEuclideanLin_mul_apply, ← hcC.eq, toEuclideanLin_mul_apply,
        mem_casimirEigenspace_iff.mp hψ.1, map_smul]
    · change Matrix.toEuclideanLin Udag ψ ∈ szEigenspace n m2
      rw [mem_szEigenspace_iff, ← toEuclideanLin_mul_apply, ← hcZ.eq, toEuclideanLin_mul_apply,
        mem_szEigenspace_iff.mp hψ.2, map_smul]
  refine ⟨exp_conj_mem_sectorSet hHherm hHlie hX t,
    exp_conj_mem_sectorSet hHherm hHlie hY t,
    exp_conj_mem_sectorSet hHherm hHlie hZ t, fun ψ hψ => ?_⟩
  have h1 := haction _ (hUdag_dfs ψ hψ)
  have hinner_a : inner ℂ a (Matrix.toEuclideanLin Udag ψ) = inner ℂ b ψ := by
    rw [← hU_dag, ← inner_toEuclideanLin_left, hUa]
  have hinner_a' : inner ℂ a' (Matrix.toEuclideanLin Udag ψ) = inner ℂ b' ψ := by
    rw [← hU_dag, ← inner_toEuclideanLin_left, hUa']
  refine ⟨?_, ?_, ?_⟩
  · rw [toEuclideanLin_mul_apply, toEuclideanLin_mul_apply, h1.1, map_add, map_smul, map_smul,
      hUa, hUa', hinner_a, hinner_a']
  · rw [toEuclideanLin_mul_apply, toEuclideanLin_mul_apply, h1.2.1, map_smul, map_sub,
      map_smul, map_smul, hUa, hUa', hinner_a, hinner_a']
  · rw [toEuclideanLin_mul_apply, toEuclideanLin_mul_apply, h1.2.2, map_sub, map_smul, map_smul,
      hUa, hUa', hinner_a, hinner_a']

end MixAnySu2Aux

open MixAnySu2Aux

theorem solution (n jB : ℕ) (hjtop : jB + 3 < n) (hind : SectorUniversal (n - 1)) (m2 : ℤ)
    (u u' : EuclideanSpace ℂ (Qubits n))
    (hu : u ∈ dfs n (jB + 1) m2 ⊓ casimirEigenspace n (n - 1) jB)
    (hu' : u' ∈ dfs n (jB + 1) m2 ⊓ casimirEigenspace n (n - 1) (jB + 2))
    (hnu : ‖u‖ = 1) (hnu' : ‖u'‖ = 1) :
    ∃ X ∈ sectorSet n (jB + 1), ∃ Y ∈ sectorSet n (jB + 1), ∃ Z ∈ sectorSet n (jB + 1),
      ∀ ψ ∈ dfs n (jB + 1) m2,
        Matrix.toEuclideanLin X ψ = inner ℂ u' ψ • u + inner ℂ u ψ • u' ∧
        Matrix.toEuclideanLin Y ψ = Complex.I • (inner ℂ u' ψ • u - inner ℂ u ψ • u') ∧
        Matrix.toEuclideanLin Z ψ = inner ℂ u ψ • u - inner ℂ u' ψ • u' := by
  cases n with
  | zero => omega
  | succ m =>
  have hm_eq : m + 1 - 1 = m := Nat.add_sub_cancel m 1
  rw [hm_eq] at hind hu hu'
  have hu_ne : u ≠ 0 := by intro h; rw [h, norm_zero] at hnu; norm_num at hnu
  have hJn : LegalJ (m + 1) (jB + 1) := legalJ_of_ne_zero_mem_dfs hu.1 hu_ne
  have hm2 : LegalM (jB + 1) m2 := legalM_of_ne_zero_mem_dfs hJn hu.1 hu_ne
  have hpar_m : (jB + 1) % 2 = (m + 1) % 2 := hJn.2
  have hm4 : 4 ≤ m := by omega
  -- Construct two distinct prefixes of length m - 1 ending at jB + 1, and a TT prefix ending at jB + 3
  obtain ⟨g1, g2, hg1, hg2, hg1_end, hg2_end, hg12⟩ :=
    exists_two_paths_of_bounds (k := m - 1) (s := jB + 1) (by omega) (by omega) (by omega)
  obtain ⟨rPre, hrPre, hrPre_end⟩ :=
    exists_path_of_legalJ (k := m - 1) (s := jB + 3) (by omega) ⟨by omega, by omega⟩
  -- Build paths pB, pT (from g1), qB (from g2), rT (from rPre) on Fin (m + 1)
  let mkPath : (Fin (m - 1) → ℕ) → ℕ → (Fin (m + 1) → ℕ) := fun pre mid i =>
    if h : (i : ℕ) < m - 1 then pre ⟨i.1, h⟩ else if (i : ℕ) = m - 1 then mid else jB + 1
  have hmk_path : ∀ (pre : Fin (m - 1) → ℕ) (hpre : IsPath pre) (s mid : ℕ),
      pre ⟨m - 1 - 1, by omega⟩ = s →
      (mid = s + 1 ∨ mid + 1 = s) → (jB + 1 = mid + 1 ∨ jB + 1 + 1 = mid) →
      IsPath (mkPath pre mid) := by
    intro pre hpre s mid hsend h1 h2
    refine ⟨fun _ => ?_, fun k hk => ?_⟩
    · simp [mkPath, show 0 < m - 1 by omega, hpre.1 (by omega)]
    · dsimp [mkPath]
      by_cases hk1 : (k : ℕ) + 1 < m - 1
      · rw [dif_pos hk1, dif_pos (by omega)]; exact hpre.2 ⟨k.1, by omega⟩ hk1
      · by_cases hk0 : (k : ℕ) < m - 1
        · rw [dif_neg hk1, if_pos (by omega), dif_pos hk0]
          have hval : pre ⟨k.1, hk0⟩ = s := by convert hsend using 2; ext; dsimp; omega
          rwa [hval]
        · rw [dif_neg hk1, if_neg (by omega), dif_neg hk0, if_pos (by omega)]
          exact h2
  let pB := mkPath g1 jB
  let pT := mkPath g1 (jB + 2)
  let qB := mkPath g2 jB
  let rT := mkPath rPre (jB + 2)
  have hpB : IsPath pB := hmk_path g1 hg1 (jB + 1) jB hg1_end (Or.inr rfl) (Or.inl rfl)
  have hpT : IsPath pT := hmk_path g1 hg1 (jB + 1) (jB + 2) hg1_end (Or.inl rfl) (Or.inr rfl)
  have hqB : IsPath qB := hmk_path g2 hg2 (jB + 1) jB hg2_end (Or.inr rfl) (Or.inl rfl)
  have hrT : IsPath rT := hmk_path rPre hrPre (jB + 3) (jB + 2) hrPre_end (Or.inr rfl) (Or.inr rfl)
  have hmk_end : ∀ pre mid, mkPath pre mid ⟨m, by omega⟩ = jB + 1 := fun pre mid => by
    dsimp [mkPath]; rw [dif_neg (by omega), if_neg (by omega)]
  have hmk_mid : ∀ pre mid, mkPath pre mid ⟨m - 1, by omega⟩ = mid := fun pre mid => by
    dsimp [mkPath]; rw [dif_neg (by omega), if_pos rfl]
  -- Pick unit vectors a ∈ pathSpace pB m2, a' ∈ pathSpace pT m2, b2 ∈ pathSpace qB m2, t2 ∈ pathSpace rT m2
  have hdim_pB : Module.finrank ℂ (pathSpace pB m2) = 1 :=
    (path_basis (m + 1) (by omega)).1 pB hpB m2 (by convert hm2 using 2; exact hmk_end _ _)
  have hdim_pT : Module.finrank ℂ (pathSpace pT m2) = 1 :=
    (path_basis (m + 1) (by omega)).1 pT hpT m2 (by convert hm2 using 2; exact hmk_end _ _)
  have hdim_qB : Module.finrank ℂ (pathSpace qB m2) = 1 :=
    (path_basis (m + 1) (by omega)).1 qB hqB m2 (by convert hm2 using 2; exact hmk_end _ _)
  have hdim_rT : Module.finrank ℂ (pathSpace rT m2) = 1 :=
    (path_basis (m + 1) (by omega)).1 rT hrT m2 (by convert hm2 using 2; exact hmk_end _ _)
  obtain ⟨a, ha, hna⟩ := exists_unit_of_finrank_eq_one hdim_pB
  obtain ⟨a', ha', hna'⟩ := exists_unit_of_finrank_eq_one hdim_pT
  obtain ⟨b2, hb2, hnb2⟩ := exists_unit_of_finrank_eq_one hdim_qB
  obtain ⟨t2, ht2, hnt2⟩ := exists_unit_of_finrank_eq_one hdim_rT
  -- Step 1: Apply M10 (mix_partner_su2) to (a, a')
  obtain ⟨X0, hX0, Y0, hY0, Z0, hZ0, hact0⟩ :=
    mix_partner_su2 (m + 1) jB hjtop (by simpa [hm_eq] using hind) m2 pB pT hpB hpT
      (fun k hk => by dsimp [pB, pT, mkPath]; rw [dif_pos (by omega), dif_pos (by omega)])
      (by
        have h1 : pB ⟨m - 2, by omega⟩ = jB + 1 := by
          dsimp [pB, mkPath]; rw [dif_pos (by omega)]; convert hg1_end using 2; ext; dsimp; omega
        convert h1 using 2; ext; dsimp; omega)
      (by convert hmk_mid g1 jB using 2; ext; dsimp; omega)
      (by exact hmk_end g1 jB)
      (by convert hmk_mid g1 (jB + 2) using 2; ext; dsimp; omega)
      (by exact hmk_end g1 (jB + 2))
      a a' ha ha' hna hna'
  -- Step 2: Check membership and finrank ≥ 2 for B and T
  set B := dfs (m + 1) (jB + 1) m2 ⊓ casimirEigenspace (m + 1) m jB
  set T := dfs (m + 1) (jB + 1) m2 ⊓ casimirEigenspace (m + 1) m (jB + 2)
  have hmem_sub : ∀ (p : Fin (m + 1) → ℕ) (mid : ℕ), p ⟨m, by omega⟩ = jB + 1 →
      p ⟨m - 1, by omega⟩ = mid →
      ∀ v ∈ pathSpace p m2, v ∈ dfs (m + 1) (jB + 1) m2 ⊓ casimirEigenspace (m + 1) m mid := by
    intro p mid h1 h2 v hv
    refine ⟨pathSpace_le_dfs_of_end (by omega) h1 hv, ?_⟩
    have hk := (mem_pathSpace_iff.mp hv).1 ⟨m - 1, by omega⟩
    have hm1 : (⟨m - 1, by omega⟩ : Fin (m + 1)).1 + 1 = m := by dsimp; omega
    rw [hm1, h2] at hk; exact mem_casimirEigenspace_iff.mpr hk
  have ha_B : a ∈ B := hmem_sub pB jB (hmk_end _ _) (hmk_mid _ _) a ha
  have hb2_B : b2 ∈ B := hmem_sub qB jB (hmk_end _ _) (hmk_mid _ _) b2 hb2
  have ha'_T : a' ∈ T := hmem_sub pT (jB + 2) (hmk_end _ _) (hmk_mid _ _) a' ha'
  have ht2_T : t2 ∈ T := hmem_sub rT (jB + 2) (hmk_end _ _) (hmk_mid _ _) t2 ht2
  have hpB_ne_qB : pB ≠ qB := fun h => hg12 (by
    ext k; have hk := congrFun h ⟨k.1, by omega⟩
    dsimp [pB, qB, mkPath] at hk; rw [if_pos k.isLt, if_pos k.isLt] at hk; exact hk)
  have hpT_ne_rT : pT ≠ rT := fun h => by
    have hk := congrFun h ⟨m - 2, by omega⟩
    dsimp [pT, rT, mkPath] at hk; rw [dif_pos (by omega), dif_pos (by omega)] at hk
    have h1 : g1 ⟨m - 2, by omega⟩ = jB + 1 := by convert hg1_end using 2; ext; dsimp; omega
    have h2 : rPre ⟨m - 2, by omega⟩ = jB + 3 := by convert hrPre_end using 2; ext; dsimp; omega
    omega
  have hdim_B : 2 ≤ Module.finrank ℂ B :=
    finrank_ge_two_of_two_orth_units ha_B hb2_B hna hnb2
      ((Submodule.isOrtho_iff_inner_eq.mp ((path_basis (m + 1) (by omega)).2.1 pB qB hpB hqB hpB_ne_qB m2)) a ha b2 hb2)
  have hdim_T : 2 ≤ Module.finrank ℂ T :=
    finrank_ge_two_of_two_orth_units ha'_T ht2_T hna' hnt2
      ((Submodule.isOrtho_iff_inner_eq.mp ((path_basis (m + 1) (by omega)).2.1 pT rT hpT hrT hpT_ne_rT m2)) a' ha' t2 ht2)
  -- Step 3: Conjugate a ↦ u fixing a' using H_B = lift M_B
  obtain ⟨wB, hwB, hnwB, hawB, hu_span⟩ := exists_orth_unit_span ha_B hu hna hdim_B
  obtain ⟨HB0, tB, hHB0_su, hHB0_exp⟩ := exists_su_transfer ha_B hu hwB hna hnu hnwB hawB hu_span
  obtain ⟨MB, hMB_mem, hMB_eq⟩ := lift_reachesSu_B (by omega) ⟨by omega, by omega⟩ hind hm2 hHB0_su
  set HB := lift MB
  have hHB_herm : HB.IsHermitian := lift_isHermitian hMB_mem.1
  have hHB_lie : Complex.I • HB ∈ exchangeLie (m + 1) := lift_mem_exchangeLie hMB_mem.2.1
  have hUB_a : Matrix.toEuclideanLin (NormedSpace.exp ((-(Complex.I * (tB : ℂ))) • HB)) a = u := by
    have heq := exp_apply_eq_of_eq_on_invariant (U := B)
      (A := (-(Complex.I * (tB : ℂ))) • HB) (B := (-(Complex.I * (tB : ℂ))) • HB0)
      (fun v hv => by
        rw [map_smul, LinearMap.smul_apply, hMB_eq v hv]; exact B.smul_mem _ (hHB0_su.2.1 v hv))
      (fun v hv => by rw [map_smul, map_smul, LinearMap.smul_apply, LinearMap.smul_apply, hMB_eq v hv])
      ha_B
    rw [heq, hHB0_exp]
  have hUB_a' : Matrix.toEuclideanLin (NormedSpace.exp ((-(Complex.I * (tB : ℂ))) • HB)) a' = a' := by
    have h0 : Matrix.toEuclideanLin ((-(Complex.I * (tB : ℂ))) • HB) a' = (0 : ℂ) • a' := by
      rw [map_smul, LinearMap.smul_apply, lift_vanish_of_mem_sectorSet hMB_mem (by omega) ha'_T.2,
        smul_zero, zero_smul]
    rw [exp_apply_eigenvector h0, Complex.exp_zero, one_smul]
  obtain ⟨hX1, hY1, hZ1, hact1⟩ :=
    conj_xyz_step tB hX0 hY0 hZ0 hHB_herm hHB_lie hact0 hUB_a hUB_a'
  -- Step 4: Conjugate a' ↦ u' fixing u using H_T = lift M_T
  obtain ⟨wT, hwT, hnwT, hawT, hu'_span⟩ := exists_orth_unit_span ha'_T hu' hna' hdim_T
  obtain ⟨HT0, tT, hHT0_su, hHT0_exp⟩ := exists_su_transfer ha'_T hu' hwT hna' hnu' hnwT hawT hu'_span
  have hm2_T : LegalM (jB + 2 - 1) m2 := hm2
  obtain ⟨MT, hMT_mem, hMT_eq⟩ := lift_reachesSu_T (by omega) (by omega) ⟨by omega, by omega⟩ hind hm2_T hHT0_su
  set HT := lift MT
  have hHT_herm : HT.IsHermitian := lift_isHermitian hMT_mem.1
  have hHT_lie : Complex.I • HT ∈ exchangeLie (m + 1) := lift_mem_exchangeLie hMT_mem.2.1
  have hUT_a' : Matrix.toEuclideanLin (NormedSpace.exp ((-(Complex.I * (tT : ℂ))) • HT)) a' = u' := by
    have heq := exp_apply_eq_of_eq_on_invariant (U := T)
      (A := (-(Complex.I * (tT : ℂ))) • HT) (B := (-(Complex.I * (tT : ℂ))) • HT0)
      (fun v hv => by
        rw [map_smul, LinearMap.smul_apply, hMT_eq v hv]; exact T.smul_mem _ (hHT0_su.2.1 v hv))
      (fun v hv => by rw [map_smul, map_smul, LinearMap.smul_apply, LinearMap.smul_apply, hMT_eq v hv])
      ha'_T
    rw [heq, hHT0_exp]
  have hUT_u : Matrix.toEuclideanLin (NormedSpace.exp ((-(Complex.I * (tT : ℂ))) • HT)) u = u := by
    have h0 : Matrix.toEuclideanLin ((-(Complex.I * (tT : ℂ))) • HT) u = (0 : ℂ) • u := by
      rw [map_smul, LinearMap.smul_apply, lift_vanish_of_mem_sectorSet hMT_mem (by omega) hu.2,
        smul_zero, zero_smul]
    rw [exp_apply_eigenvector h0, Complex.exp_zero, one_smul]
  obtain ⟨hX2, hY2, hZ2, hact2⟩ :=
    conj_xyz_step tT hX1 hY1 hZ1 hHT_herm hHT_lie hact1 hUT_u hUT_a'
  exact ⟨_, hX2, _, hY2, _, hZ2, hact2⟩
