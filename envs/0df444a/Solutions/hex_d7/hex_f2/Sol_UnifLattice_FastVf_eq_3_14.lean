-- Prove2me | solution 1 for UnifLattice.FastVf.eq_3_14
-- status  : ACCEPTED   (prove)
-- author  : @mrfancypants
-- created : 2026-12-15T00:59:08.704713+00:00
-- url     : https://prove2.me/submissions/96a0b46a-0325-46c9-b264-16ba66267b50

import Mathlib
import Definitions.hex_8b.hex_ed.Def_UnifLattice_FastVf_Notation
import Definitions.hex_e7.hex_60.Def_UnifLattice_FastVf_VectorCommitment
import Definitions.hex_30.hex_29.Def_UnifLattice_FastVf_QuadraticCommitment
import Definitions.hex_e4.hex_96.Def_UnifLattice_FastVf_ROBP
import Definitions.hex_49.hex_5c.Def_UnifLattice_FastVf_ProofMatrices

open Matrix
open scoped Kronecker
open UnifLattice.FastVf

lemma splitMSB_symm_val (ℓ : ℕ) (b : Fin 2) (i : Fin (2 ^ ℓ)) :
    ((splitMSB ℓ).symm (b, i)).val = i.val + 2 ^ ℓ * b.val := by
  simp [splitMSB, finProdFinEquiv]

lemma splitMSB_val (ℓ : ℕ) (i : Fin (2 ^ (ℓ + 1))) :
    ((splitMSB ℓ i).1.val = i.val / 2 ^ ℓ) ∧ ((splitMSB ℓ i).2.val = i.val % 2 ^ ℓ) := by
  have h := splitMSB_symm_val ℓ (splitMSB ℓ i).1 (splitMSB ℓ i).2
  rw [Prod.mk.eta, Equiv.symm_apply_apply] at h
  have h1 := (splitMSB ℓ i).2.isLt
  have h2 := (splitMSB ℓ i).1.isLt
  constructor
  · rw [h, Nat.add_mul_div_left _ _ (by positivity), Nat.div_eq_of_lt h1]; simp
  · rw [h, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt h1]

lemma assocBit_zero (ℓ : ℕ) (i : Fin (2 ^ (ℓ + 1))) :
    assocBit (ℓ + 1) i 0 = (splitMSB ℓ i).1 := by
  apply Fin.ext
  simp only [assocBit, Fin.val_zero, (splitMSB_val ℓ i).1]
  have : i.val / 2 ^ ℓ < 2 := by
    rw [Nat.div_lt_iff_lt_mul (by positivity)]; have := i.isLt
    have h2 : (2:ℕ) ^ (ℓ + 1) = 2 ^ ℓ * 2 := pow_succ 2 ℓ
    omega
  simp [Nat.mod_eq_of_lt this]

lemma assocBit_succ (ℓ : ℕ) (i : Fin (2 ^ (ℓ + 1))) (t : Fin ℓ) :
    assocBit (ℓ + 1) i t.succ = assocBit ℓ (splitMSB ℓ i).2 t := by
  apply Fin.ext
  simp only [assocBit, Fin.val_succ, (splitMSB_val ℓ i).2]
  have ht := t.isLt
  have e : ℓ + 1 - 1 - (t.val + 1) = ℓ - 1 - t.val := by omega
  rw [e]
  set e2 := ℓ - 1 - t.val
  have hp : 2 ^ ℓ = 2 ^ e2 * 2 ^ (t.val + 1) := by rw [← pow_add]; congr 1; omega
  generalize i.val = n
  conv_lhs => rw [← Nat.mod_add_div n (2 ^ ℓ)]
  have key : ∀ a X : ℕ, (a + 2 ^ (t.val + 1) * X) % 2 = a % 2 := by
    intro a X; rw [pow_succ', mul_assoc, Nat.add_mul_mod_self_left]
  rw [hp, mul_assoc, Nat.add_mul_div_left _ _ (by positivity), key]

lemma blockV_succ {m : ℕ} (pp : CommitParams m) (ℓ : ℕ) (i : Fin (2 ^ (ℓ + 1))) :
    blockV pp (ℓ + 1) i = P pp (splitMSB ℓ i).1 * blockV pp ℓ (splitMSB ℓ i).2 := by
  ext r c
  simp only [blockV, verV, P, Matrix.of_apply, Matrix.submatrix_apply, id, Matrix.mul_apply,
    Fintype.sum_prod_type, kroneckerMap_apply, Matrix.one_apply]
  rw [Finset.sum_eq_single (splitMSB ℓ i).1]
  · simp
  · intro b _ hb; simp [hb]
  · simp

lemma vec_blockV {m : ℕ} (pp : CommitParams m) (ℓ : ℕ) (i : Fin (2 ^ ℓ)) :
    vec (blockV pp ℓ i) =
      (List.ofFn fun t => ((1 : Matrix (Fin m) (Fin m) ℤ) ⊗ₖ P pp (assocBit ℓ i t))).prod *ᵥ
        vec (Vleaf pp) := by
  induction ℓ with
  | zero =>
    simp only [List.ofFn_zero, List.prod_nil, one_mulVec]
    rfl
  | succ ℓ ih =>
    rw [blockV_succ, vec_mul_eq_mulVec, ih, List.ofFn_succ, List.prod_cons, ← mulVec_mulVec,
      assocBit_zero]
    simp only [assocBit_succ]

lemma mulKronI_apply {m : ℕ} (A : Matrix (Fin m) (Col m) ℤ) (c : T m → ℤ) (r j : Fin m) :
    mulKronI A c r j = ∑ t : T m, c t * A r (colOfT (t, j)) := by
  simp only [mulKronI, Matrix.submatrix_apply, id, Matrix.mul_apply]
  rw [Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun t _ => ?_
  rw [Finset.sum_eq_single j]
  · simp [mul_comm, colOfT]
  · intro b _ hb; simp only [kroneckerMap_apply, mul_eq_zero]; right; right
    exact Matrix.one_apply_ne hb
  · simp

lemma comV_zero {m : ℕ} (pp : CommitParams m) (ℓ : ℕ) : comV pp ℓ (fun _ => 0) = 0 := by
  induction ℓ with
  | zero => ext r j; simp [comV, mulKronI_apply]
  | succ ℓ ih =>
    ext r j
    have h : (fun b => comV pp ℓ (half (fun _ => (0 : Fin 2)) b)) = fun _ => 0 := by
      funext b; exact ih
    simp only [comV, h, mulKronI_apply]
    simp [hcat2, vec]

lemma half_basisVec (ℓ : ℕ) (k : Fin (2 ^ (ℓ + 1))) (b : Fin 2) :
    half (basisVec k) b =
      if b = (splitMSB ℓ k).1 then basisVec (splitMSB ℓ k).2 else fun _ => 0 := by
  funext i
  simp only [half, basisVec]
  rcases hs : splitMSB ℓ k with ⟨b0, k0⟩
  simp only [Equiv.symm_apply_eq, hs, Prod.mk.injEq]
  by_cases hb : b = b0 <;> simp [hb, basisVec]

lemma Phat_apply {m : ℕ} (pp : CommitParams m) (b : Fin 2) (p q : Fin m × Fin m) :
    Phat pp b p q = pp.Wz p.2 (colOfT (((b, q.1), q.2), p.1)) := by
  simp only [Phat, Matrix.of_apply, vec, mulKronI_apply]
  rw [Finset.sum_eq_single (((b, q.1), q.2))]
  · simp
  · intro t _ ht; simp [ht]
  · simp

lemma vec_comV_succ {m : ℕ} (pp : CommitParams m) (ℓ : ℕ) (k : Fin (2 ^ (ℓ + 1))) :
    vec (basisCom pp (ℓ + 1) k) =
      Phat pp (splitMSB ℓ k).1 *ᵥ vec (basisCom pp ℓ (splitMSB ℓ k).2) := by
  ext p
  simp only [basisCom, comV, half_basisVec]
  simp only [vec, mulKronI_apply, mulVec, dotProduct, Phat_apply, hcat2, Matrix.of_apply,
    Fintype.sum_prod_type]
  rw [Finset.sum_eq_single (splitMSB ℓ k).1]
  · simp only [if_true]
    simp only [mul_comm]
  · intro b _ hb; simp [hb, comV_zero]
  · simp

lemma vec_basisCom {m : ℕ} (pp : CommitParams m) (ℓ : ℕ) (k : Fin (2 ^ ℓ)) :
    vec (basisCom pp ℓ k) =
      (List.ofFn fun t => Phat pp (assocBit ℓ k t)).prod *ᵥ vec (Wleaf pp) := by
  induction ℓ with
  | zero =>
    simp only [List.ofFn_zero, List.prod_nil, one_mulVec]
    have hk : basisVec k ⟨0, by norm_num⟩ = 1 := by
      simp [basisVec, Fin.ext_iff]
    simp only [basisCom, comV, Wleaf, hk]
    congr 2; funext t; simp
  | succ ℓ ih =>
    rw [vec_comV_succ, ih, List.ofFn_succ, List.prod_cons, ← mulVec_mulVec, assocBit_zero]
    simp only [assocBit_succ]

lemma kron_mulVec_kron {ι κ ι' κ' : Type} [Fintype ι] [Fintype κ] (A : Matrix ι' ι ℤ)
    (B : Matrix κ' κ ℤ) (u : ι → ℤ) (v : κ → ℤ) :
    (A ⊗ₖ B) *ᵥ kron u v = kron (A *ᵥ u) (B *ᵥ v) := by
  ext ⟨a, b⟩
  simp only [mulVec, dotProduct, kron, kroneckerMap_apply, Fintype.sum_prod_type,
    Finset.sum_mul_sum]
  exact Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ => by ring

lemma filter_map_range (n ℓ o : ℕ) (π : Equiv.Perm (Fin n)) (ho : o + ℓ ≤ n)
    (hmono : ∀ (t : ℕ) (ht : t + 1 < ℓ),
      π.symm ⟨o + t, by omega⟩ < π.symm ⟨o + t + 1, by omega⟩) :
    ((List.finRange n).filter (fun τ => decide (o ≤ (π τ).val ∧ (π τ).val < o + ℓ))).map
      (fun τ => (π τ).val - o) = List.range ℓ := by
  have smono : ∀ (b : ℕ) (hb : b < ℓ) (a : ℕ) (ha : a < b),
      π.symm ⟨o + a, by omega⟩ < π.symm ⟨o + b, by omega⟩ := by
    intro b
    induction b with
    | zero => intro _ a ha; omega
    | succ b ih =>
      intro hb a ha
      have h1 := hmono b hb
      rcases Nat.lt_succ_iff_lt_or_eq.1 ha with h | h
      · exact lt_trans (ih (by omega) a h) h1
      · subst h; exact h1
  have hpair : List.Pairwise (· < ·)
      (((List.finRange n).filter (fun τ => decide (o ≤ (π τ).val ∧ (π τ).val < o + ℓ))).map
        (fun τ => (π τ).val - o)) := by
    rw [List.pairwise_map]
    refine ((List.pairwise_lt_finRange n).filter _).imp_of_mem ?_
    intro τ τ' hτ hτ' hlt
    simp only [List.mem_filter, List.mem_finRange, true_and, decide_eq_true_eq] at hτ hτ'
    by_contra hc
    rcases Nat.lt_or_eq_of_le (not_lt.1 hc) with h | h
    · have := smono ((π τ).val - o) (by omega) ((π τ').val - o) h
      have e1 : (⟨o + ((π τ').val - o), by omega⟩ : Fin n) = π τ' := by ext; simp; omega
      have e2 : (⟨o + ((π τ).val - o), by omega⟩ : Fin n) = π τ := by ext; simp; omega
      rw [e1, e2, Equiv.symm_apply_apply, Equiv.symm_apply_apply] at this
      exact absurd (lt_trans hlt this) (lt_irrefl _)
    · have : π τ' = π τ := by ext; omega
      rw [π.injective this] at hlt; exact lt_irrefl _ hlt
  refine List.Perm.eq_of_pairwise (le := (· < ·))
    (fun a b _ _ h1 h2 => absurd (lt_trans h1 h2) (lt_irrefl _)) hpair List.pairwise_lt_range ?_
  refine (List.perm_ext_iff_of_nodup (hpair.imp ne_of_lt) List.nodup_range).2 fun x => ?_
  simp only [List.mem_map, List.mem_filter, List.mem_finRange, true_and, decide_eq_true_eq,
    List.mem_range]
  constructor
  · rintro ⟨τ, hτ, rfl⟩; omega
  · intro hx
    refine ⟨π.symm ⟨o + x, by omega⟩, ?_, ?_⟩ <;> simp <;> omega

lemma prod_F_split {m : ℕ} (pp : CommitParams m) (ℓ : ℕ) (π : Equiv.Perm (Fin (3 * ℓ)))
    (z : Fin (3 * ℓ) → Fin 2) (L : List (Fin (3 * ℓ)))
    (u v w : Fin m × Fin m → ℤ) :
    (L.map fun τ => F pp ℓ π τ (z (π τ))).prod *ᵥ kron (kron u v) w =
      kron (kron
        (((L.filter fun τ => decide ((π τ).val < ℓ)).map fun τ =>
          (1 : Matrix (Fin m) (Fin m) ℤ) ⊗ₖ P pp (z (π τ))).prod *ᵥ u)
        (((L.filter fun τ => decide (ℓ ≤ (π τ).val ∧ (π τ).val < 2 * ℓ)).map fun τ =>
          (1 : Matrix (Fin m) (Fin m) ℤ) ⊗ₖ P pp (z (π τ))).prod *ᵥ v))
        (((L.filter fun τ => decide (2 * ℓ ≤ (π τ).val)).map fun τ =>
          Phat pp (z (π τ))).prod *ᵥ w) := by
  induction L with
  | nil => simp
  | cons τ L ih =>
    rw [List.map_cons, List.prod_cons, ← mulVec_mulVec, ih]
    by_cases h1 : (π τ).val < ℓ
    · have h2 : ¬ (ℓ ≤ (π τ).val ∧ (π τ).val < 2 * ℓ) := by omega
      have h3 : ¬ (2 * ℓ ≤ (π τ).val) := by omega
      simp only [List.filter_cons, h1, h2, h3, decide_true, decide_false, if_true,
        Bool.false_eq_true, if_false, and_self, ↓reduceIte, List.map_cons, List.prod_cons, ← mulVec_mulVec]
      rw [F, if_pos h1, kron_mulVec_kron, kron_mulVec_kron, one_mulVec, one_mulVec]
    · by_cases h2 : (π τ).val < 2 * ℓ
      · have h2' : (ℓ ≤ (π τ).val ∧ (π τ).val < 2 * ℓ) := by omega
        have h3 : ¬ (2 * ℓ ≤ (π τ).val) := by omega
        simp only [List.filter_cons, h1, h2', h3, decide_true, decide_false, if_true,
          Bool.false_eq_true, if_false, and_self, ↓reduceIte, List.map_cons, List.prod_cons, ← mulVec_mulVec]
        rw [F, if_neg h1, if_pos h2, kron_mulVec_kron, kron_mulVec_kron, one_mulVec, one_mulVec]
      · have h2' : ¬ (ℓ ≤ (π τ).val ∧ (π τ).val < 2 * ℓ) := by omega
        have h3 : (2 * ℓ ≤ (π τ).val) := by omega
        simp only [List.filter_cons, h1, h2', h3, decide_true, decide_false, if_true,
          Bool.false_eq_true, if_false, and_self, ↓reduceIte, List.map_cons, List.prod_cons, ← mulVec_mulVec]
        rw [F, if_neg h1, if_neg h2, kron_mulVec_kron, kron_mulVec_kron, one_mulVec, one_mulVec]

lemma filtered_prod_eq {α : Type} [Monoid α] (n ℓ o : ℕ) (π : Equiv.Perm (Fin n)) (ho : o + ℓ ≤ n)
    (hmono : ∀ (t : ℕ) (ht : t + 1 < ℓ),
      π.symm ⟨o + t, by omega⟩ < π.symm ⟨o + t + 1, by omega⟩)
    (p : Fin n → Bool) (hp : ∀ τ, p τ = decide (o ≤ (π τ).val ∧ (π τ).val < o + ℓ))
    (f : Fin n → α) (G : Fin ℓ → α)
    (hf : ∀ τ (h : o ≤ (π τ).val ∧ (π τ).val < o + ℓ), f τ = G ⟨(π τ).val - o, by omega⟩) :
    (((List.finRange n).filter p).map f).prod = (List.ofFn G).prod := by
  classical
  let G' : ℕ → α := fun q => if h : q < ℓ then G ⟨q, h⟩ else 1
  have e1 : ((List.finRange n).filter p).map f =
      (((List.finRange n).filter fun τ => decide (o ≤ (π τ).val ∧ (π τ).val < o + ℓ)).map
        (fun τ => (π τ).val - o)).map G' := by
    rw [List.map_map, List.filter_congr (fun τ _ => hp τ)]
    refine List.map_congr_left fun τ hτ => ?_
    simp only [List.mem_filter, List.mem_finRange, true_and, decide_eq_true_eq] at hτ
    simp only [Function.comp, G', dif_pos (show (π τ).val - o < ℓ by omega)]
    exact hf τ hτ
  rw [e1, filter_map_range n ℓ o π ho hmono]
  congr 1
  apply List.ext_getElem
  · simp
  · intro q h1 h2
    simp only [List.getElem_map, List.getElem_range, List.getElem_ofFn, G']
    rw [dif_pos (by simpa using h1)]

theorem eq_3_11' (m : ℕ) (pp : CommitParams m) (ℓ : ℕ) (π : Equiv.Perm (Fin (3 * ℓ)))
    (hπ : IsOrderedPerm ℓ π) (i j k : Fin (2 ^ ℓ)) :
    kron (kron (vec (blockV pp ℓ i)) (vec (blockV pp ℓ j))) (vec (basisCom pp ℓ k)) =
      (List.ofFn fun τ => F pp ℓ π τ (assocString ℓ i j k (π τ))).prod *ᵥ r pp := by
  have hI := filtered_prod_eq (3 * ℓ) ℓ 0 π (by omega) (fun t ht => by simpa using (hπ t ht).1)
    (fun τ => decide ((π τ).val < ℓ)) (fun τ => by simp)
    (fun τ => (1 : Matrix (Fin m) (Fin m) ℤ) ⊗ₖ P pp (assocString ℓ i j k (π τ)))
    (fun t => (1 : Matrix (Fin m) (Fin m) ℤ) ⊗ₖ P pp (assocBit ℓ i t)) (by
      intro τ h
      have h1 : (π τ).val < ℓ := by omega
      simp only [assocString, dif_pos h1]
      congr 3)
  have hJ := filtered_prod_eq (3 * ℓ) ℓ ℓ π (by omega) (fun t ht => (hπ t ht).2.1)
    (fun τ => decide (ℓ ≤ (π τ).val ∧ (π τ).val < 2 * ℓ))
    (fun τ => by congr 1; apply propext; omega)
    (fun τ => (1 : Matrix (Fin m) (Fin m) ℤ) ⊗ₖ P pp (assocString ℓ i j k (π τ)))
    (fun t => (1 : Matrix (Fin m) (Fin m) ℤ) ⊗ₖ P pp (assocBit ℓ j t)) (by
      intro τ h
      simp only [assocString, dif_neg (show ¬ (π τ).val < ℓ by omega),
        dif_pos (show (π τ).val < 2 * ℓ by omega)])
  have hK := filtered_prod_eq (3 * ℓ) ℓ (2 * ℓ) π (by omega) (fun t ht => (hπ t ht).2.2)
    (fun τ => decide (2 * ℓ ≤ (π τ).val))
    (fun τ => by congr 1; apply propext; have := (π τ).isLt; omega)
    (fun τ => Phat pp (assocString ℓ i j k (π τ)))
    (fun t => Phat pp (assocBit ℓ k t)) (by
      intro τ h
      simp only [assocString, dif_neg (show ¬ (π τ).val < ℓ by omega),
        dif_neg (show ¬ (π τ).val < 2 * ℓ by omega)])
  rw [List.ofFn_eq_map, r, prod_F_split, vec_blockV, vec_blockV, vec_basisCom, hI, hJ, hK]

lemma assocBit_inj : ∀ (ℓ : ℕ) (i i' : Fin (2 ^ ℓ)),
    (∀ t, assocBit ℓ i t = assocBit ℓ i' t) → i = i'
  | 0, i, i', _ => by
    apply Fin.ext; have := i.isLt; have := i'.isLt; simp at *
  | ℓ + 1, i, i', h => by
    have h0 : (splitMSB ℓ i).1 = (splitMSB ℓ i').1 := by
      rw [← assocBit_zero, ← assocBit_zero]; exact h 0
    have h1 : (splitMSB ℓ i).2 = (splitMSB ℓ i').2 :=
      assocBit_inj ℓ _ _ fun t => by rw [← assocBit_succ, ← assocBit_succ]; exact h t.succ
    exact (splitMSB ℓ).injective (Prod.ext h0 h1)

lemma prod_ofFn_kron {ι κ : Type} [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ] :
    ∀ (n : ℕ) (A : Fin n → Matrix ι ι ℤ) (B : Fin n → Matrix κ κ ℤ),
    (List.ofFn fun τ => A τ ⊗ₖ B τ).prod = (List.ofFn A).prod ⊗ₖ (List.ofFn B).prod
  | 0, A, B => by simp
  | n + 1, A, B => by
    rw [List.ofFn_succ, List.ofFn_succ, List.ofFn_succ, List.prod_cons, List.prod_cons,
      List.prod_cons, prod_ofFn_kron n, mul_kronecker_mul]

lemma sum_prod_ofFn {ι : Type} [Fintype ι] [DecidableEq ι] :
    ∀ (n : ℕ) (A : Fin n → Fin 2 → Matrix ι ι ℤ),
    ∑ b : Fin n → Fin 2, (List.ofFn fun τ => A τ (b τ)).prod =
      (List.ofFn fun τ => ∑ c : Fin 2, A τ c).prod
  | 0, A => by simp
  | n + 1, A => by
    rw [List.ofFn_succ, List.prod_cons, ← sum_prod_ofFn n, Finset.sum_mul_sum,
      ← (Fin.consEquiv (fun _ : Fin (n + 1) => Fin 2)).sum_comp, Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun c _ => Finset.sum_congr rfl fun b _ => ?_
    simp [Fin.consEquiv, List.ofFn_succ]

theorem solution (m : ℕ) (pp : CommitParams m) (B : ROBP) (hB : B.Ordered) :
    (fun q : Unit × K6 m => vg pp B.ℓ B.value q.2) =
        ∑ b : Fin (3 * B.ℓ) → Fin 2,
          ((replicateRow Unit B.sz ⊗ₖ (1 : Matrix (K6 m) (K6 m) ℤ)) *
            (List.ofFn fun τ => B.Mz τ (b τ) ⊗ₖ F pp B.ℓ B.π τ (b τ)).prod) *ᵥ
              kron B.tz (r pp) ∧
      ∑ b : Fin (3 * B.ℓ) → Fin 2,
          ((replicateRow Unit B.sz ⊗ₖ (1 : Matrix (K6 m) (K6 m) ℤ)) *
            (List.ofFn fun τ => B.Mz τ (b τ) ⊗ₖ F pp B.ℓ B.π τ (b τ)).prod) *ᵥ
              kron B.tz (r pp) =
        ((replicateRow Unit B.sz ⊗ₖ (1 : Matrix (K6 m) (K6 m) ℤ)) *
            (List.ofFn fun τ => ∑ b : Fin 2, B.Mz τ b ⊗ₖ F pp B.ℓ B.π τ b).prod) *ᵥ
          kron B.tz (r pp) := by
  constructor
  · -- term formula
    have hterm : ∀ b : Fin (3 * B.ℓ) → Fin 2,
        ((replicateRow Unit B.sz ⊗ₖ (1 : Matrix (K6 m) (K6 m) ℤ)) *
            (List.ofFn fun τ => B.Mz τ (b τ) ⊗ₖ F pp B.ℓ B.π τ (b τ)).prod) *ᵥ
              kron B.tz (r pp) =
        fun q => (B.sz ⬝ᵥ ((List.ofFn fun τ => B.Mz τ (b τ)).prod *ᵥ B.tz)) *
          ((List.ofFn fun τ => F pp B.ℓ B.π τ (b τ)).prod *ᵥ r pp) q.2 := by
      intro b
      rw [prod_ofFn_kron, ← mul_kronecker_mul, Matrix.one_mul, kron_mulVec_kron]
      ext q
      simp only [kron, ← Matrix.mulVec_mulVec]
      congr 1
    simp_rw [hterm]
    ext q
    simp only [Finset.sum_apply, vg, Pi.smul_apply, smul_eq_mul]
    let φ : Fin (2 ^ B.ℓ) × Fin (2 ^ B.ℓ) × Fin (2 ^ B.ℓ) → (Fin (3 * B.ℓ) → Fin 2) :=
      fun x τ => assocString B.ℓ x.1 x.2.1 x.2.2 (B.π τ)
    have hφ : Function.Bijective φ := by
      rw [Fintype.bijective_iff_injective_and_card]
      refine ⟨?_, ?_⟩
      · rintro ⟨i, j, k⟩ ⟨i', j', k'⟩ h
        have h' : ∀ p, assocString B.ℓ i j k p = assocString B.ℓ i' j' k' p := by
          intro p
          have := congrFun h (B.π.symm p)
          simpa [φ] using this
        have hi : i = i' := assocBit_inj _ _ _ fun t => by
          have := h' ⟨t.val, by omega⟩
          simpa [assocString, t.isLt] using this
        have hj : j = j' := assocBit_inj _ _ _ fun t => by
          have := h' ⟨B.ℓ + t.val, by omega⟩
          simp only [assocString, show ¬ (B.ℓ + t.val < B.ℓ) by omega, dif_neg, not_false_eq_true,
            show B.ℓ + t.val < 2 * B.ℓ by omega, dif_pos, Nat.add_sub_cancel_left] at this
          exact this
        have hk : k = k' := assocBit_inj _ _ _ fun t => by
          have := h' ⟨2 * B.ℓ + t.val, by omega⟩
          simp only [assocString, show ¬ (2 * B.ℓ + t.val < B.ℓ) by omega, dif_neg,
            not_false_eq_true, show ¬ (2 * B.ℓ + t.val < 2 * B.ℓ) by omega,
            Nat.add_sub_cancel_left] at this
          exact this
        rw [hi, hj, hk]
      · simp [Fintype.card_prod]; ring
    rw [← Fintype.sum_bijective φ hφ _ _ (fun _ => rfl)]
    simp only [Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ =>
      Finset.sum_congr rfl fun k _ => ?_
    rw [eq_3_11' m pp B.ℓ B.π hB i j k]
    rfl
  · rw [← Matrix.sum_mulVec, ← Matrix.mul_sum]
    congr 2
    exact sum_prod_ofFn _ fun τ c => B.Mz τ c ⊗ₖ F pp B.ℓ B.π τ c
