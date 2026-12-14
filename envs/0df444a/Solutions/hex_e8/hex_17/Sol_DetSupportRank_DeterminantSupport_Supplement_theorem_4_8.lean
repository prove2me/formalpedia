-- Prove2me | solution 1 for DetSupportRank.DeterminantSupport.Supplement.theorem_4_8
-- status  : ACCEPTED   (prove)
-- author  : @kaiyue
-- created : 2026-12-14T16:56:39.538341+00:00
-- url     : https://prove2.me/submissions/940985ca-3e7b-4888-96af-dc608e4254a1

import Definitions.hex_a2.hex_76.Def_DetSupportRank_DeterminantSupport_PartitionRank
import Definitions.hex_db.hex_5f.Def_DetSupportRank_DeterminantSupport_Supplement_AlternatingMatrices
import Definitions.hex_08.hex_73.Def_DetSupportRank_DeterminantSupport_Supplement_Pfaffian
import Definitions.hex_78.hex_b6.Def_DetSupportRank_DeterminantSupport_Supplement_PolynomialMatrices

noncomputable section
open scoped BigOperators

open DetSupportRank.DeterminantSupport.Supplement DetSupportRank.DeterminantSupport

namespace P2M_e817731f

open Equiv Equiv.Perm

/-! ### Lifting permutations -/

def lift1 {m : ℕ} (π : Perm (Fin m)) : Perm (Fin (m+1)) := decomposeFin.symm (0, π)

@[simp] lemma lift1_zero {m : ℕ} (π : Perm (Fin m)) : lift1 π 0 = 0 := by
  simp [lift1]

@[simp] lemma lift1_succ {m : ℕ} (π : Perm (Fin m)) (i : Fin m) :
    lift1 π i.succ = (π i).succ := by
  simp [lift1]

lemma sign_lift1 {m : ℕ} (π : Perm (Fin m)) : sign (lift1 π) = sign π := by
  simp [lift1]

lemma lift1_injective {m : ℕ} : Function.Injective (lift1 (m := m)) := by
  intro π π' h
  have := decomposeFin.symm.injective h
  simpa using this

lemma exists_lift1 {m : ℕ} (π : Perm (Fin (m+1))) (h : π 0 = 0) : ∃ π₁, π = lift1 π₁ := by
  obtain ⟨⟨p, π₁⟩, hpe⟩ : ∃ x, decomposeFin.symm x = π :=
    ⟨decomposeFin π, decomposeFin.symm_apply_apply π⟩
  refine ⟨π₁, ?_⟩
  have hp : p = 0 := by
    have := congrArg (fun τ : Perm (Fin (m+1)) => τ 0) hpe
    simp only [decomposeFin_symm_apply_zero] at this
    rw [this, h]
  rw [← hpe, hp]; rfl

/-- `ρ r`: `0 ↦ 0`, `1 ↦ r+1`, `i+2 ↦ (r.succAbove i).succ` -/
def rho {k : ℕ} (r : Fin (k+1)) : Perm (Fin (k+2)) := lift1 (Fin.cycleRange r).symm

def Phi {k : ℕ} (r : Fin (k+1)) (τ : Perm (Fin k)) : Perm (Fin (k+2)) :=
  rho r * lift1 (lift1 τ)

@[simp] lemma rho_zero {k : ℕ} (r : Fin (k+1)) : rho r 0 = 0 := by simp [rho]

@[simp] lemma rho_one {k : ℕ} (r : Fin (k+1)) : rho r (Fin.succ 0) = r.succ := by
  rw [rho, lift1_succ, Fin.cycleRange_symm_zero]

@[simp] lemma rho_ss {k : ℕ} (r : Fin (k+1)) (i : Fin k) :
    rho r i.succ.succ = (r.succAbove i).succ := by
  simp [rho]

@[simp] lemma Phi_zero {k : ℕ} (r : Fin (k+1)) (τ : Perm (Fin k)) : Phi r τ 0 = 0 := by
  simp [Phi]

@[simp] lemma Phi_one {k : ℕ} (r : Fin (k+1)) (τ : Perm (Fin k)) :
    Phi r τ (Fin.succ 0) = r.succ := by
  simp only [Phi, Perm.mul_apply, lift1_succ, lift1_zero, rho_one]

@[simp] lemma Phi_ss {k : ℕ} (r : Fin (k+1)) (τ : Perm (Fin k)) (i : Fin k) :
    Phi r τ i.succ.succ = (r.succAbove (τ i)).succ := by
  simp only [Phi, Perm.mul_apply, lift1_succ, rho_ss]

lemma sign_Phi {k : ℕ} (r : Fin (k+1)) (τ : Perm (Fin k)) :
    sign (Phi r τ) = (-1) ^ (r : ℕ) * sign τ := by
  simp [Phi, rho, Perm.sign_mul, sign_lift1, sign_symm, Fin.sign_cycleRange]

lemma e_strictMono {k : ℕ} (r : Fin (k+1)) :
    StrictMono (fun i : Fin k => (r.succAbove i).succ) :=
  Fin.strictMono_succ.comp (Fin.strictMono_succAbove r)

lemma e_lt_iff {k : ℕ} (r : Fin (k+1)) (a b : Fin k) :
    (r.succAbove a).succ < (r.succAbove b).succ ↔ a < b :=
  (e_strictMono r).lt_iff_lt

lemma matching_zero {k : ℕ} (σ : Perm (Fin (k+2))) (hσ : IsMatchingPermutation σ) : σ 0 = 0 := by
  obtain ⟨j, hj⟩ : ∃ j, σ j = 0 := ⟨σ.symm 0, by simp⟩
  have key : σ 0 ≤ σ j := by
    rcases Nat.mod_two_eq_zero_or_one j.val with hj2 | hj2
    · by_cases hj0 : j = 0
      · rw [hj0]
      · exact (hσ.2 0 j rfl hj2 (Fin.pos_iff_ne_zero.mpr hj0)).le
    · have hj1 : 1 ≤ j.val := by omega
      set j' : Fin (k+2) := ⟨j.val - 1, by omega⟩ with hj'
      have hj'2 : j'.val % 2 = 0 := by simp [hj']; omega
      have h1 : σ j' < σ ⟨j'.val + 1, by simp [hj']; omega⟩ := hσ.1 j' hj'2 _
      have h2 : (⟨j'.val + 1, by simp [hj']; omega⟩ : Fin (k+2)) = j := by
        ext; simp [hj']; omega
      rw [h2] at h1
      have h3 : σ 0 ≤ σ j' := by
        by_cases hj0 : j' = 0
        · rw [hj0]
        · exact (hσ.2 0 j' rfl hj'2 (Fin.pos_iff_ne_zero.mpr hj0)).le
      exact h3.trans h1.le
  rw [hj] at key
  exact le_antisymm key (Fin.zero_le _)

lemma Fin_cases3 {k : ℕ} (i : Fin (k+2)) : i = 0 ∨ i = Fin.succ 0 ∨ ∃ l : Fin k, i = l.succ.succ := by
  rcases Fin.eq_zero_or_eq_succ i with h | ⟨j, rfl⟩
  · exact Or.inl h
  · rcases Fin.eq_zero_or_eq_succ j with h | ⟨l, rfl⟩
    · exact Or.inr (Or.inl (by rw [h]))
    · exact Or.inr (Or.inr ⟨l, rfl⟩)

lemma matching_Phi_iff {k : ℕ} (r : Fin (k+1)) (τ : Perm (Fin k)) :
    IsMatchingPermutation (Phi r τ) ↔ IsMatchingPermutation τ := by
  constructor
  · intro h
    refine ⟨fun l hl hl1 => ?_, fun l l' hl hl' hll' => ?_⟩
    · have := h.1 l.succ.succ (by simp; omega) (by simp; omega)
      have e : (⟨(l.succ.succ : Fin (k+2)).val + 1, by simp; omega⟩ : Fin (k+2)) =
          (⟨l.val + 1, hl1⟩ : Fin k).succ.succ := by ext; simp
      rw [e, Phi_ss, Phi_ss, e_lt_iff] at this
      exact this
    · have := h.2 l.succ.succ l'.succ.succ (by simp; omega) (by simp; omega)
        (by simpa using hll')
      rw [Phi_ss, Phi_ss, e_lt_iff] at this
      exact this
  · intro h
    refine ⟨fun i hi hi1 => ?_, fun i j hi hj hij => ?_⟩
    · rcases Fin_cases3 i with rfl | rfl | ⟨l, rfl⟩
      · have e : (⟨(0 : Fin (k+2)).val + 1, hi1⟩ : Fin (k+2)) = Fin.succ 0 := by ext; simp
        rw [e, Phi_zero, Phi_one]
        exact Fin.succ_pos r
      · simp at hi
      · have hl : l.val % 2 = 0 := by simp at hi; omega
        have hl1 : l.val + 1 < k := by simp at hi1; omega
        have e : (⟨(l.succ.succ : Fin (k+2)).val + 1, hi1⟩ : Fin (k+2)) =
            (⟨l.val + 1, hl1⟩ : Fin k).succ.succ := by ext; simp
        rw [e, Phi_ss, Phi_ss, e_lt_iff]
        exact h.1 l hl hl1
    · rcases Fin_cases3 i with rfl | rfl | ⟨l, rfl⟩
      · rw [Phi_zero, Fin.pos_iff_ne_zero]
        intro hj0
        have : Phi r τ j = Phi r τ 0 := by rw [hj0, Phi_zero]
        exact (ne_of_gt hij) ((Phi r τ).injective this)
      · simp at hi
      · rcases Fin_cases3 j with rfl | rfl | ⟨l', rfl⟩
        · exact absurd hij (not_lt.mpr (Fin.zero_le _))
        · simp at hj
        · rw [Phi_ss, Phi_ss, e_lt_iff]
          exact h.2 l l' (by simp at hi; omega) (by simp at hj; omega) (by simpa using hij)


/-! ### Exterior-algebra Pfaffian (from the sibling solution) -/

section PfAlt
variable {R : Type*} [CommRing R] {M : Type*} [AddCommGroup M] [Module R M]

/-- the Clifford-type operator `v ↦ (ι v ∧ ·) + (ω v ⌋ ·)` -/
def cLin (ω : M →ₗ[R] Module.Dual R M) : M →ₗ[R] Module.End R (ExteriorAlgebra R M) :=
  (Algebra.lmul R (ExteriorAlgebra R M)).toLinearMap ∘ₗ ExteriorAlgebra.ι R +
    CliffordAlgebra.contractLeft ∘ₗ ω

lemma cLin_apply (ω : M →ₗ[R] Module.Dual R M) (v : M) (x : ExteriorAlgebra R M) :
    cLin ω v x = ExteriorAlgebra.ι R v * x + CliffordAlgebra.contractLeft (ω v) x := rfl

lemma cLin_sq (ω : M →ₗ[R] Module.Dual R M) (hω : ∀ v, ω v v = 0) (v : M) :
    cLin ω v * cLin ω v = 0 := by
  refine LinearMap.ext fun x => ?_
  rw [Module.End.mul_apply, cLin_apply, cLin_apply, LinearMap.zero_apply, map_add,
    CliffordAlgebra.contractLeft_ι_mul, CliffordAlgebra.contractLeft_contractLeft, hω, zero_smul,
    mul_add, ← mul_assoc, ExteriorAlgebra.ι_sq_zero]
  simp

def bigC (ω : M →ₗ[R] Module.Dual R M) (hω : ∀ v, ω v v = 0) :
    ExteriorAlgebra R M →ₐ[R] Module.End R (ExteriorAlgebra R M) :=
  ExteriorAlgebra.lift R ⟨cLin ω, cLin_sq ω hω⟩

def T (ω : M →ₗ[R] Module.Dual R M) (hω : ∀ v, ω v v = 0) {m : ℕ} (v : Fin m → M) :
    ExteriorAlgebra R M :=
  bigC ω hω (ExteriorAlgebra.ιMulti R m v) 1

lemma T_zero (ω : M →ₗ[R] Module.Dual R M) (hω : ∀ v, ω v v = 0) (v : Fin 0 → M) :
    T ω hω v = 1 := by
  simp [T]

lemma T_succ (ω : M →ₗ[R] Module.Dual R M) (hω : ∀ v, ω v v = 0) {m : ℕ} (v : Fin (m+1) → M) :
    T ω hω v = cLin ω (v 0) (T ω hω (Matrix.vecTail v)) := by
  rw [T, ExteriorAlgebra.ιMulti_succ_apply, map_mul, Module.End.mul_apply]
  rw [bigC, ExteriorAlgebra.lift_ι_apply]
  rfl

lemma T_cons (ω : M →ₗ[R] Module.Dual R M) (hω : ∀ v, ω v v = 0) {m : ℕ} (a : M) (v : Fin m → M) :
    T ω hω (Fin.cons a v : Fin (m+1) → M) = cLin ω a (T ω hω v) := by
  rw [T_succ]
  rfl

lemma contract_T (ω : M →ₗ[R] Module.Dual R M) (hω : ∀ v, ω v v = 0) (d : Module.Dual R M) :
    ∀ {m : ℕ} (v : Fin (m+1) → M), CliffordAlgebra.contractLeft d (T ω hω v) =
      ∑ r : Fin (m+1), ((-1 : R) ^ (r : ℕ) * d (v r)) • T ω hω (v ∘ r.succAbove) := by
  intro m
  induction m with
  | zero =>
    intro v
    rw [T_succ, T_zero, cLin_apply, CliffordAlgebra.contractLeft_one, add_zero, mul_one,
      CliffordAlgebra.contractLeft_ι]
    simp [T_zero, Algebra.algebraMap_eq_smul_one]
  | succ m ih =>
    intro v
    rw [T_succ, cLin_apply, map_add, CliffordAlgebra.contractLeft_ι_mul,
      CliffordAlgebra.contractLeft_comm, ih, Fin.sum_univ_succ (n := m + 1)]
    have h1 : ∀ r : Fin (m+1), v ∘ (r.succ).succAbove =
        Fin.cons (v 0) (Matrix.vecTail v ∘ r.succAbove) := by
      intro r
      funext i
      refine Fin.cases ?_ (fun j => ?_) i
      · simp
      · simp [Fin.succ_succAbove_succ, Matrix.vecTail]
    simp only [h1, T_cons, cLin_apply, Finset.mul_sum, map_sum, map_smul, mul_smul_comm,
      Fin.succAbove_zero]
    have h2 : v ∘ Fin.succ = Matrix.vecTail v := rfl
    rw [h2]
    simp only [Fin.val_zero, pow_zero, one_mul, Fin.val_succ, pow_succ]
    rw [sub_eq_add_neg, add_assoc, ← neg_add, ← Finset.sum_add_distrib, ← Finset.sum_neg_distrib]
    congr 1
    refine Finset.sum_congr rfl fun r _ => ?_
    simp only [Matrix.vecTail, Function.comp_apply, smul_add, mul_neg_one, neg_mul, neg_smul]
    rw [neg_add]

def pfAlt (ω : M →ₗ[R] Module.Dual R M) (hω : ∀ v, ω v v = 0) (m : ℕ) :
    M [⋀^Fin m]→ₗ[R] R :=
  (ExteriorAlgebra.algebraMapInv.toLinearMap ∘ₗ
    LinearMap.applyₗ (1 : ExteriorAlgebra R M) ∘ₗ (bigC ω hω).toLinearMap).compAlternatingMap
    (ExteriorAlgebra.ιMulti R m)

lemma pfAlt_apply (ω : M →ₗ[R] Module.Dual R M) (hω : ∀ v, ω v v = 0) {m : ℕ} (v : Fin m → M) :
    pfAlt ω hω m v = ExteriorAlgebra.algebraMapInv (T ω hω v) := rfl


lemma pfAlt_zero (ω : M →ₗ[R] Module.Dual R M) (hω : ∀ v, ω v v = 0) (v : Fin 0 → M) :
    pfAlt ω hω 0 v = 1 := by
  rw [pfAlt_apply, T_zero, map_one]

lemma algebraMapInv_ι_mul (a : M) (x : ExteriorAlgebra R M) :
    ExteriorAlgebra.algebraMapInv (ExteriorAlgebra.ι R a * x) = 0 := by
  rw [map_mul]
  simp [ExteriorAlgebra.algebraMapInv]

lemma pfAlt_one (ω : M →ₗ[R] Module.Dual R M) (hω : ∀ v, ω v v = 0) (v : Fin 1 → M) :
    pfAlt ω hω 1 v = 0 := by
  rw [pfAlt_apply, T_succ, cLin_apply, map_add, algebraMapInv_ι_mul, T_zero,
    CliffordAlgebra.contractLeft_one, map_zero, add_zero]

lemma pfAlt_succ_succ (ω : M →ₗ[R] Module.Dual R M) (hω : ∀ v, ω v v = 0) {m : ℕ}
    (v : Fin (m+2) → M) :
    pfAlt ω hω (m+2) v = ∑ r : Fin (m+1),
      ((-1 : R) ^ (r : ℕ) * ω (v 0) (v r.succ)) * pfAlt ω hω m (fun i => v (r.succAbove i).succ) := by
  rw [pfAlt_apply, T_succ, cLin_apply, map_add, algebraMapInv_ι_mul, zero_add, contract_T,
    map_sum]
  refine Finset.sum_congr rfl fun r _ => ?_
  rw [map_smul, smul_eq_mul, pfAlt_apply]
  rfl

lemma pfAlt_eq_det {n : ℕ} (ω : (Fin n → R) →ₗ[R] Module.Dual R (Fin n → R)) (hω : ∀ v, ω v v = 0)
    (X : Matrix (Fin n) (Fin n) R) :
    pfAlt ω hω n (fun i => X i) =
      pfAlt ω hω n (fun i => Pi.single i (1 : R)) * X.det := by
  have h := (pfAlt ω hω n).eq_smul_basis_det (Pi.basisFun R (Fin n))
  have h2 := congrArg (fun f => f (fun i => X i)) h
  simp only [AlternatingMap.smul_apply, Pi.basisFun_det_apply, smul_eq_mul] at h2
  rw [h2]
  congr 1
  · congr 1
    funext i
    simp [Pi.basisFun_apply]





end PfAlt

/-! ### Row expansion of the platform Pfaffian -/

section Rec

variable {R : Type*} [CommRing R]

lemma value_eq (k : ℕ) (A : Matrix (Fin (k+2)) (Fin (k+2)) R) (r : Fin (k+1)) (τ : Perm (Fin k)) :
    (((sign (Phi r τ) : ℤˣ) : ℤ) : R) *
      ∏ i ∈ Finset.univ.filter (fun i : Fin (k+2) => i.val % 2 = 0),
        (if h : i.val + 1 < k + 2 then A (Phi r τ i) (Phi r τ ⟨i.val + 1, h⟩) else 0) =
    (-1 : R) ^ (r : ℕ) * A 0 r.succ * ((((sign τ : ℤˣ) : ℤ) : R) *
      ∏ i ∈ Finset.univ.filter (fun i : Fin k => i.val % 2 = 0),
        (if h : i.val + 1 < k then A (r.succAbove (τ i)).succ (r.succAbove (τ ⟨i.val + 1, h⟩)).succ
          else 0)) := by
  rw [sign_Phi]
  simp only [Units.val_mul, Units.val_pow_eq_pow_val, Units.val_neg, Units.val_one, Int.cast_mul,
    Int.cast_pow, Int.cast_neg, Int.cast_one]
  rw [Finset.prod_filter, Finset.prod_filter, Fin.prod_univ_succ, Fin.prod_univ_succ]
  have h0 : (if (0 : Fin (k+2)).val % 2 = 0 then
      (if h : (0 : Fin (k+2)).val + 1 < k + 2 then
        A (Phi r τ 0) (Phi r τ ⟨(0 : Fin (k+2)).val + 1, h⟩) else 0) else 1) = A 0 r.succ := by
    rw [if_pos (show (0 : Fin (k+2)).val % 2 = 0 by simp),
      dif_pos (show (0 : Fin (k+2)).val + 1 < k + 2 by simp)]
    have e : (⟨(0 : Fin (k+2)).val + 1, by simp⟩ : Fin (k+2)) = Fin.succ 0 := Fin.ext (by simp)
    rw [e, Phi_zero, Phi_one]
  have h1 : (if ((Fin.succ 0 : Fin (k+2))).val % 2 = 0 then
      (if h : (Fin.succ 0 : Fin (k+2)).val + 1 < k + 2 then
        A (Phi r τ (Fin.succ 0)) (Phi r τ ⟨(Fin.succ 0 : Fin (k+2)).val + 1, h⟩) else 0)
        else 1) = 1 := by
    rw [if_neg (by simp)]
  have h2 : ∀ l : Fin k, (if (l.succ.succ : Fin (k+2)).val % 2 = 0 then
      (if h : (l.succ.succ : Fin (k+2)).val + 1 < k + 2 then
        A (Phi r τ l.succ.succ) (Phi r τ ⟨(l.succ.succ : Fin (k+2)).val + 1, h⟩) else 0)
        else 1) =
      (if l.val % 2 = 0 then
        (if h : l.val + 1 < k then
          A (r.succAbove (τ l)).succ (r.succAbove (τ ⟨l.val + 1, h⟩)).succ else 0) else 1) := by
    intro l
    by_cases hl : l.val % 2 = 0
    · rw [if_pos (by simp; omega), if_pos hl]
      by_cases hl1 : l.val + 1 < k
      · rw [dif_pos (by simp; omega), dif_pos hl1]
        have e : (⟨(l.succ.succ : Fin (k+2)).val + 1, by simp; omega⟩ : Fin (k+2)) =
            (⟨l.val + 1, hl1⟩ : Fin k).succ.succ := Fin.ext (by simp)
        rw [e, Phi_ss, Phi_ss]
      · rw [dif_neg (by simp; omega), dif_neg hl1]
    · rw [if_neg (by simp; omega), if_neg hl]
  rw [h0, h1, Finset.prod_congr rfl (fun l _ => h2 l)]
  ring

lemma pf_rec (k : ℕ) (A : Matrix (Fin (k+2)) (Fin (k+2)) R) :
    pfaffian A = ∑ r : Fin (k+1), (-1 : R) ^ (r : ℕ) * A 0 r.succ *
      pfaffian (A.submatrix (fun i => (r.succAbove i).succ) (fun i => (r.succAbove i).succ)) := by
  by_cases hk : Even k
  · have hk2 : Even (k+2) := by rcases hk with ⟨t, ht⟩; exact ⟨t+1, by omega⟩
    unfold pfaffian
    rw [if_pos hk2]
    simp only [if_pos hk, Finset.mul_sum]
    rw [← Finset.sum_product']
    symm
    refine Finset.sum_bij (fun a _ => Phi a.1 a.2) ?_ ?_ ?_ ?_
    · intro a ha
      simp only [Finset.mem_product, Finset.mem_univ, true_and, Finset.mem_filter] at ha ⊢
      exact (matching_Phi_iff a.1 a.2).2 ha
    · intro a ha b hb hab
      have h1 : a.1.succ = b.1.succ := by
        have := congrArg (fun σ : Perm (Fin (k+2)) => σ (Fin.succ 0)) hab
        simpa only [Phi_one] using this
      have h1' : a.1 = b.1 := Fin.succ_injective _ h1
      have h2 : lift1 (lift1 a.2) = lift1 (lift1 b.2) := by
        have := hab
        simp only [Phi] at this
        rw [h1'] at this
        exact mul_left_cancel this
      exact Prod.ext h1' (lift1_injective (lift1_injective h2))
    · intro σ hσ
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hσ
      have h0 : σ 0 = 0 := matching_zero σ hσ
      have h1 : σ (Fin.succ 0) ≠ 0 := by
        intro h
        rw [← h0] at h
        exact Fin.succ_ne_zero 0 (σ.injective h)
      set r := (σ (Fin.succ 0)).pred h1 with hr
      have hr' : r.succ = σ (Fin.succ 0) := Fin.succ_pred _ _
      set π := (rho r)⁻¹ * σ with hπ
      have hπ0 : π 0 = 0 := by
        rw [hπ, Perm.mul_apply, h0, Perm.inv_eq_iff_eq, rho_zero]
      obtain ⟨π₁, hπ₁⟩ := exists_lift1 π hπ0
      have hπ₁0 : π₁ 0 = 0 := by
        have : π (Fin.succ 0) = Fin.succ 0 := by
          rw [hπ, Perm.mul_apply, Perm.inv_eq_iff_eq, rho_one, hr']
        rw [hπ₁, lift1_succ] at this
        exact Fin.succ_injective _ this
      obtain ⟨τ, hτ⟩ := exists_lift1 π₁ hπ₁0
      have hσ' : σ = Phi r τ := by
        rw [Phi, ← hτ, ← hπ₁, hπ, mul_inv_cancel_left]
      refine ⟨(r, τ), ?_, hσ'.symm⟩
      simp only [Finset.mem_product, Finset.mem_univ, true_and, Finset.mem_filter]
      rw [← matching_Phi_iff r τ, ← hσ']
      exact hσ
    · intro a _
      rw [value_eq]
      rfl
  · have hk2 : ¬ Even (k+2) := by
      intro h; apply hk; rcases h with ⟨t, ht⟩; exact ⟨t-1, by omega⟩
    unfold pfaffian
    rw [if_neg hk2]
    simp [if_neg hk]

lemma pfaffian_zero (A : Matrix (Fin 0) (Fin 0) R) : pfaffian A = 1 := by
  unfold pfaffian
  rw [if_pos (by decide), Finset.sum_filter, Fintype.sum_unique, if_pos]
  · simp
  · exact ⟨fun i => i.elim0, fun i => i.elim0⟩

lemma pfaffian_one (A : Matrix (Fin 1) (Fin 1) R) : pfaffian A = 0 := by
  unfold pfaffian; rw [if_neg (by decide)]

lemma pfaffian_map {S : Type*} [CommRing S] (f : R →+* S) {m : ℕ} (A : Matrix (Fin m) (Fin m) R) :
    pfaffian (A.map f) = f (pfaffian A) := by
  unfold pfaffian
  split_ifs with h
  · rw [map_sum]
    refine Finset.sum_congr rfl fun σ _ => ?_
    rw [map_mul, map_intCast, map_prod]
    congr 1
    refine Finset.prod_congr rfl fun i _ => ?_
    split_ifs <;> simp [Matrix.map_apply]
  · simp

variable {M : Type*} [AddCommGroup M] [Module R M]

def gram (ω : M →ₗ[R] Module.Dual R M) {m : ℕ} (v : Fin m → M) : Matrix (Fin m) (Fin m) R :=
  fun i j => ω (v i) (v j)

lemma pf_gram (ω : M →ₗ[R] Module.Dual R M) (hω : ∀ v, ω v v = 0) :
    ∀ (m : ℕ) (v : Fin m → M), pfaffian (gram ω v) = pfAlt ω hω m v := by
  intro m
  induction m using Nat.strong_induction_on with
  | _ m ih =>
    intro v
    match m, ih, v with
    | 0, _, v => rw [pfaffian_zero, pfAlt_zero]
    | 1, _, v => rw [pfaffian_one, pfAlt_one]
    | k + 2, ih, v =>
      rw [pf_rec, pfAlt_succ_succ]
      refine Finset.sum_congr rfl fun r _ => ?_
      have := ih k (by omega) (fun i => v (r.succAbove i).succ)
      rw [← this]
      rfl

end Rec


/-! ### The bilinear form of an alternating matrix -/

section Form

variable {R : Type*} [CommRing R]

def formFun {n : ℕ} (A : Matrix (Fin n) (Fin n) R) (v w : Fin n → R) : R :=
  ∑ i : Fin n, ∑ j : Fin n, v i * A i j * w j

def omegaK {n : ℕ} (A : Matrix (Fin n) (Fin n) R) : (Fin n → R) →ₗ[R] Module.Dual R (Fin n → R) :=
  LinearMap.mk₂ R (formFun A)
    (fun v v' w => by
      simp only [formFun, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
      simp only [Pi.add_apply]; ring)
    (fun c v w => by
      simp only [formFun, smul_eq_mul, Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
      simp only [Pi.smul_apply, smul_eq_mul]; ring)
    (fun v w w' => by
      simp only [formFun, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
      simp only [Pi.add_apply]; ring)
    (fun c v w => by
      simp only [formFun, smul_eq_mul, Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
      simp only [Pi.smul_apply, smul_eq_mul]; ring)

lemma omegaK_apply {n : ℕ} (A : Matrix (Fin n) (Fin n) R) (v w : Fin n → R) :
    omegaK A v w = ∑ i : Fin n, ∑ j : Fin n, v i * A i j * w j := by
  simp [omegaK, formFun]

lemma omegaK_self {n : ℕ} (A : Matrix (Fin n) (Fin n) R) (hA : ∀ i, A i i = 0)
    (hA' : ∀ i j, A j i = -A i j) (v : Fin n → R) : omegaK A v v = 0 := by
  rw [omegaK_apply, ← Finset.sum_product']
  refine Finset.sum_involution (fun x _ => (x.2, x.1)) ?_ ?_ ?_ ?_
  · intro x _
    simp only
    rw [hA' x.1 x.2]; ring
  · intro x _ hx heq
    apply hx
    have : x.1 = x.2 := by
      have := congrArg Prod.fst heq
      simpa using this.symm
    rw [this, hA]; ring
  · intro x _; simp
  · intro x _; rfl

lemma omegaK_single {n : ℕ} (A : Matrix (Fin n) (Fin n) R) (i j : Fin n) :
    omegaK A (Pi.single i 1) (Pi.single j 1) = A i j := by
  rw [omegaK_apply]
  simp [Pi.single_apply]

lemma gram_single {n : ℕ} (A : Matrix (Fin n) (Fin n) R) :
    gram (omegaK A) (fun i => (Pi.single i (1 : R) : Fin n → R)) = A := by
  ext i j
  exact omegaK_single A i j

end Form

/-! ### The conjugated matrix -/

section Conj

open MvPolynomial

variable {F : Type*} [Field F]

abbrev Rg (n : ℕ) (F : Type*) [Field F] := MvPolynomial (Fin n × Fin n) F

lemma conj_eq_gram {n : ℕ} (K : Matrix (Fin n) (Fin n) F) :
    conjugatedMatrix K =
      gram (omegaK (K.map C)) (fun i => variableMatrix F n n i) := by
  ext i j
  simp only [conjugatedMatrix, gram, omegaK_apply, Matrix.mul_apply, Matrix.transpose_apply,
    Matrix.map_apply, Finset.sum_mul]
  rw [Finset.sum_comm]

lemma KC_alt {n : ℕ} (K : Matrix (Fin n) (Fin n) F) (hK : IsAlternating K) :
    (∀ i, (K.map (C : F →+* Rg n F)) i i = 0) ∧
      ∀ i j, (K.map (C : F →+* Rg n F)) j i = -(K.map (C : F →+* Rg n F)) i j := by
  refine ⟨fun i => ?_, fun i j => ?_⟩
  · simp [Matrix.map_apply, hK.1 i]
  · simp [Matrix.map_apply, hK.2 i j]

lemma omK_self {n : ℕ} (K : Matrix (Fin n) (Fin n) F) (hK : IsAlternating K) :
    ∀ v, omegaK (K.map (C : F →+* Rg n F)) v v = 0 :=
  fun v => omegaK_self _ (KC_alt K hK).1 (KC_alt K hK).2 v

lemma det_eq_pf {n : ℕ} (K : Matrix (Fin n) (Fin n) F) (hK : IsAlternating K)
    (hpf : pfaffian K = 1) :
    determinantPolynomial F n = pfaffian (conjugatedMatrix K) := by
  rw [conj_eq_gram, pf_gram _ (omK_self K hK), pfAlt_eq_det, ← pf_gram _ (omK_self K hK),
    gram_single, pfaffian_map, hpf, map_one, one_mul]
  rfl

lemma pf_ordered {R : Type*} [CommRing R] {n : ℕ} (M : Matrix (Fin n) (Fin n) R)
    (S : Finset (Fin n)) {k : ℕ} (h : S.card = k) :
    pfaffian (orderedSubmatrix M S S) =
      pfaffian (M.submatrix (S.orderEmbOfFin h) (S.orderEmbOfFin h)) := by
  subst h; rfl

lemma mem_firstRowPair {n : ℕ} (r x : Fin n) : x ∈ firstRowPair r ↔ x.val = 0 ∨ x = r := by
  simp [firstRowPair]

lemma firstRowPair_succ_eq {m : ℕ} (r : Fin (m+1)) :
    firstRowPair (r.succ : Fin (m+2)) = {0, r.succ} := by
  ext x
  rw [mem_firstRowPair, Finset.mem_insert, Finset.mem_singleton]
  constructor
  · rintro (h | h)
    · exact Or.inl (Fin.ext h)
    · exact Or.inr h
  · rintro (h | h)
    · exact Or.inl (by rw [h]; rfl)
    · exact Or.inr h

lemma card_firstRowPair_succ {m : ℕ} (r : Fin (m+1)) :
    (firstRowPair (r.succ : Fin (m+2))).card = 2 := by
  rw [firstRowPair_succ_eq, Finset.card_pair (Fin.succ_ne_zero r).symm]

lemma card_compl_firstRowPair_succ {m : ℕ} (r : Fin (m+1)) :
    (Finset.univ \ firstRowPair (r.succ : Fin (m+2))).card = m := by
  rw [Finset.card_univ_sdiff, card_firstRowPair_succ, Fintype.card_fin]; omega

lemma orderEmb_compl_firstRowPair {m : ℕ} (r : Fin (m+1)) :
    (Finset.univ \ firstRowPair (r.succ : Fin (m+2))).orderEmbOfFin
      (card_compl_firstRowPair_succ r) = fun i => (r.succAbove i).succ := by
  symm
  refine Finset.orderEmbOfFin_unique _ (fun i => ?_)
    (Fin.strictMono_succ.comp (Fin.strictMono_succAbove r))
  rw [Finset.mem_sdiff, mem_firstRowPair]
  refine ⟨Finset.mem_univ _, ?_⟩
  rintro (h | h)
  · exact Fin.succ_ne_zero _ (Fin.ext h)
  · exact Fin.succAbove_ne r i (Fin.succ_injective _ h)

lemma sum_filter_succ {m : ℕ} {β : Type*} [AddCommMonoid β] (G : Fin (m+2) → β) :
    ∑ r ∈ Finset.univ.filter (fun r : Fin (m+2) => r.val ≠ 0), G r = ∑ r : Fin (m+1), G r.succ := by
  rw [Finset.sum_filter, Fin.sum_univ_succ]
  simp

lemma C_sign {σ' : Type*} (k : ℕ) :
    (MvPolynomial.C ((-1 : F) ^ (k + 1 + 1)) : MvPolynomial σ' F) = (-1) ^ k := by
  rw [map_pow, map_neg, map_one, pow_add, pow_add]; simp

lemma part1 {k : ℕ} (K : Matrix (Fin (k+2)) (Fin (k+2)) F) (hK : IsAlternating K)
    (hpf : pfaffian K = 1) :
    determinantPolynomial F (k+2) =
      ∑ r ∈ Finset.univ.filter (fun r : Fin (k+2) => r.val ≠ 0),
        MvPolynomial.C ((-1 : F) ^ (r.val + 1)) * conjugatedMatrix K 0 r *
          pfaffian (orderedSubmatrix (conjugatedMatrix K) (Finset.univ \ firstRowPair r)
            (Finset.univ \ firstRowPair r)) := by
  rw [det_eq_pf K hK hpf, pf_rec, sum_filter_succ]
  refine Finset.sum_congr rfl fun r _ => ?_
  rw [Fin.val_succ, C_sign, pf_ordered _ _ (card_compl_firstRowPair_succ r),
    orderEmb_compl_firstRowPair]

end Conj


/-! ### Row-degree homogeneity -/

section Hom

open MvPolynomial

variable {F : Type*} [Field F]

def wt (n : ℕ) : Fin n × Fin n → (Fin n →₀ ℕ) := fun x => Finsupp.single x.1 1

lemma setmult_of_hom {n : ℕ} (T : Finset (Fin n)) (Q : Rg n F)
    (h : Q.IsWeightedHomogeneous (wt n) (∑ s ∈ T, Finsupp.single s 1)) :
    SetMultCost.IsSetMultilinearOn Prod.fst T Q := by
  intro m hm i
  have hdeg : Finsupp.weight (wt n) m = ∑ s ∈ T, Finsupp.single s 1 :=
    h (MvPolynomial.mem_support_iff.mp hm)
  have := congrArg (fun d => d i) hdeg
  simp only [Finsupp.weight_apply, Finsupp.finsetSum_apply, Finsupp.single_apply,
    Finset.sum_ite_eq', Finsupp.sum_apply, Finsupp.smul_apply, smul_eq_mul, wt, mul_ite,
    mul_one, mul_zero] at this
  exact this

lemma hom_omega {n : ℕ} (K : Matrix (Fin n) (Fin n) F) (a b : Fin n) :
    (omegaK (K.map (C : F →+* Rg n F)) (variableMatrix F n n a) (variableMatrix F n n b)).IsWeightedHomogeneous
      (wt n) (Finsupp.single a 1 + Finsupp.single b 1) := by
  rw [omegaK_apply]
  refine IsWeightedHomogeneous.sum _ _ _ fun i _ => IsWeightedHomogeneous.sum _ _ _ fun j _ => ?_
  have h := ((isWeightedHomogeneous_X F (wt n) (a, i)).mul
    (isWeightedHomogeneous_C (wt n) (K i j))).mul (isWeightedHomogeneous_X F (wt n) (b, j))
  simpa [wt, variableMatrix, Matrix.map_apply] using h

lemma hom_entry {n : ℕ} (K : Matrix (Fin n) (Fin n) F) (a b : Fin n) :
    (conjugatedMatrix K a b).IsWeightedHomogeneous (wt n)
      (Finsupp.single a 1 + Finsupp.single b 1) := by
  rw [conj_eq_gram]
  exact hom_omega K a b

lemma hom_pfAlt {n : ℕ} (K : Matrix (Fin n) (Fin n) F) (hK : IsAlternating K) :
    ∀ (m : ℕ) (s : Fin m → Fin n),
      (pfAlt (omegaK (K.map (C : F →+* Rg n F))) (omK_self K hK) m
        (fun t => variableMatrix F n n (s t))).IsWeightedHomogeneous (wt n)
        (∑ t, Finsupp.single (s t) 1) := by
  intro m
  induction m using Nat.strong_induction_on with
  | _ m ih =>
    intro s
    match m, ih, s with
    | 0, _, s =>
      rw [pfAlt_zero]
      simpa using isWeightedHomogeneous_one F (wt n)
    | 1, _, s =>
      rw [pfAlt_one]
      exact isWeightedHomogeneous_zero F (wt n) _
    | k + 2, ih, s =>
      rw [pfAlt_succ_succ]
      refine IsWeightedHomogeneous.sum _ _ _ fun r _ => ?_
      have hsign : ((-1 : Rg n F) ^ (r : ℕ)).IsWeightedHomogeneous (wt n) 0 := by
        have : ((-1 : Rg n F) ^ (r : ℕ)) = C ((-1 : F) ^ (r : ℕ)) := by simp
        rw [this]; exact isWeightedHomogeneous_C _ _
      have hrec := ih k (by omega) (fun t => s ((r.succAbove t).succ))
      have hdeg : (∑ t : Fin (k+2), Finsupp.single (s t) 1) =
          0 + (Finsupp.single (s 0) 1 + Finsupp.single (s r.succ) 1) +
            ∑ t : Fin k, Finsupp.single (s ((r.succAbove t).succ)) 1 := by
        rw [Fin.sum_univ_succ, Fin.sum_univ_succAbove _ r]
        abel
      rw [hdeg]
      exact (hsign.mul (hom_omega K (s 0) (s r.succ))).mul hrec

lemma hom_pf_ordered {n : ℕ} (K : Matrix (Fin n) (Fin n) F) (hK : IsAlternating K)
    (S : Finset (Fin n)) :
    (pfaffian (orderedSubmatrix (conjugatedMatrix K) S S)).IsWeightedHomogeneous (wt n)
      (∑ s ∈ S, Finsupp.single s 1) := by
  have h1 : orderedSubmatrix (conjugatedMatrix K) S S =
      gram (omegaK (K.map (C : F →+* Rg n F)))
        (fun t => variableMatrix F n n (S.orderEmbOfFin rfl t)) := by
    rw [orderedSubmatrix, conj_eq_gram]; rfl
  have hsum : (∑ t : Fin S.card, Finsupp.single (S.orderEmbOfFin rfl t) 1) =
      ∑ s ∈ S, (Finsupp.single s 1 : Fin n →₀ ℕ) := by
    conv_rhs => rw [← Finset.image_orderEmbOfFin_univ S rfl]
    rw [Finset.sum_image (fun a _ b _ h => (S.orderEmbOfFin rfl).injective h)]
  rw [h1, pf_gram _ (omK_self K hK), ← hsum]
  exact hom_pfAlt K hK S.card (fun t => S.orderEmbOfFin rfl t)

lemma part2 {k : ℕ} (hk : 1 ≤ k) (K : Matrix (Fin (k+2)) (Fin (k+2)) F) (hK : IsAlternating K)
    (r : Fin (k+2)) (hr : r.val ≠ 0) :
    (firstRowPair r).Nonempty ∧ firstRowPair r ≠ Finset.univ ∧
      SetMultCost.IsSetMultilinearOn Prod.fst (firstRowPair r) (conjugatedMatrix K 0 r) ∧
      SetMultCost.IsSetMultilinearOn Prod.fst (Finset.univ \ firstRowPair r)
        (pfaffian (orderedSubmatrix (conjugatedMatrix K) (Finset.univ \ firstRowPair r)
          (Finset.univ \ firstRowPair r))) := by
  obtain ⟨r', hr'⟩ := Fin.exists_succ_eq.mpr (show r ≠ 0 from fun h => hr (by simp [h]))
  subst hr'
  refine ⟨⟨0, by rw [mem_firstRowPair]; left; rfl⟩, ?_, ?_, ?_⟩
  · intro h
    have := congrArg Finset.card h
    rw [card_firstRowPair_succ, Finset.card_univ, Fintype.card_fin] at this
    omega
  · apply setmult_of_hom
    rw [firstRowPair_succ_eq, Finset.sum_pair (Fin.succ_ne_zero r').symm]
    exact hom_entry K 0 r'.succ
  · exact setmult_of_hom _ _ (hom_pf_ordered K hK _)

lemma part3 {k : ℕ} (hk : 1 ≤ k) (K : Matrix (Fin (k+2)) (Fin (k+2)) F) (hK : IsAlternating K)
    (hpf : pfaffian K = 1) :
    HasPartitionDecomposition (determinantPolynomial F (k+2)) (k + 1) := by
  refine ⟨fun j => firstRowPair j.succ,
    fun j => MvPolynomial.C ((-1 : F) ^ (j.succ.val + 1)) * conjugatedMatrix K 0 j.succ,
    fun j => pfaffian (orderedSubmatrix (conjugatedMatrix K) (Finset.univ \ firstRowPair j.succ)
      (Finset.univ \ firstRowPair j.succ)), fun j => ?_, ?_⟩
  · obtain ⟨h1, h2, _, h4⟩ := part2 hk K hK j.succ (by simp)
    refine ⟨h1, h2, ?_, h4⟩
    apply setmult_of_hom
    dsimp only
    rw [firstRowPair_succ_eq, Finset.sum_pair (Fin.succ_ne_zero j).symm]
    have := (isWeightedHomogeneous_C (wt (k+2)) ((-1 : F) ^ (j.succ.val + 1))).mul
      (hom_entry K 0 j.succ)
    simpa using this
  · rw [part1 K hK hpf, sum_filter_succ]

end Hom

end P2M_e817731f

open P2M_e817731f in
theorem solution {F : Type*} [Field F] (n : ℕ) (hn : 3 ≤ n) (he : Even n)
    (K : Matrix (Fin n) (Fin n) F) (hK : IsAlternating K) (hpf : pfaffian K = 1) :
    let M := conjugatedMatrix K
    let first : Fin n := ⟨0, by omega⟩
    (determinantPolynomial F n =
      ∑ r ∈ Finset.univ.filter (fun r : Fin n => r.val ≠ 0),
        MvPolynomial.C ((-1 : F) ^ (r.val + 1)) * M first r *
          pfaffian (orderedSubmatrix M (Finset.univ \ firstRowPair r)
            (Finset.univ \ firstRowPair r))) ∧
    (∀ r : Fin n, r.val ≠ 0 →
      (firstRowPair r).Nonempty ∧ firstRowPair r ≠ Finset.univ ∧
      SetMultCost.IsSetMultilinearOn Prod.fst (firstRowPair r) (M first r) ∧
      SetMultCost.IsSetMultilinearOn Prod.fst (Finset.univ \ firstRowPair r)
        (pfaffian (orderedSubmatrix M (Finset.univ \ firstRowPair r)
          (Finset.univ \ firstRowPair r)))) ∧
    HasPartitionDecomposition (determinantPolynomial F n) (n - 1) := by
  obtain ⟨k, rfl⟩ : ∃ k, n = k + 2 := ⟨n - 2, by omega⟩
  have hk : 1 ≤ k := by omega
  intro M first
  have hf : first = 0 := Fin.ext (by simp [first])
  rw [hf]
  exact ⟨part1 K hK hpf, fun r hr => part2 hk K hK r hr, part3 hk K hK hpf⟩
