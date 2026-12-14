-- Prove2me | solution 1 for SimpleOmega94.laurent_poly_kron
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-12-14T13:33:12.78208+00:00
-- url     : https://prove2.me/submissions/e200e181-231f-4cf2-a1fa-2cd29ee2474e

import Definitions.hex_68.hex_eb.Def_SimpleOmega94_SpectralSpace
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.LinearAlgebra.Matrix.Block
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.Data.Nat.Choose.Vandermonde
import Mathlib.Analysis.Convex.Slope
import Mathlib.Analysis.Subadditive
import Mathlib.Topology.Order.MonotoneContinuity
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Analysis.SpecificLimits.Basic

set_option autoImplicit false

noncomputable section

open PiTensorProduct TensorProduct BigOperators Filter Topology
open scoped Classical

namespace SimpleOmega94.LaurentPolyKron

/-! ## Section 0: Coordinate tensor algebra and restrictions -/

private def kronCoord {A : Type} [CommSemiring A] {k : ℕ} {n₁ n₂ : Fin k → ℕ}
    (c₁ : (∀ s, Fin (n₁ s)) → A) (c₂ : (∀ s, Fin (n₂ s)) → A) :
    (∀ s, Fin (n₁ s * n₂ s)) → A :=
  fun idx =>
    c₁ (fun s => (finProdFinEquiv.symm (idx s)).1) *
    c₂ (fun s => (finProdFinEquiv.symm (idx s)).2)

private def kronPowCoord {A : Type} [CommSemiring A] {k : ℕ} {dims : Fin k → ℕ}
    (c : (∀ s, Fin (dims s)) → A) : ∀ m : ℕ, (∀ s, Fin (dims s ^ m)) → A :=
  Nat.rec (motive := fun m => (∀ s, Fin (dims s ^ m)) → A)
    (fun _ => 1) (fun _ ih => kronCoord ih c)

private def addCoord {A : Type} [Zero A] {d : ℕ} {n₁ n₂ : Fin d → ℕ}
    (c₁ : (∀ s, Fin (n₁ s)) → A) (c₂ : (∀ s, Fin (n₂ s)) → A) :
    (∀ s, Fin (n₁ s + n₂ s)) → A :=
  fun idx =>
    if h1 : ∀ s, (idx s).1 < n₁ s then
      c₁ (fun s => ⟨(idx s).1, h1 s⟩)
    else if h2 : ∀ s, n₁ s ≤ (idx s).1 then
      c₂ (fun s => ⟨(idx s).1 - n₁ s, by have := (idx s).2; have := h2 s; omega⟩)
    else 0

private def diagCoord (A : Type) [Zero A] [One A] (d q : ℕ) : (∀ _ : Fin d, Fin q) → A :=
  fun idx => if ∀ s t : Fin d, idx s = idx t then 1 else 0

private def closeCoord {A : Type} [CommSemiring A] {d m : ℕ} {dims : Fin (d + m) → ℕ}
    (c : (∀ s : Fin (d + m), Fin (dims s)) → A)
    (ξ : ∀ r : Fin m, Fin (dims (Fin.natAdd d r)) → A) :
    (∀ i : Fin d, Fin (dims (Fin.castAdd m i))) → A :=
  fun idx_d =>
    ∑ idx_m : (∀ r : Fin m, Fin (dims (Fin.natAdd d r))),
      c (Fin.addCases (motive := fun s => Fin (dims s)) idx_d idx_m) *
      ∏ r : Fin m, ξ r (idx_m r)

private lemma kronPowCoord_zero {A : Type} [CommSemiring A] {k : ℕ} {dims : Fin k → ℕ}
    (c : (∀ s, Fin (dims s)) → A) :
    kronPowCoord c 0 = fun _ => 1 := rfl

private lemma kronPowCoord_succ {A : Type} [CommSemiring A] {k : ℕ} {dims : Fin k → ℕ}
    (c : (∀ s, Fin (dims s)) → A) (m : ℕ) :
    kronPowCoord c (m + 1) = kronCoord (kronPowCoord c m) c := rfl

private lemma map_kronCoord {A B : Type} [CommSemiring A] [CommSemiring B]
    (f : A →+* B) {k : ℕ} {n₁ n₂ : Fin k → ℕ}
    (c₁ : (∀ s, Fin (n₁ s)) → A) (c₂ : (∀ s, Fin (n₂ s)) → A) :
    (fun idx => f (kronCoord c₁ c₂ idx)) = kronCoord (fun idx => f (c₁ idx)) (fun idx => f (c₂ idx)) := by
  funext idx; simp [kronCoord, map_mul]

private lemma map_kronPowCoord {A B : Type} [CommSemiring A] [CommSemiring B]
    (f : A →+* B) {k : ℕ} {dims : Fin k → ℕ}
    (c : (∀ s, Fin (dims s)) → A) (m : ℕ) :
    (fun idx => f (kronPowCoord c m idx)) = kronPowCoord (fun idx => f (c idx)) m := by
  induction m with
  | zero => funext idx; simp [kronPowCoord_zero]
  | succ m ih =>
    funext idx
    change f (kronCoord (kronPowCoord c m) c idx) =
      kronCoord (kronPowCoord (fun i => f (c i)) m) (fun i => f (c i)) idx
    simp only [kronCoord, map_mul]
    rw [← congrFun ih]

private lemma map_addCoord {A B : Type} [CommSemiring A] [CommSemiring B]
    (f : A →+* B) {d : ℕ} {n₁ n₂ : Fin d → ℕ}
    (c₁ : (∀ s, Fin (n₁ s)) → A) (c₂ : (∀ s, Fin (n₂ s)) → A) :
    (fun idx => f (addCoord c₁ c₂ idx)) = addCoord (fun idx => f (c₁ idx)) (fun idx => f (c₂ idx)) := by
  funext idx
  simp only [addCoord]
  split_ifs <;> simp

private lemma kronCoord_ne_zero {A : Type} [CommRing A] [NoZeroDivisors A] {k : ℕ}
    {n₁ n₂ : Fin k → ℕ} {c₁ : (∀ s, Fin (n₁ s)) → A} {c₂ : (∀ s, Fin (n₂ s)) → A}
    (h₁ : ∃ idx, c₁ idx ≠ 0) (h₂ : ∃ idx, c₂ idx ≠ 0) :
    ∃ idx, kronCoord c₁ c₂ idx ≠ 0 := by
  obtain ⟨i₁, hi₁⟩ := h₁
  obtain ⟨i₂, hi₂⟩ := h₂
  refine ⟨fun s => finProdFinEquiv (i₁ s, i₂ s), ?_⟩
  simp [kronCoord, mul_ne_zero hi₁ hi₂]

private lemma kronPowCoord_ne_zero {A : Type} [CommRing A] [NoZeroDivisors A] [Nontrivial A]
    {k : ℕ} {dims : Fin k → ℕ} {c : (∀ s, Fin (dims s)) → A}
    (hc : ∃ idx, c idx ≠ 0) (m : ℕ) :
    ∃ idx, kronPowCoord c m idx ≠ 0 := by
  induction m with
  | zero => exact ⟨fun _ => ⟨0, Nat.zero_lt_one⟩, one_ne_zero⟩
  | succ m ih => exact kronCoord_ne_zero ih hc

/-- Coordinate matrix restriction over a subset `S ⊆ A`. -/
private def CoordRestrictOver {A : Type} [CommSemiring A] (S : Set A) {d : ℕ}
    {n₁ n₂ : Fin d → ℕ} (c₁ : (∀ s, Fin (n₁ s)) → A) (c₂ : (∀ s, Fin (n₂ s)) → A) : Prop :=
  ∃ M : ∀ s : Fin d, Fin (n₁ s) → Fin (n₂ s) → A,
    (∀ s i j, M s i j ∈ S) ∧
    ∀ idx₁, c₁ idx₁ = ∑ idx₂, c₂ idx₂ * ∏ s, M s (idx₁ s) (idx₂ s)

private lemma coordRestrictOver_refl {A : Type} [CommSemiring A] {S : Set A}
    (h0 : (0 : A) ∈ S) (h1 : (1 : A) ∈ S) {d : ℕ} {n : Fin d → ℕ}
    (c : (∀ s, Fin (n s)) → A) : CoordRestrictOver S c c := by
  refine ⟨fun s i j => if i = j then 1 else 0, fun s i j => by dsimp only; split_ifs <;> assumption,
    fun idx₁ => ?_⟩
  rw [Finset.sum_eq_single idx₁]
  · simp
  · intro idx₂ _ hne
    have : ∃ s, idx₁ s ≠ idx₂ s := by
      by_contra h; push Not at h; exact hne (funext h).symm
    obtain ⟨s₀, hs₀⟩ := this
    rw [Finset.prod_eq_zero (Finset.mem_univ s₀) (by simp [hs₀]), mul_zero]
  · intro h; exact absurd (Finset.mem_univ _) h

private lemma coordRestrictOver_trans {A : Type} [CommSemiring A] {S : Set A}
    (h0 : (0 : A) ∈ S) (hadd : ∀ a b, a ∈ S → b ∈ S → a + b ∈ S)
    (hmul : ∀ a b, a ∈ S → b ∈ S → a * b ∈ S) {d : ℕ} {n₁ n₂ n₃ : Fin d → ℕ}
    {c₁ : (∀ s, Fin (n₁ s)) → A} {c₂ : (∀ s, Fin (n₂ s)) → A} {c₃ : (∀ s, Fin (n₃ s)) → A}
    (h12 : CoordRestrictOver S c₁ c₂) (h23 : CoordRestrictOver S c₂ c₃) :
    CoordRestrictOver S c₁ c₃ := by
  obtain ⟨M₁, hM₁S, hM₁⟩ := h12
  obtain ⟨M₂, hM₂S, hM₂⟩ := h23
  refine ⟨fun s i k => ∑ j : Fin (n₂ s), M₁ s i j * M₂ s j k, ?_, fun idx₁ => ?_⟩
  · intro s i k
    exact Finset.sum_induction _ (· ∈ S) hadd h0 fun j _ => hmul _ _ (hM₁S s i j) (hM₂S s j k)
  · rw [hM₁ idx₁]
    simp_rw [hM₂, Finset.sum_mul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun idx₃ _ => ?_
    simp_rw [mul_assoc, ← Finset.mul_sum]
    congr 1
    rw [Fintype.prod_sum]
    refine Finset.sum_congr rfl fun idx₂ _ => ?_
    rw [← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun s _ => mul_comm _ _

private lemma coordRestrictOver_of_equiv {A : Type} [CommSemiring A] {S : Set A}
    (h0 : (0 : A) ∈ S) (h1 : (1 : A) ∈ S) {d : ℕ} {n₁ n₂ : Fin d → ℕ}
    (e : ∀ s : Fin d, Fin (n₁ s) ≃ Fin (n₂ s))
    (c₂ : (∀ s, Fin (n₂ s)) → A) :
    CoordRestrictOver S (fun idx₁ => c₂ (fun s => e s (idx₁ s))) c₂ := by
  refine ⟨fun s i j => if e s i = j then 1 else 0,
    fun s i j => by dsimp only; split_ifs <;> assumption, fun idx₁ => ?_⟩
  rw [Finset.sum_eq_single (fun s => e s (idx₁ s))]
  · simp
  · intro idx₂ _ hne
    have : ∃ s, e s (idx₁ s) ≠ idx₂ s := by
      by_contra h; push Not at h; exact hne (funext h).symm
    obtain ⟨s₀, hs₀⟩ := this
    rw [Finset.prod_eq_zero (Finset.mem_univ s₀) (by simp [hs₀]), mul_zero]
  · intro h; exact absurd (Finset.mem_univ _) h

private lemma coordRestrictOver_kron {A : Type} [CommSemiring A] {S : Set A}
    (hmul : ∀ a b, a ∈ S → b ∈ S → a * b ∈ S) {d : ℕ} {n₁ n₂ m₁ m₂ : Fin d → ℕ}
    {c₁ : (∀ s, Fin (n₁ s)) → A} {c₂ : (∀ s, Fin (n₂ s)) → A}
    {d₁ : (∀ s, Fin (m₁ s)) → A} {d₂ : (∀ s, Fin (m₂ s)) → A}
    (hc : CoordRestrictOver S c₁ c₂) (hd : CoordRestrictOver S d₁ d₂) :
    CoordRestrictOver S (kronCoord c₁ d₁) (kronCoord c₂ d₂) := by
  obtain ⟨M, hMS, hM⟩ := hc
  obtain ⟨N, hNS, hN⟩ := hd
  refine ⟨fun s i j =>
    M s (finProdFinEquiv.symm i).1 (finProdFinEquiv.symm j).1 *
    N s (finProdFinEquiv.symm i).2 (finProdFinEquiv.symm j).2,
    fun s i j => hmul _ _ (hMS _ _ _) (hNS _ _ _), fun idx₁ => ?_⟩
  simp only [kronCoord, hM, hN, Finset.sum_mul, Finset.mul_sum]
  let eIdx : ((∀ s, Fin (n₂ s)) × (∀ s, Fin (m₂ s))) ≃ (∀ s, Fin (n₂ s * m₂ s)) :=
    (Equiv.arrowProdEquivProdArrow _ _ _).symm.trans (Equiv.piCongrRight fun _ => finProdFinEquiv)
  rw [Finset.sum_comm, ← Fintype.sum_prod_type', ← Equiv.sum_comp eIdx]
  refine Finset.sum_congr rfl fun p _ => ?_
  simp only [eIdx, Equiv.trans_apply, Equiv.piCongrRight_apply, Pi.map_apply,
    Equiv.arrowProdEquivProdArrow, Equiv.coe_fn_symm_mk, Equiv.symm_apply_apply,
    Finset.prod_mul_distrib]
  ring

private lemma tprod_basis_coord {K : Type} [Field K] {d : ℕ} {n : Fin d → ℕ}
    (c : (∀ s : Fin d, Fin (n s)) → K) (idx : ∀ s : Fin d, Fin (n s)) :
    (constantBaseRingEquiv (Fin d) K)
      (PiTensorProduct.map (fun s => LinearMap.proj (idx s)) (coordTensor K n c).t) = c idx := by
  show (constantBaseRingEquiv (Fin d) K)
    (PiTensorProduct.map (fun s => LinearMap.proj (idx s))
      (∑ j : ∀ s : Fin d, Fin (n s),
        c j • tprod K (s := finSpace K n) (fun s => Pi.single (j s) (1 : K)))) = c idx
  rw [map_sum, map_sum, Finset.sum_eq_single idx]
  · simp only [map_smul, PiTensorProduct.map_tprod, constantBaseRingEquiv_tprod,
      LinearMap.proj_apply, Pi.single_eq_same, Finset.prod_const_one, smul_eq_mul, mul_one]
  · intro j _ hji
    have hex : ∃ s : Fin d, j s ≠ idx s := by
      by_contra hall; push Not at hall; exact hji (funext hall)
    obtain ⟨s₀, hs₀⟩ := hex
    simp only [map_smul, PiTensorProduct.map_tprod, constantBaseRingEquiv_tprod,
      LinearMap.proj_apply, smul_eq_mul]
    rw [Finset.prod_eq_zero (Finset.mem_univ s₀) (by simp [Pi.single_eq_of_ne (Ne.symm hs₀)]),
      mul_zero]
  · intro h; exact absurd (Finset.mem_univ _) h

private lemma coordTensor_ext_t {K : Type} [Field K] {d : ℕ} {n : Fin d → ℕ}
    {t₁ t₂ : PiTensorProduct K (finSpace K n)}
    (h : ∀ idx : ∀ s : Fin d, Fin (n s),
      (constantBaseRingEquiv (Fin d) K) (PiTensorProduct.map (fun s => LinearMap.proj (idx s)) t₁) =
      (constantBaseRingEquiv (Fin d) K) (PiTensorProduct.map (fun s => LinearMap.proj (idx s)) t₂)) :
    t₁ = t₂ := by
  let b : ∀ s : Fin d, Module.Basis (Fin (n s)) K (finSpace K n s) :=
    fun s => Pi.basisFun K (Fin (n s))
  let B := Basis.piTensorProduct b
  apply B.repr.injective
  ext idx
  have hcoord : ∀ t : PiTensorProduct K (finSpace K n),
      (constantBaseRingEquiv (Fin d) K) (PiTensorProduct.map (fun s => LinearMap.proj (idx s)) t) =
      B.repr t idx := by
    intro t
    have key : ((constantBaseRingEquiv (Fin d) K).toLinearMap ∘ₗ
        PiTensorProduct.map (fun s => LinearMap.proj (idx s))) = B.coord idx := by
      apply PiTensorProduct.ext
      apply MultilinearMap.ext; intro v
      simp only [LinearMap.compMultilinearMap_apply, LinearMap.coe_comp, Function.comp_apply,
        PiTensorProduct.map_tprod, AlgEquiv.toLinearMap_apply, constantBaseRingEquiv_tprod,
        Module.Basis.coord_apply, LinearMap.proj_apply]
      have hb := (Basis.piTensorProduct_repr_tprod_apply b v idx).symm
      simp [b, B, Pi.basisFun_repr]
    simpa [Module.Basis.coord_apply] using LinearMap.congr_fun key t
  rw [← hcoord t₁, ← hcoord t₂, h idx]

private lemma coordTensor_eq_t {K : Type} [Field K] {d : ℕ} {n : Fin d → ℕ}
    (t : PiTensorProduct K (finSpace K n)) :
    t = (coordTensor K n (fun idx =>
      (constantBaseRingEquiv (Fin d) K) (PiTensorProduct.map (fun s => LinearMap.proj (idx s)) t))).t := by
  apply coordTensor_ext_t; intro idx; rw [tprod_basis_coord]

private lemma coordTensor_t_ne_zero_iff {K : Type} [Field K] {d : ℕ} {n : Fin d → ℕ}
    (c : (∀ s : Fin d, Fin (n s)) → K) :
    (coordTensor K n c).t ≠ 0 ↔ ∃ idx, c idx ≠ 0 := by
  constructor
  · intro hne
    by_contra hall; push Not at hall; apply hne
    apply coordTensor_ext_t; intro idx
    rw [tprod_basis_coord, hall idx]
    show (0 : K) = (constantBaseRingEquiv (Fin d) K)
      (PiTensorProduct.map (fun s => LinearMap.proj (idx s)) (0 : PiTensorProduct K (finSpace K n)))
    rw [map_zero, map_zero]
  · rintro ⟨idx, hidx⟩ h0
    have := tprod_basis_coord c idx
    have h0' : (coordTensor K n c).t = (0 : PiTensorProduct K (finSpace K n)) := h0
    rw [h0', map_zero, map_zero] at this
    exact hidx this.symm

private lemma coordTensor_restrict_iff {K : Type} [Field K] {d : ℕ}
    {n₁ n₂ : Fin d → ℕ}
    (c₁ : (∀ s : Fin d, Fin (n₁ s)) → K) (c₂ : (∀ s : Fin d, Fin (n₂ s)) → K) :
    MME.TensorObj.Restrict (coordTensor K n₁ c₁) (coordTensor K n₂ c₂) ↔
      CoordRestrictOver Set.univ c₁ c₂ := by
  constructor
  · rintro ⟨g, hg⟩
    let g' : ∀ s : Fin d, finSpace K n₂ s →ₗ[K] finSpace K n₁ s := g
    refine ⟨fun s i j => g' s (Pi.single j (1 : K)) i, fun _ _ _ => trivial, fun idx₁ => ?_⟩
    have hL := tprod_basis_coord c₁ idx₁
    rw [← hg] at hL
    have hL' : (constantBaseRingEquiv (Fin d) K)
        (PiTensorProduct.map (fun s => LinearMap.proj (idx₁ s))
          (PiTensorProduct.map g'
            (∑ idx₂ : ∀ s : Fin d, Fin (n₂ s),
              c₂ idx₂ • tprod K (s := finSpace K n₂) (fun s => Pi.single (idx₂ s) (1 : K))))) = c₁ idx₁ := hL
    rw [← hL', map_sum, map_sum, map_sum]
    refine Finset.sum_congr rfl fun idx₂ _ => ?_
    simp only [map_smul, PiTensorProduct.map_tprod, constantBaseRingEquiv_tprod,
      LinearMap.proj_apply, smul_eq_mul]
  · rintro ⟨M, _, hM⟩
    let g : ∀ s : Fin d, finSpace K n₂ s →ₗ[K] finSpace K n₁ s := fun s =>
      { toFun := fun v i => ∑ j : Fin (n₂ s), M s i j * v j
        map_add' := fun u v => by ext i; simp [mul_add, Finset.sum_add_distrib]
        map_smul' := fun a v => by ext i; simp [Finset.mul_sum]; refine Finset.sum_congr rfl fun j _ => by ring }
    refine ⟨g, ?_⟩
    apply coordTensor_ext_t; intro idx₁
    rw [tprod_basis_coord, hM idx₁]
    change (constantBaseRingEquiv (Fin d) K)
      (PiTensorProduct.map (fun s => LinearMap.proj (idx₁ s))
        (PiTensorProduct.map g
          (∑ idx₂ : ∀ s : Fin d, Fin (n₂ s),
            c₂ idx₂ • tprod K (s := finSpace K n₂) (fun s => Pi.single (idx₂ s) (1 : K))))) = _
    rw [map_sum, map_sum, map_sum]
    refine Finset.sum_congr rfl fun idx₂ _ => ?_
    simp only [map_smul, PiTensorProduct.map_tprod, constantBaseRingEquiv_tprod,
      LinearMap.proj_apply, smul_eq_mul]
    congr 1
    refine Finset.prod_congr rfl fun s _ => ?_
    simp only [g, LinearMap.coe_mk, AddHom.coe_mk]
    rw [Finset.sum_eq_single (idx₂ s)]
    · simp
    · intro j _ hj; simp [Pi.single_eq_of_ne hj]
    · intro h; exact absurd (Finset.mem_univ _) h

private lemma exists_iso_coordTensor {K : Type} [Field K] {d : ℕ} (X : MME.TensorObj K d) :
    ∃ (n : Fin d → ℕ) (c : (∀ s : Fin d, Fin (n s)) → K),
      MME.TensorObj.Isomorphic X (coordTensor K n c) := by
  let _ := X.acg; let _ := X.mod; let _ := X.fin
  let n : Fin d → ℕ := fun s => Module.finrank K (X.V s)
  let b : ∀ s : Fin d, Module.Basis (Fin (n s)) K (X.V s) := fun s => Module.finBasis K (X.V s)
  let e : ∀ s : Fin d, X.V s ≃ₗ[K] finSpace K n s := fun s => (b s).equivFun
  let t' : PiTensorProduct K (finSpace K n) := PiTensorProduct.map (fun s => (e s).toLinearMap) X.t
  let c : (∀ s : Fin d, Fin (n s)) → K := fun idx =>
    (constantBaseRingEquiv (Fin d) K) (PiTensorProduct.map (fun s => LinearMap.proj (idx s)) t')
  have ht' : t' = (coordTensor K n c).t := coordTensor_eq_t t'
  refine ⟨n, c, ⟨fun s => (e s).symm.toLinearMap, ?_⟩, ⟨fun s => (e s).toLinearMap, ?_⟩⟩
  · show PiTensorProduct.map (fun s => (e s).symm.toLinearMap) (coordTensor K n c).t = X.t
    rw [← ht']
    dsimp only [t']
    rw [← LinearMap.comp_apply, ← PiTensorProduct.map_comp]
    have hid : (fun s => (e s).symm.toLinearMap ∘ₗ (e s).toLinearMap) =
        (fun s => (LinearMap.id : X.V s →ₗ[K] X.V s)) := by funext s; ext v; simp
    rw [hid, PiTensorProduct.map_id]; rfl
  · exact ht'

private lemma coordTensor_kron_iso {K : Type} [Field K] {d : ℕ}
    {n₁ n₂ : Fin d → ℕ}
    (c₁ : (∀ s : Fin d, Fin (n₁ s)) → K) (c₂ : (∀ s : Fin d, Fin (n₂ s)) → K) :
    MME.TensorObj.Isomorphic
      (MME.TensorObj.kron (coordTensor K n₁ c₁) (coordTensor K n₂ c₂))
      (coordTensor K (fun s => n₁ s * n₂ s) (kronCoord c₁ c₂)) := by
  let fwd : ∀ s : Fin d,
      finSpace K (fun s => n₁ s * n₂ s) s →ₗ[K] (finSpace K n₁ s ⊗[K] finSpace K n₂ s) := fun s =>
    { toFun := fun v => ∑ p : Fin (n₁ s) × Fin (n₂ s),
        v (finProdFinEquiv p) • (Pi.single p.1 (1 : K) ⊗ₜ[K] Pi.single p.2 (1 : K))
      map_add' := fun u v => by simp [add_smul, Finset.sum_add_distrib]
      map_smul' := fun a v => by simp [Finset.smul_sum, smul_smul] }
  let bwd : ∀ s : Fin d,
      (finSpace K n₁ s ⊗[K] finSpace K n₂ s) →ₗ[K] finSpace K (fun s => n₁ s * n₂ s) s := fun s =>
    TensorProduct.lift
      { toFun := fun u =>
          { toFun := fun v r => u (finProdFinEquiv.symm r).1 * v (finProdFinEquiv.symm r).2
            map_add' := fun v₁ v₂ => by ext r; simp [mul_add]
            map_smul' := fun a v => by ext r; simp; ring }
        map_add' := fun u₁ u₂ => by ext v r; simp [add_mul]
        map_smul' := fun a u => by ext v r; simp; ring }
  have hfwd_single : ∀ (s : Fin d) (r : Fin (n₁ s * n₂ s)),
      fwd s (Pi.single r (1 : K)) =
        Pi.single (finProdFinEquiv.symm r).1 (1 : K) ⊗ₜ[K]
        Pi.single (finProdFinEquiv.symm r).2 (1 : K) := by
    intro s r
    simp only [fwd, LinearMap.coe_mk, AddHom.coe_mk]
    rw [Finset.sum_eq_single (finProdFinEquiv.symm r)]
    · rw [Equiv.apply_symm_apply, Pi.single_eq_same, one_smul]
    · intro p _ hp
      have hne : finProdFinEquiv p ≠ r := fun h => hp (by rw [← h, Equiv.symm_apply_apply])
      simp [Pi.single_eq_of_ne hne]
    · intro h; exact absurd (Finset.mem_univ _) h
  have hbwd_single : ∀ (s : Fin d) (a : Fin (n₁ s)) (b : Fin (n₂ s)),
      bwd s (Pi.single a (1 : K) ⊗ₜ[K] Pi.single b (1 : K)) =
        Pi.single (finProdFinEquiv (a, b)) (1 : K) := by
    intro s a b; ext r
    simp only [bwd, TensorProduct.lift.tmul, LinearMap.coe_mk, AddHom.coe_mk, Pi.single_apply]
    by_cases hr : r = finProdFinEquiv (a, b)
    · subst hr; simp
    · have hne : finProdFinEquiv.symm r ≠ (a, b) := fun hp => hr (by rw [← hp, Equiv.apply_symm_apply])
      rw [if_neg hr]
      by_cases h1 : (finProdFinEquiv.symm r).1 = a
      · have h2 : (finProdFinEquiv.symm r).2 ≠ b := fun h2 => hne (Prod.ext h1 h2)
        rw [if_pos h1, if_neg h2, mul_zero]
      · rw [if_neg h1, zero_mul]
  have hinter : ∀ (v₁ : ∀ s, finSpace K n₁ s) (v₂ : ∀ s, finSpace K n₂ s),
      MME.interchange (tprod K v₁) (tprod K v₂) = tprod K (fun s => v₁ s ⊗ₜ[K] v₂ s) := by
    intro v₁ v₂
    show (MME.interchange (tprod K v₁)) (tprod K v₂) = _
    unfold MME.interchange; rw [PiTensorProduct.lift.tprod]
    show (PiTensorProduct.lift (MME.interchangeInner v₁)) (tprod K v₂) = _
    rw [PiTensorProduct.lift.tprod]; rfl
  let eIdx : (∀ s, Fin (n₁ s) × Fin (n₂ s)) ≃ (∀ s, Fin (n₁ s * n₂ s)) :=
    Equiv.piCongrRight fun _ => finProdFinEquiv
  let eSplit : (∀ s, Fin (n₁ s)) × (∀ s, Fin (n₂ s)) ≃ (∀ s, Fin (n₁ s) × Fin (n₂ s)) :=
    (Equiv.arrowProdEquivProdArrow _ _ _).symm
  constructor
  · refine ⟨fwd, ?_⟩
    show PiTensorProduct.map fwd (coordTensor K (fun s => n₁ s * n₂ s) (kronCoord c₁ c₂)).t =
      MME.interchange (coordTensor K n₁ c₁).t (coordTensor K n₂ c₂).t
    change PiTensorProduct.map fwd
      (∑ idx : ∀ s, Fin (n₁ s * n₂ s), kronCoord c₁ c₂ idx • PiTensorProduct.tprod K _) =
      MME.interchange (∑ i₁, c₁ i₁ • PiTensorProduct.tprod K _) (∑ i₂, c₂ i₂ • PiTensorProduct.tprod K _)
    rw [map_sum, map_sum]
    simp only [LinearMap.sum_apply, map_sum, map_smul, LinearMap.smul_apply,
      PiTensorProduct.map_tprod, hfwd_single, hinter, Finset.smul_sum, smul_smul]
    rw [Finset.sum_comm (f := fun i₂ i₁ => _), ← Fintype.sum_prod_type',
      ← Equiv.sum_comp (eSplit.trans eIdx)]
    refine Finset.sum_congr rfl fun p _ => ?_
    simp [kronCoord, eSplit, eIdx, Equiv.arrowProdEquivProdArrow, mul_comm]
  · refine ⟨bwd, ?_⟩
    show PiTensorProduct.map bwd (MME.interchange (coordTensor K n₁ c₁).t (coordTensor K n₂ c₂).t) =
      (coordTensor K (fun s => n₁ s * n₂ s) (kronCoord c₁ c₂)).t
    change PiTensorProduct.map bwd
      (MME.interchange (∑ i₁, c₁ i₁ • PiTensorProduct.tprod K _) (∑ i₂, c₂ i₂ • PiTensorProduct.tprod K _)) =
      ∑ idx : ∀ s, Fin (n₁ s * n₂ s), kronCoord c₁ c₂ idx • PiTensorProduct.tprod K _
    rw [map_sum]
    simp only [LinearMap.sum_apply, map_sum, map_smul, LinearMap.smul_apply,
      hinter, PiTensorProduct.map_tprod, hbwd_single, Finset.smul_sum, smul_smul]
    rw [Finset.sum_comm, ← Fintype.sum_prod_type', ← Equiv.sum_comp (eSplit.trans eIdx)]
    refine Finset.sum_congr rfl fun p _ => ?_
    simp [kronCoord, eSplit, eIdx, Equiv.arrowProdEquivProdArrow, mul_comm]

private lemma coordTensor_add_iso {K : Type} [Field K] {d : ℕ} (h0d : 0 < d)
    {n₁ n₂ : Fin d → ℕ}
    (c₁ : (∀ s : Fin d, Fin (n₁ s)) → K) (c₂ : (∀ s : Fin d, Fin (n₂ s)) → K) :
    MME.TensorObj.Isomorphic
      (MME.TensorObj.add (coordTensor K n₁ c₁) (coordTensor K n₂ c₂))
      (coordTensor K (fun s => n₁ s + n₂ s) (addCoord c₁ c₂)) := by
  let fwd : ∀ s : Fin d,
      finSpace K (fun s => n₁ s + n₂ s) s →ₗ[K] (finSpace K n₁ s × finSpace K n₂ s) := fun s =>
    { toFun := fun v => (fun i => v ⟨i.1, Nat.lt_add_right _ i.2⟩,
                         fun j => v ⟨n₁ s + j.1, Nat.add_lt_add_left j.2 _⟩)
      map_add' := fun u v => by ext <;> rfl
      map_smul' := fun a v => by ext <;> rfl }
  let bwd : ∀ s : Fin d,
      (finSpace K n₁ s × finSpace K n₂ s) →ₗ[K] finSpace K (fun s => n₁ s + n₂ s) s := fun s =>
    { toFun := fun p k =>
        if h : k.1 < n₁ s then p.1 ⟨k.1, h⟩
        else p.2 ⟨k.1 - n₁ s, by have hk : k.1 < n₁ s + n₂ s := k.2; omega⟩
      map_add' := fun p q => by ext k; dsimp; split_ifs <;> rfl
      map_smul' := fun a p => by ext k; dsimp; split_ifs <;> rfl }
  have hbwd_eq : PiTensorProduct.map bwd (MME.TensorObj.add (coordTensor K n₁ c₁) (coordTensor K n₂ c₂)).t =
      (coordTensor K (fun s => n₁ s + n₂ s) (addCoord c₁ c₂)).t := by
    apply coordTensor_ext_t; intro idx
    rw [tprod_basis_coord]
    let t1 : PiTensorProduct K (fun s => finSpace K n₁ s × finSpace K n₂ s) :=
      PiTensorProduct.map (fun s => LinearMap.inl K (finSpace K n₁ s) (finSpace K n₂ s)) (coordTensor K n₁ c₁).t
    let t2 : PiTensorProduct K (fun s => finSpace K n₁ s × finSpace K n₂ s) :=
      PiTensorProduct.map (fun s => LinearMap.inr K (finSpace K n₁ s) (finSpace K n₂ s)) (coordTensor K n₂ c₂).t
    change (constantBaseRingEquiv (Fin d) K)
      (PiTensorProduct.map (fun s => LinearMap.proj (idx s))
        (PiTensorProduct.map bwd (t1 + t2))) = addCoord c₁ c₂ idx
    rw [map_add, map_add, map_add]
    have hL1 : (constantBaseRingEquiv (Fin d) K)
        (PiTensorProduct.map (fun s => LinearMap.proj (idx s)) (PiTensorProduct.map bwd t1)) =
        if h1 : ∀ s, (idx s).1 < n₁ s then c₁ (fun s => ⟨(idx s).1, h1 s⟩) else 0 := by
      change (constantBaseRingEquiv (Fin d) K)
        (PiTensorProduct.map (fun s => LinearMap.proj (idx s))
          (PiTensorProduct.map bwd (PiTensorProduct.map (fun s => LinearMap.inl K _ _)
            (∑ j, c₁ j • tprod K (fun s => Pi.single (j s) (1 : K)))))) = _
      rw [map_sum, map_sum, map_sum, map_sum]
      by_cases h1 : ∀ s, (idx s).1 < n₁ s
      · rw [dif_pos h1, Finset.sum_eq_single (fun s => ⟨(idx s).1, h1 s⟩)]
        · simp only [map_smul, PiTensorProduct.map_tprod, constantBaseRingEquiv_tprod,
            LinearMap.proj_apply, smul_eq_mul, bwd, LinearMap.coe_mk, AddHom.coe_mk,
            LinearMap.inl_apply, dif_pos (h1 _), Pi.single_eq_same, Finset.prod_const_one, mul_one]
        · intro j _ hj
          have hex : ∃ s, j s ≠ ⟨(idx s).1, h1 s⟩ := by
            by_contra hall; push Not at hall; exact hj (funext hall)
          obtain ⟨s₀, hs₀⟩ := hex
          simp only [map_smul, PiTensorProduct.map_tprod, constantBaseRingEquiv_tprod,
            LinearMap.proj_apply, smul_eq_mul, bwd, LinearMap.coe_mk, AddHom.coe_mk,
            LinearMap.inl_apply]
          rw [Finset.prod_eq_zero (Finset.mem_univ s₀) (by simp [h1 s₀, Pi.single_eq_of_ne (Ne.symm hs₀)]),
            mul_zero]
        · intro h; exact absurd (Finset.mem_univ _) h
      · rw [dif_neg h1]
        push Not at h1; obtain ⟨s₀, hs₀⟩ := h1
        refine Finset.sum_eq_zero fun j _ => ?_
        simp only [map_smul, PiTensorProduct.map_tprod, constantBaseRingEquiv_tprod,
          LinearMap.proj_apply, smul_eq_mul, bwd, LinearMap.coe_mk, AddHom.coe_mk,
          LinearMap.inl_apply]
        have hlt : ¬ (idx s₀).1 < n₁ s₀ := not_lt.mpr hs₀
        rw [Finset.prod_eq_zero (Finset.mem_univ s₀) (by simp [hlt]), mul_zero]
    have hL2 : (constantBaseRingEquiv (Fin d) K)
        (PiTensorProduct.map (fun s => LinearMap.proj (idx s)) (PiTensorProduct.map bwd t2)) =
        if h2 : ∀ s, n₁ s ≤ (idx s).1 then
          c₂ (fun s => ⟨(idx s).1 - n₁ s, by have := (idx s).2; have := h2 s; omega⟩) else 0 := by
      change (constantBaseRingEquiv (Fin d) K)
        (PiTensorProduct.map (fun s => LinearMap.proj (idx s))
          (PiTensorProduct.map bwd (PiTensorProduct.map (fun s => LinearMap.inr K _ _)
            (∑ j, c₂ j • tprod K (fun s => Pi.single (j s) (1 : K)))))) = _
      rw [map_sum, map_sum, map_sum, map_sum]
      by_cases h2 : ∀ s, n₁ s ≤ (idx s).1
      · rw [dif_pos h2, Finset.sum_eq_single (fun s => ⟨(idx s).1 - n₁ s, by have := (idx s).2; have := h2 s; omega⟩)]
        · simp only [map_smul, PiTensorProduct.map_tprod, constantBaseRingEquiv_tprod,
            LinearMap.proj_apply, smul_eq_mul, bwd, LinearMap.coe_mk, AddHom.coe_mk,
            LinearMap.inr_apply]
          have : ∀ s, ¬ (idx s).1 < n₁ s := fun s => not_lt.mpr (h2 s)
          simp [this]
        · intro j _ hj
          have hex : ∃ s, j s ≠ ⟨(idx s).1 - n₁ s, by have := (idx s).2; have := h2 s; omega⟩ := by
            by_contra hall; push Not at hall; exact hj (funext hall)
          obtain ⟨s₀, hs₀⟩ := hex
          simp only [map_smul, PiTensorProduct.map_tprod, constantBaseRingEquiv_tprod,
            LinearMap.proj_apply, smul_eq_mul, bwd, LinearMap.coe_mk, AddHom.coe_mk,
            LinearMap.inr_apply]
          have hlt : ¬ (idx s₀).1 < n₁ s₀ := not_lt.mpr (h2 s₀)
          rw [Finset.prod_eq_zero (Finset.mem_univ s₀) (by simp [hlt, Pi.single_eq_of_ne (Ne.symm hs₀)]),
            mul_zero]
        · intro h; exact absurd (Finset.mem_univ _) h
      · rw [dif_neg h2]
        push Not at h2; obtain ⟨s₀, hs₀⟩ := h2
        refine Finset.sum_eq_zero fun j _ => ?_
        simp only [map_smul, PiTensorProduct.map_tprod, constantBaseRingEquiv_tprod,
          LinearMap.proj_apply, smul_eq_mul, bwd, LinearMap.coe_mk, AddHom.coe_mk,
          LinearMap.inr_apply]
        rw [Finset.prod_eq_zero (Finset.mem_univ s₀) (by simp [hs₀]), mul_zero]
    rw [hL1, hL2]
    dsimp only [addCoord]
    by_cases h1 : ∀ s, (idx s).1 < n₁ s
    · have h2 : ¬ ∀ s, n₁ s ≤ (idx s).1 := fun h2 =>
        absurd (h1 ⟨0, h0d⟩) (not_lt.mpr (h2 ⟨0, h0d⟩))
      simp [h1, h2]
    · by_cases h2 : ∀ s, n₁ s ≤ (idx s).1
      · simp [h1, h2]
      · simp [h1, h2]
  have hfwd_bwd : ∀ s, fwd s ∘ₗ bwd s = LinearMap.id := fun s => by
    apply LinearMap.ext; rintro ⟨p1, p2⟩
    refine Prod.ext (funext fun i => ?_) (funext fun j => ?_)
    · simp [fwd, bwd]
    · simp [fwd, bwd]
  constructor
  · refine ⟨fwd, ?_⟩
    let X := (MME.TensorObj.add (coordTensor K n₁ c₁) (coordTensor K n₂ c₂))
    change PiTensorProduct.map fwd (coordTensor K (fun s => n₁ s + n₂ s) (addCoord c₁ c₂)).t = X.t
    have hbwd' : PiTensorProduct.map bwd X.t =
        (coordTensor K (fun s => n₁ s + n₂ s) (addCoord c₁ c₂)).t := hbwd_eq
    rw [← hbwd']
    have hcomp := LinearMap.congr_fun (PiTensorProduct.map_comp fwd bwd).symm X.t
    have hid : (fun s => fwd s ∘ₗ bwd s) = fun s => LinearMap.id := funext hfwd_bwd
    exact hcomp.trans (by rw [hid, PiTensorProduct.map_id]; rfl)
  · exact ⟨bwd, hbwd_eq⟩

private lemma diagObj_eq_coordTensor {K : Type} [Field K] {d : ℕ} (h0d : 0 < d) (q : ℕ) :
    MME.TensorObj.Isomorphic (MME.TensorObj.diagObj K d q)
      (coordTensor K (fun _ => q) (diagCoord K d q)) := by
  let s₀ : Fin d := ⟨0, h0d⟩
  have ht_eq : (MME.TensorObj.diagObj K d q).t =
      (coordTensor K (fun _ => q) (diagCoord K d q)).t := by
    apply coordTensor_ext_t; intro idx
    rw [tprod_basis_coord]
    show (constantBaseRingEquiv (Fin d) K)
      (PiTensorProduct.map (fun s => LinearMap.proj (idx s))
        (∑ k : Fin q, tprod K (s := fun _ : Fin d => Fin q → K) (fun _ => Pi.single k (1 : K)))) = _
    rw [map_sum, map_sum]
    dsimp only [diagCoord]
    by_cases hall : ∀ s t : Fin d, idx s = idx t
    · rw [if_pos hall, Finset.sum_eq_single (idx s₀)]
      · simp only [PiTensorProduct.map_tprod, constantBaseRingEquiv_tprod, LinearMap.proj_apply]
        refine Finset.prod_eq_one fun s _ => ?_
        rw [hall s s₀, Pi.single_eq_same]
      · intro k _ hk
        simp only [PiTensorProduct.map_tprod, constantBaseRingEquiv_tprod, LinearMap.proj_apply]
        exact Finset.prod_eq_zero (Finset.mem_univ s₀) (by simp [Pi.single_eq_of_ne (Ne.symm hk)])
      · intro h; exact absurd (Finset.mem_univ _) h
    · rw [if_neg hall]
      refine Finset.sum_eq_zero fun k _ => ?_
      simp only [PiTensorProduct.map_tprod, constantBaseRingEquiv_tprod, LinearMap.proj_apply]
      have hex : ∃ s : Fin d, idx s ≠ k := by
        by_contra h; push Not at h; exact hall fun s t => (h s).trans (h t).symm
      obtain ⟨s, hs⟩ := hex
      exact Finset.prod_eq_zero (Finset.mem_univ s) (by simp [Pi.single_eq_of_ne hs])
  refine ⟨⟨fun _ => LinearMap.id, ?_⟩, ⟨fun _ => LinearMap.id, ?_⟩⟩
  · show PiTensorProduct.map (fun _ => LinearMap.id) _ = _; rw [PiTensorProduct.map_id]; exact ht_eq.symm
  · show PiTensorProduct.map (fun _ => LinearMap.id) _ = _; rw [PiTensorProduct.map_id]; exact ht_eq

private lemma oneObj_iso_coordTensor {K : Type} [Field K] {d : ℕ} (h0d : 0 < d) :
    MME.TensorObj.Isomorphic (MME.TensorObj.oneObj : MME.TensorObj K d)
      (coordTensor K (fun _ => 1) (fun _ => (1 : K))) := by
  have h1 : MME.TensorObj.Isomorphic (MME.TensorObj.oneObj : MME.TensorObj K d)
      (MME.TensorObj.diagObj K d 1) := by
    have : MME.TensorQ.toQ (MME.TensorObj.oneObj : MME.TensorObj K d) =
        MME.TensorQ.toQ (MME.TensorObj.diagObj K d 1) := by
      rw [← MME.TensorQ.toQ_one]; show (1 : MME.TensorQ K d) = ((1 : ℕ) : MME.TensorQ K d); simp
    exact MME.TensorQ.toQ_eq_iff.mp this
  refine MME.TensorObj.Isomorphic.trans h1 ?_
  have h2 := diagObj_eq_coordTensor (K := K) h0d 1
  have hdiag : diagCoord K d 1 = fun _ => (1 : K) := by
    funext idx; simp only [diagCoord]; rw [if_pos (fun s t => Subsingleton.elim _ _)]
  rwa [hdiag] at h2

private lemma kronPow_iso_kronPowCoord {K : Type} [Field K] {d : ℕ} (h0d : 0 < d)
    {n : Fin d → ℕ} (c : (∀ s : Fin d, Fin (n s)) → K) (m : ℕ) :
    MME.TensorObj.Isomorphic (kronPow (coordTensor K n c) m)
      (coordTensor K (fun s => n s ^ m) (kronPowCoord c m)) := by
  induction m with
  | zero => exact oneObj_iso_coordTensor h0d
  | succ m ih =>
    show MME.TensorObj.Isomorphic (MME.TensorObj.kron (kronPow (coordTensor K n c) m) (coordTensor K n c))
      (coordTensor K (fun s => n s ^ m * n s) (kronCoord (kronPowCoord c m) c))
    have hk : MME.TensorObj.Isomorphic
        (MME.TensorObj.kron (kronPow (coordTensor K n c) m) (coordTensor K n c))
        (MME.TensorObj.kron (coordTensor K (fun s => n s ^ m) (kronPowCoord c m)) (coordTensor K n c)) := by
      rw [← MME.TensorQ.toQ_eq_iff, ← MME.TensorQ.toQ_mul, ← MME.TensorQ.toQ_mul,
        MME.TensorQ.toQ_eq_iff.mpr ih]
    exact MME.TensorObj.Isomorphic.trans hk (coordTensor_kron_iso (kronPowCoord c m) c)

private lemma coordTensor_smul_iso {K : Type} [Field K] {d : ℕ} (h0d : 0 < d)
    {n : Fin d → ℕ} (a : K) (ha : a ≠ 0) (c : (∀ s, Fin (n s)) → K) :
    MME.TensorObj.Isomorphic (coordTensor K n (fun idx => a * c idx)) (coordTensor K n c) := by
  let s₀ : Fin d := ⟨0, h0d⟩
  have hfwd : CoordRestrictOver Set.univ (fun idx => a * c idx) c := by
    refine ⟨fun s i j => if i = j then (if s = s₀ then a else 1) else 0,
      fun _ _ _ => trivial, fun idx₁ => ?_⟩
    rw [Finset.sum_eq_single idx₁]
    · simp only [↓reduceIte, Finset.prod_ite_eq', Finset.mem_univ, mul_comm]
    · intro idx₂ _ hne
      have : ∃ s, idx₁ s ≠ idx₂ s := by by_contra h; push Not at h; exact hne (funext h).symm
      obtain ⟨s, hs⟩ := this
      rw [Finset.prod_eq_zero (Finset.mem_univ s) (by simp [hs]), mul_zero]
    · intro h; exact absurd (Finset.mem_univ _) h
  have hbwd : CoordRestrictOver Set.univ c (fun idx => a * c idx) := by
    refine ⟨fun s i j => if i = j then (if s = s₀ then a⁻¹ else 1) else 0,
      fun _ _ _ => trivial, fun idx₁ => ?_⟩
    rw [Finset.sum_eq_single idx₁]
    · simp only [↓reduceIte, Finset.prod_ite_eq', Finset.mem_univ]
      rw [mul_comm (a * c idx₁), ← mul_assoc, inv_mul_cancel₀ ha, one_mul]
    · intro idx₂ _ hne
      have : ∃ s, idx₁ s ≠ idx₂ s := by by_contra h; push Not at h; exact hne (funext h).symm
      obtain ⟨s, hs⟩ := this
      rw [Finset.prod_eq_zero (Finset.mem_univ s) (by simp [hs]), mul_zero]
    · intro h; exact absurd (Finset.mem_univ _) h
  exact ⟨(coordTensor_restrict_iff _ _).mpr hfwd, (coordTensor_restrict_iff _ _).mpr hbwd⟩

private lemma coordTensor_restrict_diag_prod {A : Type} [CommSemiring A] (S : Set A)
    (h0 : (0 : A) ∈ S) (h1 : (1 : A) ∈ S) {d : ℕ} (h0d : 0 < d) {n : Fin d → ℕ}
    (c : (∀ s, Fin (n s)) → A) (hcS : ∀ idx, c idx ∈ S) :
    CoordRestrictOver S c (diagCoord A d (∏ s : Fin d, n s)) := by
  let s₀ : Fin d := ⟨0, h0d⟩
  let e : (∀ s : Fin d, Fin (n s)) ≃ Fin (∏ s : Fin d, n s) :=
    (Fintype.equivFin (∀ s : Fin d, Fin (n s))).trans
      (finCongr (by simp [Fintype.card_pi]))
  refine ⟨fun s i j =>
      if (e.symm j) s = i then (if s = s₀ then c (e.symm j) else 1) else 0,
    fun s i j => by dsimp only; split_ifs; exact hcS _; exact h1; exact h0, fun idx₁ => ?_⟩
  rw [Finset.sum_eq_single (fun _ => e idx₁)]
  · simp [diagCoord]
  · intro idx₂ _ hne
    dsimp only [diagCoord]
    by_cases hall : ∀ s t : Fin d, idx₂ s = idx₂ t
    · rw [if_pos hall, one_mul]
      let q := idx₂ s₀
      have hq : e.symm q ≠ idx₁ := by
        intro heq
        apply hne; funext s
        rw [hall s s₀, ← heq, Equiv.apply_symm_apply]
      have hex : ∃ s, (e.symm q) s ≠ idx₁ s := by
        by_contra h; push Not at h; exact hq (funext h)
      obtain ⟨s, hs⟩ := hex
      exact Finset.prod_eq_zero (Finset.mem_univ s) (by rw [hall s s₀, if_neg hs])
    · rw [if_neg hall, zero_mul]
  · intro h; exact absurd (Finset.mem_univ _) h


section LaurentNorms

variable {E : Type} [Field E]
variable {d : ℕ} {hd : 1 < d} (H : ScalePrice E d hd)

private def phiE (n : Fin d → ℕ) (c : (∀ s, Fin (n s)) → E) : ℝ :=
  H.point
    (MME.TensorQ.toQ (coordTensor (E) n c))

private lemma phiE_nonneg (n : Fin d → ℕ) (c : (∀ s, Fin (n s)) → E) :
    0 ≤ phiE H n c :=
  H.point.nonneg _

private lemma phiE_eq_zero_of_zero {n : Fin d → ℕ} {c : (∀ s, Fin (n s)) → E}
    (hc : ∀ idx, c idx = 0) : phiE H n c = 0 := by
  have ht : (coordTensor (E) n c).t = 0 := by
    by_contra hne; obtain ⟨idx, hidx⟩ := (coordTensor_t_ne_zero_iff c).mp hne
    exact hidx (hc idx)
  have hq : MME.TensorQ.toQ (coordTensor (E) n c) = 0 := by
    apply Quotient.sound
    refine ⟨⟨fun _ => 0, ?_⟩, ⟨fun _ => 0, ?_⟩⟩
    · have hz : (MME.TensorObj.zeroObj : MME.TensorObj (E) d).t = 0 := rfl
      show PiTensorProduct.map (fun _ => 0) _ = _; rw [hz, ht, map_zero]
    · have hz : (MME.TensorObj.zeroObj : MME.TensorObj (E) d).t = 0 := rfl
      show PiTensorProduct.map (fun _ => 0) _ = _; rw [hz, ht, map_zero]
  rw [phiE, hq, map_zero]

private lemma one_le_phiE {n : Fin d → ℕ} {c : (∀ s, Fin (n s)) → E}
    (hc : ∃ idx, c idx ≠ 0) : 1 ≤ phiE H n c := by
  have ht : (coordTensor (E) n c).t ≠ 0 := (coordTensor_t_ne_zero_iff c).mpr hc
  have hne : MME.TensorQ.toQ (coordTensor (E) n c) ≠ 0 := by
    intro hq; obtain ⟨g, hg⟩ := (MME.TensorQ.toQ_eq_iff.mp hq).1
    have hz : (MME.TensorObj.zeroObj : MME.TensorObj (E) d).t = 0 := rfl
    rw [hz, map_zero] at hg; exact ht hg.symm
  rcases (MME.TensorQ.tensorStrassen (E) d hd).lower_archimedean _ with h | h
  · exact absurd h hne
  · have := H.point.monotone' h; rwa [map_one] at this

private lemma phiE_eq_exp_eval {n : Fin d → ℕ} {c : (∀ s, Fin (n s)) → E}
    (hc : ∃ idx, c idx ≠ 0) :
    phiE H n c = Real.exp (Price.eval (some H)
      (coordTensor (E) n c) / H.scale) := by
  have hpos : 0 < phiE H n c := lt_of_lt_of_le zero_lt_one (one_le_phiE H hc)
  show phiE H n c = Real.exp (H.scale * Real.log (phiE H n c) / H.scale)
  rw [mul_div_cancel_left₀ _ (ne_of_gt H.scale_pos), Real.exp_log hpos]

private lemma phiE_mono {n₁ n₂ : Fin d → ℕ}
    {c₁ : (∀ s, Fin (n₁ s)) → E} {c₂ : (∀ s, Fin (n₂ s)) → E}
    (hres : CoordRestrictOver Set.univ c₁ c₂) :
    phiE H n₁ c₁ ≤ phiE H n₂ c₂ :=
  H.point.monotone' ((MME.TensorQ.le_toQ _ _).mpr ((coordTensor_restrict_iff c₁ c₂).mpr hres))

private lemma phiE_kron {n₁ n₂ : Fin d → ℕ}
    (c₁ : (∀ s, Fin (n₁ s)) → E) (c₂ : (∀ s, Fin (n₂ s)) → E) :
    phiE H (fun s => n₁ s * n₂ s) (kronCoord c₁ c₂) = phiE H n₁ c₁ * phiE H n₂ c₂ := by
  have hq := MME.TensorQ.toQ_eq_iff.mpr (coordTensor_kron_iso c₁ c₂).symm
  rw [phiE, hq, ← MME.TensorQ.toQ_mul, map_mul]; rfl

private lemma phiE_add {n₁ n₂ : Fin d → ℕ}
    (c₁ : (∀ s, Fin (n₁ s)) → E) (c₂ : (∀ s, Fin (n₂ s)) → E) :
    phiE H (fun s => n₁ s + n₂ s) (addCoord c₁ c₂) = phiE H n₁ c₁ + phiE H n₂ c₂ := by
  have hq := MME.TensorQ.toQ_eq_iff.mpr (coordTensor_add_iso (by omega) c₁ c₂).symm
  rw [phiE, hq, ← MME.TensorQ.toQ_add, map_add]; rfl

private lemma phiE_add_le {n : Fin d → ℕ}
    (c₁ c₂ : (∀ s, Fin (n s)) → E) :
    phiE H n (fun idx => c₁ idx + c₂ idx) ≤ phiE H n c₁ + phiE H n c₂ := by
  rw [← phiE_add H c₁ c₂]
  apply phiE_mono H
  refine ⟨fun s i j =>
    if h1 : j.1 < n s then (if i.1 = j.1 then 1 else 0)
    else (if i.1 = j.1 - n s then 1 else 0),
    fun _ _ _ => trivial, fun idx₁ => ?_⟩
  let idxL : ∀ s, Fin (n s + n s) := fun s => ⟨(idx₁ s).1, Nat.lt_add_right _ (idx₁ s).2⟩
  let idxR : ∀ s, Fin (n s + n s) := fun s => ⟨n s + (idx₁ s).1, Nat.add_lt_add_left (idx₁ s).2 _⟩
  have hneLR : idxL ≠ idxR := by
    intro h
    have h0 := congrArg (fun f => (f ⟨0, by omega⟩).1) h
    dsimp only [idxL, idxR] at h0
    have := (idx₁ ⟨0, by omega⟩).2; omega
  rw [Finset.sum_eq_add idxL idxR hneLR]
  · have hL : addCoord c₁ c₂ idxL = c₁ idx₁ := by
      simp only [addCoord, idxL]
      rw [dif_pos (fun s => (idx₁ s).2)]
    have hR : addCoord c₁ c₂ idxR = c₂ idx₁ := by
      simp only [addCoord, idxR]
      have hnot : ¬ ∀ s, n s + (idx₁ s).1 < n s := fun h => by
        have := h ⟨0, by omega⟩; omega
      rw [dif_neg hnot, dif_pos (fun s => Nat.le_add_right _ _)]
      congr 1; funext s; apply Fin.ext; simp
    have hpL : (∏ s : Fin d, if h1 : (idxL s).1 < n s then
        (if (idx₁ s).1 = (idxL s).1 then (1 : E) else 0)
        else (if (idx₁ s).1 = (idxL s).1 - n s then 1 else 0)) = 1 :=
      Finset.prod_eq_one fun s _ => by simp [idxL, (idx₁ s).2]
    have hpR : (∏ s : Fin d, if h1 : (idxR s).1 < n s then
        (if (idx₁ s).1 = (idxR s).1 then (1 : E) else 0)
        else (if (idx₁ s).1 = (idxR s).1 - n s then 1 else 0)) = 1 :=
      Finset.prod_eq_one fun s _ => by
        have hnot : ¬ n s + (idx₁ s).1 < n s := by omega
        simp [idxR, hnot]
    rw [hL, hR, hpL, hpR, mul_one, mul_one]
  · intro idx₂ _ ⟨hL, hR⟩
    dsimp only [addCoord]
    by_cases h1 : ∀ s, (idx₂ s).1 < n s
    · rw [dif_pos h1]
      have hex : ∃ s, (idx₁ s).1 ≠ (idx₂ s).1 := by
        by_contra hall; push Not at hall; apply hL; funext s; apply Fin.ext; exact (hall s).symm
      obtain ⟨s, hs⟩ := hex
      rw [Finset.prod_eq_zero (Finset.mem_univ s) (by simp [h1 s, hs]), mul_zero]
    · by_cases h2 : ∀ s, n s ≤ (idx₂ s).1
      · rw [dif_neg h1, dif_pos h2]
        have hex : ∃ s, (idx₁ s).1 ≠ (idx₂ s).1 - n s := by
          by_contra hall; push Not at hall; apply hR; funext s; apply Fin.ext
          have := hall s; have := h2 s; dsimp [idxR]; omega
        obtain ⟨s, hs⟩ := hex
        have hnot : ¬ (idx₂ s).1 < n s := not_lt.mpr (h2 s)
        rw [Finset.prod_eq_zero (Finset.mem_univ s) (by simp [hnot, hs]), mul_zero]
      · rw [dif_neg h1, dif_neg h2, zero_mul]
  · intro h; exact absurd (Finset.mem_univ _) h
  · intro h; exact absurd (Finset.mem_univ _) h

private lemma phiE_sum_le {ι : Type*} (S : Finset ι) {n : Fin d → ℕ}
    (f : ι → (∀ s, Fin (n s)) → E) :
    phiE H n (fun idx => ∑ i ∈ S, f i idx) ≤ ∑ i ∈ S, phiE H n (f i) := by
  induction S using Finset.induction_on with
  | empty => simp [phiE_eq_zero_of_zero H (fun _ => rfl)]
  | insert a S ha ih =>
    simp_rw [Finset.sum_insert ha]
    exact le_trans (phiE_add_le H (f a) (fun idx => ∑ i ∈ S, f i idx))
      (add_le_add (le_refl _) ih)

private lemma phiE_smul_le (e : E) {n : Fin d → ℕ}
    (c : (∀ s, Fin (n s)) → E) :
    phiE H n (fun idx => e * c idx) ≤ phiE H n c := by
  by_cases he : e = 0
  · subst he
    have : phiE H n (fun idx => 0 * c idx) = 0 := phiE_eq_zero_of_zero H fun _ => zero_mul _
    rw [this]; exact phiE_nonneg H n c
  · have hq := MME.TensorQ.toQ_eq_iff.mpr (coordTensor_smul_iso (by omega) e he c)
    exact le_of_eq (congrArg H.point hq)


/-! ### Coordinate Kronecker associativity, commutativity, and `kronPowCoord` laws -/

private def EquivCoord {A : Type} {d : ℕ} {n₁ n₂ : Fin d → ℕ}
    (c₁ : (∀ s, Fin (n₁ s)) → A) (c₂ : (∀ s, Fin (n₂ s)) → A) : Prop :=
  ∃ e : ∀ s : Fin d, Fin (n₁ s) ≃ Fin (n₂ s), ∀ idx, c₁ idx = c₂ (fun s => e s (idx s))

private lemma equivCoord_refl {A : Type} {d : ℕ} {n : Fin d → ℕ} (c : (∀ s, Fin (n s)) → A) :
    EquivCoord c c := ⟨fun _ => Equiv.refl _, fun _ => rfl⟩

private lemma equivCoord_symm {A : Type} {d : ℕ} {n₁ n₂ : Fin d → ℕ}
    {c₁ : (∀ s, Fin (n₁ s)) → A} {c₂ : (∀ s, Fin (n₂ s)) → A}
    (h : EquivCoord c₁ c₂) : EquivCoord c₂ c₁ := by
  obtain ⟨e, he⟩ := h
  refine ⟨fun s => (e s).symm, fun idx => ?_⟩
  rw [he]; simp

private lemma equivCoord_trans {A : Type} {d : ℕ} {n₁ n₂ n₃ : Fin d → ℕ}
    {c₁ : (∀ s, Fin (n₁ s)) → A} {c₂ : (∀ s, Fin (n₂ s)) → A} {c₃ : (∀ s, Fin (n₃ s)) → A}
    (h12 : EquivCoord c₁ c₂) (h23 : EquivCoord c₂ c₃) : EquivCoord c₁ c₃ := by
  obtain ⟨e₁, he₁⟩ := h12; obtain ⟨e₂, he₂⟩ := h23
  exact ⟨fun s => (e₁ s).trans (e₂ s), fun idx => (he₁ idx).trans (he₂ _)⟩

private lemma equivCoord_kron {A : Type} [CommSemiring A] {d : ℕ} {n₁ n₂ m₁ m₂ : Fin d → ℕ}
    {c₁ : (∀ s, Fin (n₁ s)) → A} {c₂ : (∀ s, Fin (n₂ s)) → A}
    {d₁ : (∀ s, Fin (m₁ s)) → A} {d₂ : (∀ s, Fin (m₂ s)) → A}
    (hc : EquivCoord c₁ c₂) (hd : EquivCoord d₁ d₂) :
    EquivCoord (kronCoord c₁ d₁) (kronCoord c₂ d₂) := by
  obtain ⟨ec, hec⟩ := hc; obtain ⟨ed, hed⟩ := hd
  refine ⟨fun s => finProdFinEquiv.symm.trans ((Equiv.prodCongr (ec s) (ed s)).trans finProdFinEquiv),
    fun idx => ?_⟩
  simp [kronCoord, hec, hed]

private lemma equivCoord_kron_assoc {A : Type} [CommSemiring A] {d : ℕ} {n₁ n₂ n₃ : Fin d → ℕ}
    (c₁ : (∀ s, Fin (n₁ s)) → A) (c₂ : (∀ s, Fin (n₂ s)) → A) (c₃ : (∀ s, Fin (n₃ s)) → A) :
    EquivCoord (kronCoord (kronCoord c₁ c₂) c₃) (kronCoord c₁ (kronCoord c₂ c₃)) := by
  refine ⟨fun s =>
    finProdFinEquiv.symm.trans
      ((Equiv.prodCongr finProdFinEquiv.symm (Equiv.refl _)).trans
        ((Equiv.prodAssoc _ _ _).trans
          ((Equiv.prodCongr (Equiv.refl _) finProdFinEquiv).trans finProdFinEquiv))),
    fun idx => ?_⟩
  simp [kronCoord, mul_assoc]

private lemma equivCoord_kron_comm {A : Type} [CommSemiring A] {d : ℕ} {n₁ n₂ : Fin d → ℕ}
    (c₁ : (∀ s, Fin (n₁ s)) → A) (c₂ : (∀ s, Fin (n₂ s)) → A) :
    EquivCoord (kronCoord c₁ c₂) (kronCoord c₂ c₁) := by
  refine ⟨fun s => finProdFinEquiv.symm.trans ((Equiv.prodComm _ _).trans finProdFinEquiv),
    fun idx => ?_⟩
  simp [kronCoord, mul_comm]

private lemma equivCoord_kron_one_right {A : Type} [CommSemiring A] {d : ℕ} {n : Fin d → ℕ}
    (c : (∀ s, Fin (n s)) → A) :
    EquivCoord (kronCoord c (fun _ : ∀ _ : Fin d, Fin 1 => (1 : A))) c := by
  refine ⟨fun s => finProdFinEquiv.symm.trans
    { toFun := fun p => p.1
      invFun := fun i => (i, ⟨0, Nat.zero_lt_one⟩)
      left_inv := fun ⟨i, j⟩ => Prod.ext rfl (Subsingleton.elim _ _)
      right_inv := fun _ => rfl }, fun idx => ?_⟩
  simp [kronCoord]

private lemma equivCoord_kronPow_add {A : Type} [CommSemiring A] {d : ℕ} {n : Fin d → ℕ}
    (c : (∀ s, Fin (n s)) → A) (a b : ℕ) :
    EquivCoord (kronPowCoord c (a + b)) (kronCoord (kronPowCoord c a) (kronPowCoord c b)) := by
  induction b with
  | zero => exact equivCoord_symm (equivCoord_kron_one_right (kronPowCoord c a))
  | succ b ih =>
    show EquivCoord (kronCoord (kronPowCoord c (a + b)) c)
      (kronCoord (kronPowCoord c a) (kronCoord (kronPowCoord c b) c))
    exact equivCoord_trans (equivCoord_kron ih (equivCoord_refl c))
      (equivCoord_kron_assoc (kronPowCoord c a) (kronPowCoord c b) c)

private lemma equivCoord_kronPow_kron {A : Type} [CommSemiring A] {d : ℕ} {n₁ n₂ : Fin d → ℕ}
    (c₁ : (∀ s, Fin (n₁ s)) → A) (c₂ : (∀ s, Fin (n₂ s)) → A) (m : ℕ) :
    EquivCoord (kronPowCoord (kronCoord c₁ c₂) m)
      (kronCoord (kronPowCoord c₁ m) (kronPowCoord c₂ m)) := by
  induction m with
  | zero => exact equivCoord_symm (equivCoord_kron_one_right (fun _ => (1 : A)))
  | succ m ih =>
    show EquivCoord (kronCoord (kronPowCoord (kronCoord c₁ c₂) m) (kronCoord c₁ c₂))
      (kronCoord (kronCoord (kronPowCoord c₁ m) c₁) (kronCoord (kronPowCoord c₂ m) c₂))
    refine equivCoord_trans (equivCoord_kron ih (equivCoord_refl _)) ?_
    -- `(A ⊗ B) ⊗ (C ⊗ D) ≃ (A ⊗ C) ⊗ (B ⊗ D)`
    have h1 := equivCoord_kron_assoc (kronPowCoord c₁ m) (kronPowCoord c₂ m) (kronCoord c₁ c₂)
    have h2 := equivCoord_kron (equivCoord_refl (kronPowCoord c₁ m))
      (equivCoord_symm (equivCoord_kron_assoc (kronPowCoord c₂ m) c₁ c₂))
    have h3 := equivCoord_kron (equivCoord_refl (kronPowCoord c₁ m))
      (equivCoord_kron (equivCoord_kron_comm (kronPowCoord c₂ m) c₁) (equivCoord_refl c₂))
    have h4 := equivCoord_kron (equivCoord_refl (kronPowCoord c₁ m))
      (equivCoord_kron_assoc c₁ (kronPowCoord c₂ m) c₂)
    have h5 := equivCoord_symm (equivCoord_kron_assoc (kronPowCoord c₁ m) c₁ (kronCoord (kronPowCoord c₂ m) c₂))
    exact equivCoord_trans h1 (equivCoord_trans h2 (equivCoord_trans h3 (equivCoord_trans h4 h5)))

private lemma equivCoord_restrict {A : Type} [CommSemiring A] {S : Set A}
    (h0 : (0 : A) ∈ S) (h1 : (1 : A) ∈ S) {d : ℕ} {n₁ n₂ : Fin d → ℕ}
    {c₁ : (∀ s, Fin (n₁ s)) → A} {c₂ : (∀ s, Fin (n₂ s)) → A}
    (h : EquivCoord c₁ c₂) : CoordRestrictOver S c₁ c₂ := by
  obtain ⟨e, he⟩ := h
  have hfun : c₁ = fun idx => c₂ (fun s => e s (idx s)) := funext he
  rw [hfun]
  exact coordRestrictOver_of_equiv h0 h1 e c₂

private lemma equivCoord_map {A B : Type} {d : ℕ} {n₁ n₂ : Fin d → ℕ}
    (f : A → B) {c₁ : (∀ s, Fin (n₁ s)) → A} {c₂ : (∀ s, Fin (n₂ s)) → A}
    (h : EquivCoord c₁ c₂) :
    EquivCoord (fun idx => f (c₁ idx)) (fun idx => f (c₂ idx)) := by
  obtain ⟨e, he⟩ := h
  exact ⟨e, fun idx => congrArg f (he idx)⟩

private def bigKronCoord {A : Type} [CommSemiring A] {d : ℕ} {dims : Fin d → ℕ} :
    {m : ℕ} → (Fin m → ((∀ s, Fin (dims s)) → A)) → ((∀ s, Fin (dims s ^ m)) → A)
  | 0, _ => fun _ => 1
  | m + 1, B => kronCoord (bigKronCoord (fun i => B i.castSucc)) (B (Fin.last m))


/-! ### `N_P b` and `pPoly b` on `Polynomial (E)` -/

private def degBound {n : Fin d → ℕ} (c : (∀ s, Fin (n s)) → Polynomial (E)) : ℕ :=
  Finset.univ.sup fun idx => (c idx).natDegree

private def normP (b : ℝ) (n : Fin d → ℕ)
    (c : (∀ s, Fin (n s)) → Polynomial (E)) : ℝ :=
  ∑ i ∈ Finset.range (degBound c + 1),
    Real.exp (-b * (i : ℝ) / H.scale) * phiE H n (fun idx => (c idx).coeff i)

private lemma normP_eq_sum_of_ge (b : ℝ) {n : Fin d → ℕ}
    (c : (∀ s, Fin (n s)) → Polynomial (E)) (N : ℕ) (hN : degBound c ≤ N) :
    normP H b n c = ∑ i ∈ Finset.range (N + 1),
      Real.exp (-b * (i : ℝ) / H.scale) * phiE H n (fun idx => (c idx).coeff i) := by
  rw [normP]
  refine Finset.sum_subset (Finset.range_mono (Nat.succ_le_succ hN)) fun i _ hi => ?_
  have hlt : degBound c < i := by
    rw [Finset.mem_range] at hi; omega
  have hzero : ∀ idx, (c idx).coeff i = 0 := fun idx =>
    Polynomial.coeff_eq_zero_of_natDegree_lt
      (lt_of_le_of_lt (Finset.le_sup (f := fun idx => (c idx).natDegree) (Finset.mem_univ idx)) hlt)
  rw [phiE_eq_zero_of_zero H hzero, mul_zero]

private lemma normP_nonneg (b : ℝ) (n : Fin d → ℕ)
    (c : (∀ s, Fin (n s)) → Polynomial (E)) :
    0 ≤ normP H b n c :=
  Finset.sum_nonneg fun _ _ => mul_nonneg (le_of_lt (Real.exp_pos _)) (phiE_nonneg H _ _)

private lemma normP_equiv (b : ℝ) {n₁ n₂ : Fin d → ℕ}
    {c₁ : (∀ s, Fin (n₁ s)) → Polynomial (E)}
    {c₂ : (∀ s, Fin (n₂ s)) → Polynomial (E)}
    (h : EquivCoord c₁ c₂) : normP H b n₁ c₁ = normP H b n₂ c₂ := by
  let N := max (degBound c₁) (degBound c₂)
  rw [normP_eq_sum_of_ge H b c₁ N (le_max_left _ _),
    normP_eq_sum_of_ge H b c₂ N (le_max_right _ _)]
  refine Finset.sum_congr rfl fun i _ => ?_
  congr 1
  have h1 := equivCoord_map (fun p : Polynomial (E) => p.coeff i) h
  exact le_antisymm
    (phiE_mono H (equivCoord_restrict (S := Set.univ) trivial trivial h1))
    (phiE_mono H (equivCoord_restrict (S := Set.univ) trivial trivial (equivCoord_symm h1)))

private lemma normP_kron (b : ℝ) {n₁ n₂ : Fin d → ℕ}
    (c₁ : (∀ s, Fin (n₁ s)) → Polynomial (E))
    (c₂ : (∀ s, Fin (n₂ s)) → Polynomial (E)) :
    normP H b (fun s => n₁ s * n₂ s) (kronCoord c₁ c₂) ≤ normP H b n₁ c₁ * normP H b n₂ c₂ := by
  let D₁ := degBound c₁
  let D₂ := degBound c₂
  have hdeg : degBound (kronCoord c₁ c₂) ≤ D₁ + D₂ := by
    refine Finset.sup_le fun idx _ => ?_
    exact le_trans (Polynomial.natDegree_mul_le)
      (add_le_add (Finset.le_sup (f := fun i => (c₁ i).natDegree) (Finset.mem_univ _))
        (Finset.le_sup (f := fun i => (c₂ i).natDegree) (Finset.mem_univ _)))
  rw [normP_eq_sum_of_ge H b (kronCoord c₁ c₂) (D₁ + D₂) hdeg]
  have hcoeff : ∀ k : ℕ,
      (fun idx => (kronCoord c₁ c₂ idx).coeff k) =
      (fun idx => ∑ p ∈ (Finset.range (D₁ + 1) ×ˢ Finset.range (D₂ + 1)).filter (fun p => p.1 + p.2 = k),
        kronCoord (fun i₁ => (c₁ i₁).coeff p.1) (fun i₂ => (c₂ i₂).coeff p.2) idx) := by
    intro k; funext idx
    rw [kronCoord, Polynomial.coeff_mul]
    let f : ℕ × ℕ → E := fun p =>
      (c₁ (fun s => (finProdFinEquiv.symm (idx s)).1)).coeff p.1 *
      (c₂ (fun s => (finProdFinEquiv.symm (idx s)).2)).coeff p.2
    show ∑ p ∈ Finset.antidiagonal k, f p =
      ∑ p ∈ (Finset.range (D₁ + 1) ×ˢ Finset.range (D₂ + 1)).filter (fun p => p.1 + p.2 = k), f p
    refine Finset.sum_bij_ne_zero (fun p _ _ => p) ?_ ?_ ?_ ?_
    · intro p hp hf
      have h1 : p.1 ≤ D₁ := by
        by_contra hlt; push Not at hlt
        have h0 : (c₁ (fun s => (finProdFinEquiv.symm (idx s)).1)).coeff p.1 = 0 :=
          Polynomial.coeff_eq_zero_of_natDegree_lt
            (lt_of_le_of_lt (Finset.le_sup (f := fun i => (c₁ i).natDegree) (Finset.mem_univ _)) hlt)
        dsimp only [f] at hf; rw [h0, zero_mul] at hf; exact hf rfl
      have h2 : p.2 ≤ D₂ := by
        by_contra hlt; push Not at hlt
        have h0 : (c₂ (fun s => (finProdFinEquiv.symm (idx s)).2)).coeff p.2 = 0 :=
          Polynomial.coeff_eq_zero_of_natDegree_lt
            (lt_of_le_of_lt (Finset.le_sup (f := fun i => (c₂ i).natDegree) (Finset.mem_univ _)) hlt)
        dsimp only [f] at hf; rw [h0, mul_zero] at hf; exact hf rfl
      exact Finset.mem_filter.mpr ⟨Finset.mem_product.mpr
        ⟨Finset.mem_range.mpr (Nat.lt_succ_of_le h1), Finset.mem_range.mpr (Nat.lt_succ_of_le h2)⟩,
        Finset.mem_antidiagonal.mp hp⟩
    · intro _ _ _ _ _ _ h; exact h
    · intro p hp hf
      exact ⟨p, Finset.mem_antidiagonal.mpr (Finset.mem_filter.mp hp).2, hf, rfl⟩
    · intro _ _ _; rfl
  calc ∑ k ∈ Finset.range (D₁ + D₂ + 1),
        Real.exp (-b * (k : ℝ) / H.scale) * phiE H _ (fun idx => (kronCoord c₁ c₂ idx).coeff k)
      ≤ ∑ k ∈ Finset.range (D₁ + D₂ + 1), Real.exp (-b * (k : ℝ) / H.scale) *
          ∑ p ∈ (Finset.range (D₁ + 1) ×ˢ Finset.range (D₂ + 1)).filter (fun p => p.1 + p.2 = k),
            phiE H _ (kronCoord (fun i₁ => (c₁ i₁).coeff p.1) (fun i₂ => (c₂ i₂).coeff p.2)) := by
        refine Finset.sum_le_sum fun k _ => mul_le_mul_of_nonneg_left ?_ (le_of_lt (Real.exp_pos _))
        rw [hcoeff k]; exact phiE_sum_le H _ _
    _ = ∑ k ∈ Finset.range (D₁ + D₂ + 1),
          ∑ p ∈ (Finset.range (D₁ + 1) ×ˢ Finset.range (D₂ + 1)).filter (fun p => p.1 + p.2 = k),
            (Real.exp (-b * (p.1 : ℝ) / H.scale) * phiE H n₁ (fun i₁ => (c₁ i₁).coeff p.1)) *
            (Real.exp (-b * (p.2 : ℝ) / H.scale) * phiE H n₂ (fun i₂ => (c₂ i₂).coeff p.2)) := by
        refine Finset.sum_congr rfl fun k _ => ?_
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun p hp => ?_
        have hpk : p.1 + p.2 = k := (Finset.mem_filter.mp hp).2
        rw [phiE_kron H, ← hpk]
        have hexp : Real.exp (-b * ((p.1 + p.2 : ℕ) : ℝ) / H.scale) =
            Real.exp (-b * (p.1 : ℝ) / H.scale) * Real.exp (-b * (p.2 : ℝ) / H.scale) := by
          rw [Nat.cast_add, ← Real.exp_add]; congr 1; ring
        rw [hexp]; ring
    _ = ∑ p ∈ Finset.range (D₁ + 1) ×ˢ Finset.range (D₂ + 1),
          (Real.exp (-b * (p.1 : ℝ) / H.scale) * phiE H n₁ (fun i₁ => (c₁ i₁).coeff p.1)) *
          (Real.exp (-b * (p.2 : ℝ) / H.scale) * phiE H n₂ (fun i₂ => (c₂ i₂).coeff p.2)) := by
        refine Finset.sum_fiberwise_of_maps_to (fun p hp => ?_) _
        have hp1 := Finset.mem_range.mp (Finset.mem_product.mp hp).1
        have hp2 := Finset.mem_range.mp (Finset.mem_product.mp hp).2
        exact Finset.mem_range.mpr (by omega)
    _ = normP H b n₁ c₁ * normP H b n₂ c₂ := by
        dsimp only [D₁, D₂]
        rw [Finset.sum_product, normP, normP, Finset.sum_mul]
        refine Finset.sum_congr rfl fun i₁ _ => by dsimp only; exact (Finset.mul_sum _ _ _).symm

private lemma normP_kronPow_lower (b : ℝ) {n : Fin d → ℕ}
    {c : (∀ s, Fin (n s)) → Polynomial (E)} (hc : ∃ idx, c idx ≠ 0) :
    ∀ m : ℕ, 0 < m →
      Real.exp (-|b| * ((m : ℝ) * (degBound c : ℝ)) / H.scale) ≤
        normP H b (fun s => n s ^ m) (kronPowCoord c m) := by
  obtain ⟨idx₀, hidx₀⟩ := hc
  have hex_pow : ∀ m : ℕ, ∃ idx_m : ∀ s, Fin (n s ^ m), kronPowCoord c m idx_m = (c idx₀) ^ m := by
    intro m; induction m with
    | zero => exact ⟨fun _ => ⟨0, Nat.zero_lt_one⟩, rfl⟩
    | succ m ih =>
      obtain ⟨idx_m, hidx_m⟩ := ih
      refine ⟨fun s => finProdFinEquiv (idx_m s, idx₀ s), ?_⟩
      change kronCoord (kronPowCoord c m) c _ = _
      simp [kronCoord, hidx_m, pow_succ]
  intro m _
  obtain ⟨idx_m, hidx_m⟩ := hex_pow m
  have hpow_ne : (c idx₀) ^ m ≠ 0 := pow_ne_zero m hidx₀
  let k := ((c idx₀) ^ m).natDegree
  have hk_ne : ((c idx₀) ^ m).coeff k ≠ 0 := Polynomial.leadingCoeff_ne_zero.mpr hpow_ne
  have hk_le : k ≤ degBound (kronPowCoord c m) := by
    have : k = (kronPowCoord c m idx_m).natDegree := by rw [hidx_m]
    rw [this]; exact Finset.le_sup (f := fun i => (kronPowCoord c m i).natDegree) (Finset.mem_univ idx_m)
  have hk_le_md : k ≤ m * degBound c := by
    calc k = ((c idx₀) ^ m).natDegree := rfl
      _ ≤ m * (c idx₀).natDegree := Polynomial.natDegree_pow_le
      _ ≤ m * degBound c := Nat.mul_le_mul_left m (Finset.le_sup (f := fun i => (c i).natDegree) (Finset.mem_univ idx₀))
  have h1 : 1 ≤ phiE H _ (fun idx => (kronPowCoord c m idx).coeff k) :=
    one_le_phiE H ⟨idx_m, by rw [hidx_m]; exact hk_ne⟩
  have hmem : k ∈ Finset.range (degBound (kronPowCoord c m) + 1) :=
    Finset.mem_range.mpr (Nat.lt_succ_of_le hk_le)
  have hterm := Finset.single_le_sum (f := fun i : ℕ =>
    Real.exp (-b * (i : ℝ) / H.scale) * phiE H _ (fun idx => (kronPowCoord c m idx).coeff i))
    (fun _ _ => mul_nonneg (le_of_lt (Real.exp_pos _)) (phiE_nonneg H _ _)) hmem
  refine le_trans ?_ hterm
  refine le_trans ?_ (le_mul_of_one_le_right (le_of_lt (Real.exp_pos _)) h1)
  apply Real.exp_le_exp.mpr
  refine div_le_div_of_nonneg_right ?_ (le_of_lt H.scale_pos)
  have hk_r : (k : ℝ) ≤ (m : ℝ) * (degBound c : ℝ) := by exact_mod_cast hk_le_md
  have hb_le : -|b| ≤ -b := neg_le_neg (le_abs_self b)
  nlinarith [abs_nonneg b, Nat.cast_nonneg (α := ℝ) k]

private lemma normP_kronPow_pos (b : ℝ) {n : Fin d → ℕ}
    {c : (∀ s, Fin (n s)) → Polynomial (E)} (hc : ∃ idx, c idx ≠ 0) (m : ℕ) :
    0 < normP H b (fun s => n s ^ m) (kronPowCoord c m) := by
  by_cases hm : m = 0
  · subst hm
    have h0 : kronPowCoord c 0 = fun _ => (1 : Polynomial (E)) := rfl
    rw [h0]
    have hmem : 0 ∈ Finset.range (degBound (fun _ : ∀ s : Fin d, Fin (n s ^ 0) => (1 : Polynomial (E))) + 1) :=
      Finset.mem_range.mpr (Nat.zero_lt_succ _)
    have h1 : 1 ≤ phiE H _ (fun _ : ∀ s : Fin d, Fin (n s ^ 0) => (1 : Polynomial (E)).coeff 0) :=
      one_le_phiE H ⟨fun _ => ⟨0, Nat.zero_lt_one⟩, by simp⟩
    have hle := Finset.single_le_sum (f := fun i : ℕ =>
      Real.exp (-b * (i : ℝ) / H.scale) * phiE H _ (fun _ : ∀ s : Fin d, Fin (n s ^ 0) => (1 : Polynomial (E)).coeff i))
      (fun _ _ => mul_nonneg (le_of_lt (Real.exp_pos _)) (phiE_nonneg H _ _)) hmem
    exact lt_of_lt_of_le (mul_pos (Real.exp_pos _) (lt_of_lt_of_le zero_lt_one h1)) hle
  · exact lt_of_lt_of_le (Real.exp_pos _) (normP_kronPow_lower H b hc m (Nat.pos_of_ne_zero hm))

private lemma logNormP_subadditive (b : ℝ) {n : Fin d → ℕ}
    {c : (∀ s, Fin (n s)) → Polynomial (E)} (hc : ∃ idx, c idx ≠ 0) :
    Subadditive (fun m : ℕ => H.scale * Real.log (normP H b (fun s => n s ^ m) (kronPowCoord c m))) := by
  intro x y
  rw [← mul_add, ← Real.log_mul (ne_of_gt (normP_kronPow_pos H b hc x)) (ne_of_gt (normP_kronPow_pos H b hc y))]
  refine mul_le_mul_of_nonneg_left (Real.log_le_log (normP_kronPow_pos H b hc (x + y)) ?_) (le_of_lt H.scale_pos)
  rw [normP_equiv H b (equivCoord_kronPow_add c x y)]
  exact normP_kron H b _ _

private lemma logNormP_bddBelow (b : ℝ) {n : Fin d → ℕ}
    {c : (∀ s, Fin (n s)) → Polynomial (E)} (hc : ∃ idx, c idx ≠ 0) :
    BddBelow (Set.range fun m : ℕ =>
      (H.scale * Real.log (normP H b (fun s => n s ^ m) (kronPowCoord c m))) / (m : ℝ)) := by
  refine ⟨min 0 (-|b| * (degBound c : ℝ)), ?_⟩
  rintro _ ⟨m, rfl⟩
  by_cases hm : m = 0
  · subst hm; simp
  · have hm_pos : (0 : ℝ) < m := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hm)
    have hlog := Real.log_le_log (Real.exp_pos _) (normP_kronPow_lower H b hc m (Nat.pos_of_ne_zero hm))
    rw [Real.log_exp] at hlog
    have hmul := mul_le_mul_of_nonneg_left hlog (le_of_lt H.scale_pos)
    rw [mul_div_cancel₀ _ (ne_of_gt H.scale_pos)] at hmul
    have hdiv : -|b| * (degBound c : ℝ) ≤
        (H.scale * Real.log (normP H b (fun s => n s ^ m) (kronPowCoord c m))) / (m : ℝ) := by
      rw [le_div_iff₀ hm_pos]; linarith
    exact le_trans (min_le_right _ _) hdiv

private def pPoly (b : ℝ) (n : Fin d → ℕ)
    (c : (∀ s, Fin (n s)) → Polynomial (E)) : ℝ :=
  if hc : ∃ idx, c idx ≠ 0 then (logNormP_subadditive H b hc).lim else 0

private lemma tendsto_pPoly (b : ℝ) {n : Fin d → ℕ}
    {c : (∀ s, Fin (n s)) → Polynomial (E)} (hc : ∃ idx, c idx ≠ 0) :
    Tendsto (fun m : ℕ =>
      (H.scale * Real.log (normP H b (fun s => n s ^ m) (kronPowCoord c m))) / (m : ℝ))
      atTop (𝓝 (pPoly H b n c)) := by
  simp only [pPoly, dif_pos hc]
  exact (logNormP_subadditive H b hc).tendsto_lim (logNormP_bddBelow H b hc)


/-- `pPoly` is convex and Lipschitz (hence continuous) in `b > 0`. -/
private lemma pPoly_lipschitz {n : Fin d → ℕ}
    {c : (∀ s, Fin (n s)) → Polynomial (E)} (hc : ∃ idx, c idx ≠ 0)
    {b₁ b₂ : ℝ} (hb : b₁ ≤ b₂) :
    pPoly H b₁ n c - (b₂ - b₁) * (degBound c : ℝ) ≤ pPoly H b₂ n c ∧
      pPoly H b₂ n c ≤ pPoly H b₁ n c := by
  have hpow_deg : ∀ m : ℕ, degBound (kronPowCoord c m) ≤ m * degBound c := fun m => by
    induction m with
    | zero =>
      refine Finset.sup_le fun idx _ => ?_
      have h1 : kronPowCoord c 0 idx = (1 : Polynomial (E)) := rfl
      rw [h1]; simp
    | succ m ih =>
      refine Finset.sup_le fun idx _ => ?_
      change (kronCoord (kronPowCoord c m) c idx).natDegree ≤ (m + 1) * degBound c
      dsimp only [kronCoord]
      calc ((kronPowCoord c m _ * c _).natDegree)
          ≤ (kronPowCoord c m _).natDegree + (c _).natDegree := Polynomial.natDegree_mul_le
        _ ≤ m * degBound c + degBound c := add_le_add
            (le_trans (Finset.le_sup (f := fun i => (kronPowCoord c m i).natDegree) (Finset.mem_univ _)) ih)
            (Finset.le_sup (f := fun i => (c i).natDegree) (Finset.mem_univ _))
        _ = (m + 1) * degBound c := by ring
  constructor
  · refine le_of_tendsto_of_tendsto ((tendsto_pPoly H b₁ hc).sub_const _) (tendsto_pPoly H b₂ hc)
      (eventually_atTop.mpr ⟨1, fun m hm => ?_⟩)
    dsimp only
    have hm_pos : (0 : ℝ) < m := Nat.cast_pos.mpr hm
    have hnorm : Real.exp (-(b₂ - b₁) * ((m : ℝ) * (degBound c : ℝ)) / H.scale) *
        normP H b₁ _ (kronPowCoord c m) ≤ normP H b₂ _ (kronPowCoord c m) := by
      rw [normP, normP, Finset.mul_sum]
      refine Finset.sum_le_sum fun i hi => ?_
      rw [← mul_assoc, ← Real.exp_add]
      refine mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr ?_) (phiE_nonneg H _ _)
      rw [← add_div]
      refine div_le_div_of_nonneg_right ?_ (le_of_lt H.scale_pos)
      have hi_le : (i : ℝ) ≤ (m : ℝ) * (degBound c : ℝ) := by
        have h1 : i ≤ degBound (kronPowCoord c m) := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
        exact_mod_cast le_trans h1 (hpow_deg m)
      nlinarith
    have hlog := Real.log_le_log (mul_pos (Real.exp_pos _) (normP_kronPow_pos H b₁ hc m)) hnorm
    rw [Real.log_mul (ne_of_gt (Real.exp_pos _)) (ne_of_gt (normP_kronPow_pos H b₁ hc m)),
      Real.log_exp] at hlog
    have hmul := mul_le_mul_of_nonneg_left hlog (le_of_lt H.scale_pos)
    rw [mul_add, mul_div_cancel₀ _ (ne_of_gt H.scale_pos)] at hmul
    have hdiv := div_le_div_of_nonneg_right hmul (le_of_lt hm_pos)
    rw [add_div] at hdiv
    have hsimp : -(b₂ - b₁) * ((m : ℝ) * (degBound c : ℝ)) / (m : ℝ) = -(b₂ - b₁) * (degBound c : ℝ) := by
      field_simp [ne_of_gt hm_pos]
    linarith
  · refine le_of_tendsto_of_tendsto (tendsto_pPoly H b₂ hc) (tendsto_pPoly H b₁ hc)
      (eventually_atTop.mpr ⟨1, fun m hm => ?_⟩)
    have hm_pos : (0 : ℝ) < m := Nat.cast_pos.mpr hm
    have hnorm : normP H b₂ _ (kronPowCoord c m) ≤ normP H b₁ _ (kronPowCoord c m) := by
      rw [normP, normP]
      refine Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr ?_) (phiE_nonneg H _ _)
      refine div_le_div_of_nonneg_right ?_ (le_of_lt H.scale_pos)
      nlinarith [Nat.cast_nonneg (α := ℝ) i]
    exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left
      (Real.log_le_log (normP_kronPow_pos H b₂ hc m) hnorm) (le_of_lt H.scale_pos)) (le_of_lt hm_pos)

private lemma pPoly_continuous {n : Fin d → ℕ}
    {c : (∀ s, Fin (n s)) → Polynomial (E)} (hc : ∃ idx, c idx ≠ 0) :
    Continuous (fun b : ℝ => pPoly H b n c) := by
  rw [Metric.continuous_iff]
  intro b ε hε
  refine ⟨ε / (degBound c + 1 : ℝ), div_pos hε (by positivity), fun b' hb' => ?_⟩
  rw [Real.dist_eq] at hb' ⊢
  rcases le_total b b' with hle | hle
  · obtain ⟨h1, h2⟩ := pPoly_lipschitz H hc hle
    rw [abs_of_nonpos (by linarith)]
    have h3 : b' - b < ε / (degBound c + 1 : ℝ) := by rwa [abs_of_nonneg (by linarith)] at hb'
    have h4 : (b' - b) * (degBound c : ℝ) ≤ (b' - b) * (degBound c + 1 : ℝ) := by nlinarith
    have h5 : (b' - b) * (degBound c + 1 : ℝ) < ε := (lt_div_iff₀ (by positivity)).mp h3
    linarith
  · obtain ⟨h1, h2⟩ := pPoly_lipschitz H hc hle
    rw [abs_of_nonneg (by linarith)]
    have h3 : b - b' < ε / (degBound c + 1 : ℝ) := by
      rw [abs_of_nonpos (by linarith)] at hb'; linarith
    have h4 : (b - b') * (degBound c : ℝ) ≤ (b - b') * (degBound c + 1 : ℝ) := by nlinarith
    have h5 : (b - b') * (degBound c + 1 : ℝ) < ε := (lt_div_iff₀ (by positivity)).mp h3
    linarith

private lemma pPoly_convexOn {n : Fin d → ℕ}
    {c : (∀ s, Fin (n s)) → Polynomial (E)} (hc : ∃ idx, c idx ≠ 0) :
    ConvexOn ℝ Set.univ (fun b : ℝ => pPoly H b n c) := by
  refine ⟨convex_univ, fun b₁ _ b₂ _ t₁ t₂ ht₁ ht₂ hsum => ?_⟩
  -- For each `m ≥ 1`, `max_i (H_E([x^i] c^{⊗ m}) - b * i)` is convex in `b`;
  -- even simpler: prove via `normP` using Young/AM-GM? No, via the max formula!
  -- Actually even simpler: for each `i`, `exp(-(t₁ b₁ + t₂ b₂) i / D) = exp(-b₁ i / D)^t₁ * exp(-b₂ i / D)^t₂`,
  -- so by Hölder / weighted AM-GM (`u^t₁ * v^t₂ ≤ t₁ u + t₂ v` for `u, v ≥ 0`!):
  -- `normP (t₁ b₁ + t₂ b₂) A ≤ (normP b₁ A)^t₁ * (normP b₂ A)^t₂`!!
  have hholder : ∀ m : ℕ, 0 < m →
      H.scale * Real.log (normP H (t₁ * b₁ + t₂ * b₂) (fun s => n s ^ m) (kronPowCoord c m)) ≤
      t₁ * (H.scale * Real.log (normP H b₁ (fun s => n s ^ m) (kronPowCoord c m))) +
      t₂ * (H.scale * Real.log (normP H b₂ (fun s => n s ^ m) (kronPowCoord c m))) := by
    intro m _
    set N₁ := normP H b₁ (fun s => n s ^ m) (kronPowCoord c m)
    set N₂ := normP H b₂ (fun s => n s ^ m) (kronPowCoord c m)
    set N₁₂ := normP H (t₁ * b₁ + t₂ * b₂) (fun s => n s ^ m) (kronPowCoord c m)
    have hN₁ : 0 < N₁ := normP_kronPow_pos H b₁ hc m
    have hN₂ : 0 < N₂ := normP_kronPow_pos H b₂ hc m
    have hN₁₂ : 0 < N₁₂ := normP_kronPow_pos H (t₁ * b₁ + t₂ * b₂) hc m
    -- Weighted AM-GM: for each `i`, `exp(-b₁ i/D) φ_i / N₁` and `exp(-b₂ i/D) φ_i / N₂` sum to 1!
    have hratio : N₁₂ / (Real.exp (t₁ * Real.log N₁ + t₂ * Real.log N₂)) ≤ 1 := by
      rw [div_le_one (Real.exp_pos _)]
      have hterm : ∀ i ∈ Finset.range (degBound (kronPowCoord c m) + 1),
          Real.exp (-(t₁ * b₁ + t₂ * b₂) * (i : ℝ) / H.scale) *
            phiE H _ (fun idx => (kronPowCoord c m idx).coeff i) ≤
          Real.exp (t₁ * Real.log N₁ + t₂ * Real.log N₂) *
            (t₁ * (Real.exp (-b₁ * (i : ℝ) / H.scale) *
              phiE H _ (fun idx => (kronPowCoord c m idx).coeff i) / N₁) +
             t₂ * (Real.exp (-b₂ * (i : ℝ) / H.scale) *
              phiE H _ (fun idx => (kronPowCoord c m idx).coeff i) / N₂)) := by
        intro i _
        set φi := phiE H _ (fun idx => (kronPowCoord c m idx).coeff i)
        by_cases hφ : φi = 0
        · simp [hφ]
        · have hφ_pos : 0 < φi := lt_of_le_of_ne (phiE_nonneg H _ _) (Ne.symm hφ)
          set x₁ := -b₁ * (i : ℝ) / H.scale + Real.log φi - Real.log N₁
          set x₂ := -b₂ * (i : ℝ) / H.scale + Real.log φi - Real.log N₂
          have hconv_exp : Real.exp (t₁ * x₁ + t₂ * x₂) ≤ t₁ * Real.exp x₁ + t₂ * Real.exp x₂ := by
            set z := t₁ * x₁ + t₂ * x₂
            have h1 := Real.add_one_le_exp (x₁ - z)
            have h2 := Real.add_one_le_exp (x₂ - z)
            have hlin : t₁ * (x₁ - z + 1) + t₂ * (x₂ - z + 1) = 1 := by
              dsimp only [z]
              calc t₁ * (x₁ - (t₁ * x₁ + t₂ * x₂) + 1) + t₂ * (x₂ - (t₁ * x₁ + t₂ * x₂) + 1)
                  = (t₁ + t₂) * (1 - (t₁ * x₁ + t₂ * x₂)) + (t₁ * x₁ + t₂ * x₂) := by ring
                _ = 1 := by rw [hsum]; ring
            have hle : 1 ≤ t₁ * Real.exp (x₁ - z) + t₂ * Real.exp (x₂ - z) := by
              rw [← hlin]
              exact add_le_add (mul_le_mul_of_nonneg_left h1 ht₁) (mul_le_mul_of_nonneg_left h2 ht₂)
            have hmul := mul_le_mul_of_nonneg_right hle (le_of_lt (Real.exp_pos z))
            rw [one_mul, add_mul, mul_assoc, mul_assoc, ← Real.exp_add, ← Real.exp_add] at hmul
            simpa [sub_add_cancel] using hmul
          have hlhs : Real.exp (t₁ * x₁ + t₂ * x₂) =
              Real.exp (-(t₁ * b₁ + t₂ * b₂) * (i : ℝ) / H.scale) * φi /
                Real.exp (t₁ * Real.log N₁ + t₂ * Real.log N₂) := by
            rw [← Real.exp_log hφ_pos, ← Real.exp_add, ← Real.exp_sub]
            congr 1; dsimp only [x₁, x₂]
            calc t₁ * (-b₁ * ↑i / H.scale + Real.log φi - Real.log N₁) +
                 t₂ * (-b₂ * ↑i / H.scale + Real.log φi - Real.log N₂)
                = -(t₁ * b₁ + t₂ * b₂) * ↑i / H.scale + (t₁ + t₂) * Real.log φi -
                  (t₁ * Real.log N₁ + t₂ * Real.log N₂) := by ring
              _ = -(t₁ * b₁ + t₂ * b₂) * ↑i / H.scale + Real.log φi -
                  (t₁ * Real.log N₁ + t₂ * Real.log N₂) := by rw [hsum, one_mul]
          have hrx₁ : Real.exp x₁ = Real.exp (-b₁ * (i : ℝ) / H.scale) * φi / N₁ := by
            dsimp only [x₁]; rw [Real.exp_sub, Real.exp_add, Real.exp_log hφ_pos, Real.exp_log hN₁]
          have hrx₂ : Real.exp x₂ = Real.exp (-b₂ * (i : ℝ) / H.scale) * φi / N₂ := by
            dsimp only [x₂]; rw [Real.exp_sub, Real.exp_add, Real.exp_log hφ_pos, Real.exp_log hN₂]
          rw [hlhs, hrx₁, hrx₂] at hconv_exp
          have := (div_le_iff₀ (Real.exp_pos _)).mp hconv_exp
          linarith
      calc N₁₂ ≤ ∑ i ∈ Finset.range (degBound (kronPowCoord c m) + 1),
            Real.exp (t₁ * Real.log N₁ + t₂ * Real.log N₂) *
              (t₁ * (Real.exp (-b₁ * (i : ℝ) / H.scale) *
                phiE H _ (fun idx => (kronPowCoord c m idx).coeff i) / N₁) +
               t₂ * (Real.exp (-b₂ * (i : ℝ) / H.scale) *
                phiE H _ (fun idx => (kronPowCoord c m idx).coeff i) / N₂)) :=
            Finset.sum_le_sum hterm
        _ = Real.exp (t₁ * Real.log N₁ + t₂ * Real.log N₂) * (t₁ * (N₁ / N₁) + t₂ * (N₂ / N₂)) := by
            rw [← Finset.mul_sum, Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
            simp_rw [div_eq_mul_inv, ← Finset.sum_mul]
            rfl
        _ = Real.exp (t₁ * Real.log N₁ + t₂ * Real.log N₂) := by
            rw [div_self (ne_of_gt hN₁), div_self (ne_of_gt hN₂), mul_one, mul_one, hsum, mul_one]
    have hlog := Real.log_le_log hN₁₂ ((div_le_one (Real.exp_pos _)).mp hratio)
    rw [Real.log_exp] at hlog
    have hmul := mul_le_mul_of_nonneg_left hlog (le_of_lt H.scale_pos)
    linarith
  have htL := tendsto_pPoly H (t₁ * b₁ + t₂ * b₂) hc
  have htR := ((tendsto_pPoly H b₁ hc).const_mul t₁).add ((tendsto_pPoly H b₂ hc).const_mul t₂)
  refine le_of_tendsto_of_tendsto htL htR (eventually_atTop.mpr ⟨1, fun m hm => ?_⟩)
  have hm_pos : (0 : ℝ) < m := Nat.cast_pos.mpr hm
  have h := div_le_div_of_nonneg_right (hholder m hm) (le_of_lt hm_pos)
  simpa only [add_div, mul_div_assoc] using h

/-- `E[x]`-monotonicity of `pPoly b` for `b > 0`. -/
private lemma pPoly_mono {b : ℝ} (hb : 0 < b) {n₁ n₂ : Fin d → ℕ}
    {c₁ : (∀ s, Fin (n₁ s)) → Polynomial (E)}
    {c₂ : (∀ s, Fin (n₂ s)) → Polynomial (E)}
    (hc₁ : ∃ idx, c₁ idx ≠ 0) (hres : CoordRestrictOver Set.univ c₁ c₂) :
    pPoly H b n₁ c₁ ≤ pPoly H b n₂ c₂ := by
  have hc₂ : ∃ idx, c₂ idx ≠ 0 := by
    obtain ⟨M, _, hM⟩ := hres
    obtain ⟨idx₁, hidx₁⟩ := hc₁
    by_contra hall; push Not at hall
    apply hidx₁; rw [hM idx₁]; exact Finset.sum_eq_zero fun idx₂ _ => by rw [hall idx₂, zero_mul]
  obtain ⟨M, _, hM⟩ := hres
  -- Degree bound `L` on all entries of all `M s`.
  let L : ℕ := Finset.univ.sup fun s : Fin d =>
    Finset.univ.sup fun i : Fin (n₁ s) => Finset.univ.sup fun j : Fin (n₂ s) => (M s i j).natDegree
  -- For any `m ≥ 1`, `kronPowCoord c₁ m` is a `Polynomial E`-restriction of `kronPowCoord c₂ m`
  -- via `M_pow s`, whose entries have `natDegree ≤ m * L`!
  have hpow_res : ∀ m : ℕ, ∃ Q : ∀ s : Fin d, Fin (n₁ s ^ m) → Fin (n₂ s ^ m) → Polynomial (E),
      (∀ s i j, (Q s i j).natDegree ≤ m * L) ∧
      ∀ idx₁, kronPowCoord c₁ m idx₁ = ∑ idx₂, kronPowCoord c₂ m idx₂ * ∏ s, Q s (idx₁ s) (idx₂ s) := by
    intro m; induction m with
    | zero =>
      refine ⟨fun _ _ _ => 1, fun _ _ _ => by simp, fun idx₁ => ?_⟩
      rw [Finset.sum_eq_single (fun _ => ⟨0, Nat.zero_lt_one⟩)]
      · simp [kronPowCoord_zero]
      · intro idx₂ _ hne
        exact absurd (funext fun s => Fin.ext (by have := (idx₂ s).2; simp only [pow_zero] at this; dsimp only; omega)) hne
      · intro h; exact absurd (Finset.mem_univ _) h
    | succ m ih =>
      obtain ⟨Q, hQdeg, hQ⟩ := ih
      refine ⟨fun s i j =>
        Q s (finProdFinEquiv.symm i).1 (finProdFinEquiv.symm j).1 *
        M s (finProdFinEquiv.symm i).2 (finProdFinEquiv.symm j).2, ?_, fun idx₁ => ?_⟩
      · intro s i j
        have hMdeg : (M s (finProdFinEquiv.symm i).2 (finProdFinEquiv.symm j).2).natDegree ≤ L := by
          refine le_trans ?_ (Finset.le_sup (f := fun s =>
            Finset.univ.sup fun i => Finset.univ.sup fun j => (M s i j).natDegree) (Finset.mem_univ s))
          refine le_trans ?_ (Finset.le_sup (f := fun i =>
            Finset.univ.sup fun j => (M s i j).natDegree) (Finset.mem_univ (finProdFinEquiv.symm i).2))
          exact Finset.le_sup (f := fun j => (M s (finProdFinEquiv.symm i).2 j).natDegree)
            (Finset.mem_univ (finProdFinEquiv.symm j).2)
        calc (Q s _ _ * M s _ _).natDegree
            ≤ (Q s _ _).natDegree + (M s _ _).natDegree := Polynomial.natDegree_mul_le
          _ ≤ m * L + L := add_le_add (hQdeg _ _ _) hMdeg
          _ = (m + 1) * L := by ring
      · change kronCoord (kronPowCoord c₁ m) c₁ idx₁ =
          ∑ idx₂ : ∀ s, Fin (n₂ s ^ m * n₂ s),
            kronCoord (kronPowCoord c₂ m) c₂ idx₂ *
            ∏ s, Q s (finProdFinEquiv.symm (idx₁ s)).1 (finProdFinEquiv.symm (idx₂ s)).1 *
              M s (finProdFinEquiv.symm (idx₁ s)).2 (finProdFinEquiv.symm (idx₂ s)).2
        simp only [kronCoord, hQ, hM, Finset.sum_mul, Finset.mul_sum]
        let eIdx : ((∀ s, Fin (n₂ s ^ m)) × (∀ s, Fin (n₂ s))) ≃ (∀ s, Fin (n₂ s ^ m * n₂ s)) :=
          (Equiv.arrowProdEquivProdArrow _ _ _).symm.trans (Equiv.piCongrRight fun _ => finProdFinEquiv)
        rw [Finset.sum_comm, ← Fintype.sum_prod_type', ← Equiv.sum_comp eIdx]
        refine Finset.sum_congr rfl fun p _ => ?_
        simp only [eIdx, Equiv.trans_apply, Equiv.piCongrRight_apply, Pi.map_apply,
          Equiv.arrowProdEquivProdArrow, Equiv.coe_fn_symm_mk, Equiv.symm_apply_apply,
          Finset.prod_mul_distrib]
        ring
  -- Now bound `normP b (c₁^{⊗ m}) ≤ (m * L + 1)^d * normP b (c₂^{⊗ m})`!
  have hnorm_le : ∀ m : ℕ,
      normP H b (fun s => n₁ s ^ m) (kronPowCoord c₁ m) ≤
        ((m * L + 1 : ℝ) ^ d) * normP H b (fun s => n₂ s ^ m) (kronPowCoord c₂ m) := by
    intro m
    obtain ⟨Q, hQdeg, hQ⟩ := hpow_res m
    let R_idx := Fin d → Fin (m * L + 1)
    let D₂ := degBound (kronPowCoord c₂ m)
    let N := D₂ + d * (m * L)
    have hdeg1 : degBound (kronPowCoord c₁ m) ≤ N := by
      refine Finset.sup_le fun idx₁ _ => ?_
      rw [hQ idx₁]
      refine le_trans (Polynomial.natDegree_sum_le _ _) (Finset.sup_le fun idx₂ _ => ?_)
      refine le_trans Polynomial.natDegree_mul_le (add_le_add
        (Finset.le_sup (f := fun i => (kronPowCoord c₂ m i).natDegree) (Finset.mem_univ idx₂)) ?_)
      calc (∏ s : Fin d, Q s (idx₁ s) (idx₂ s)).natDegree
          ≤ ∑ s : Fin d, (Q s (idx₁ s) (idx₂ s)).natDegree := Polynomial.natDegree_prod_le _ _
        _ ≤ ∑ _s : Fin d, m * L := Finset.sum_le_sum fun s _ => hQdeg s _ _
        _ = d * (m * L) := by simp
    rw [normP_eq_sum_of_ge H b (kronPowCoord c₁ m) N hdeg1]
    -- Expand `[x^k] (kronPowCoord c₁ m)` as a sum over `r : R_idx` and `i ≤ D₂` with `i + ∑ r = k`!
    let slice (r : R_idx) (i : ℕ) : (∀ s, Fin (n₁ s ^ m)) → E :=
      fun idx₁ => ∑ idx₂, (kronPowCoord c₂ m idx₂).coeff i * ∏ s : Fin d, (Q s (idx₁ s) (idx₂ s)).coeff (r s).1
    have hslice_le : ∀ (r : R_idx) (i : ℕ),
        phiE H _ (slice r i) ≤ phiE H _ (fun idx₂ => (kronPowCoord c₂ m idx₂).coeff i) := fun r i =>
      phiE_mono H ⟨fun s a b => (Q s a b).coeff (r s).1, fun _ _ _ => trivial, fun _ => rfl⟩
    have hprod_expand : ∀ (idx₁ : ∀ s, Fin (n₁ s ^ m)) (idx₂ : ∀ s, Fin (n₂ s ^ m)),
        ∏ s : Fin d, Q s (idx₁ s) (idx₂ s) =
        ∑ r : R_idx, Polynomial.C (∏ s : Fin d, (Q s (idx₁ s) (idx₂ s)).coeff (r s).1) *
          Polynomial.X ^ (∑ s : Fin d, (r s).1) := by
      intro idx₁ idx₂
      have hQ_eq : ∀ s : Fin d, Q s (idx₁ s) (idx₂ s) =
          ∑ t : Fin (m * L + 1), Polynomial.C ((Q s (idx₁ s) (idx₂ s)).coeff t.1) * Polynomial.X ^ t.1 := by
        intro s
        conv_lhs => rw [Polynomial.as_sum_range_C_mul_X_pow' (p := Q s (idx₁ s) (idx₂ s)) (n := m * L + 1)
          (Nat.lt_succ_of_le (hQdeg s _ _))]
        exact (Fin.sum_univ_eq_sum_range (fun i => Polynomial.C ((Q s (idx₁ s) (idx₂ s)).coeff i) * Polynomial.X ^ i)
          (m * L + 1)).symm
      conv_lhs => arg 2; ext s; rw [hQ_eq s]
      rw [Fintype.prod_sum]
      refine Finset.sum_congr rfl fun r _ => ?_
      rw [Finset.prod_mul_distrib, map_prod, Finset.prod_pow_eq_pow_sum]
    have hcoeff_k : ∀ k : ℕ,
        (fun idx₁ => (kronPowCoord c₁ m idx₁).coeff k) =
        fun idx₁ => ∑ p ∈ (Finset.univ ×ˢ Finset.range (D₂ + 1)).filter
            (fun p : R_idx × ℕ => (∑ s, (p.1 s).1) + p.2 = k),
          slice p.1 p.2 idx₁ := by
      intro k; funext idx₁
      rw [hQ idx₁, Polynomial.finsetSum_coeff]
      have hterm : ∀ idx₂, (kronPowCoord c₂ m idx₂ * ∏ s, Q s (idx₁ s) (idx₂ s)).coeff k =
          ∑ p ∈ (Finset.univ ×ˢ Finset.range (D₂ + 1)).filter
              (fun p : R_idx × ℕ => (∑ s, (p.1 s).1) + p.2 = k),
            (kronPowCoord c₂ m idx₂).coeff p.2 * ∏ s, (Q s (idx₁ s) (idx₂ s)).coeff (p.1 s).1 := by
        intro idx₂
        rw [hprod_expand idx₁ idx₂, Finset.mul_sum, Polynomial.finsetSum_coeff]
        rw [Finset.sum_filter, Finset.sum_product]
        refine Finset.sum_congr rfl fun r _ => ?_
        rw [← mul_assoc, mul_comm (kronPowCoord c₂ m idx₂), mul_assoc,
          Polynomial.coeff_C_mul, Polynomial.coeff_mul_X_pow']
        by_cases hk : ∑ s, (r s).1 ≤ k
        · rw [if_pos hk]
          by_cases hle : k - ∑ s, (r s).1 ≤ D₂
          · rw [Finset.sum_eq_single (k - ∑ s, (r s).1)]
            · dsimp only; rw [if_pos (by omega), mul_comm]
            · intro i _ hne; dsimp only; rw [if_neg (by omega)]
            · intro h; exact absurd (Finset.mem_range.mpr (Nat.lt_succ_of_le hle)) h
          · have hdeg_lt : (kronPowCoord c₂ m idx₂).natDegree < k - ∑ s, (r s).1 := by
              have hle_d2 : (kronPowCoord c₂ m idx₂).natDegree ≤ D₂ :=
                Finset.le_sup (f := fun i => (kronPowCoord c₂ m i).natDegree) (Finset.mem_univ idx₂)
              omega
            rw [Polynomial.coeff_eq_zero_of_natDegree_lt hdeg_lt, mul_zero]
            exact (Finset.sum_eq_zero fun i hi => by
              dsimp only; have := Finset.mem_range.mp hi; rw [if_neg (by omega)]).symm
        · rw [if_neg hk, mul_zero]
          exact (Finset.sum_eq_zero fun i _ => by dsimp only; rw [if_neg (by omega)]).symm
      simp_rw [hterm]
      rw [Finset.sum_comm]
    calc ∑ k ∈ Finset.range (N + 1),
          Real.exp (-b * (k : ℝ) / H.scale) * phiE H _ (fun idx₁ => (kronPowCoord c₁ m idx₁).coeff k)
        ≤ ∑ k ∈ Finset.range (N + 1), Real.exp (-b * (k : ℝ) / H.scale) *
            ∑ p ∈ (Finset.univ ×ˢ Finset.range (D₂ + 1)).filter
              (fun p : R_idx × ℕ => (∑ s, (p.1 s).1) + p.2 = k),
              phiE H _ (slice p.1 p.2) := by
          refine Finset.sum_le_sum fun k _ => mul_le_mul_of_nonneg_left ?_ (le_of_lt (Real.exp_pos _))
          rw [hcoeff_k k]; exact phiE_sum_le H _ _
      _ ≤ ∑ k ∈ Finset.range (N + 1),
            ∑ p ∈ (Finset.univ ×ˢ Finset.range (D₂ + 1)).filter
              (fun p : R_idx × ℕ => (∑ s, (p.1 s).1) + p.2 = k),
              Real.exp (-b * (p.2 : ℝ) / H.scale) * phiE H _ (fun idx₂ => (kronPowCoord c₂ m idx₂).coeff p.2) := by
          refine Finset.sum_le_sum fun k _ => ?_
          rw [Finset.mul_sum]
          refine Finset.sum_le_sum fun p hp => ?_
          have hpk : (∑ s, (p.1 s).1) + p.2 = k := (Finset.mem_filter.mp hp).2
          refine mul_le_mul (Real.exp_le_exp.mpr ?_) (hslice_le p.1 p.2)
            (phiE_nonneg H _ _) (le_of_lt (Real.exp_pos _))
          refine div_le_div_of_nonneg_right ?_ (le_of_lt H.scale_pos)
          have hle : (p.2 : ℝ) ≤ (k : ℝ) := by exact_mod_cast (by omega : p.2 ≤ k)
          nlinarith
      _ = ∑ p ∈ (Finset.univ : Finset R_idx) ×ˢ Finset.range (D₂ + 1),
            Real.exp (-b * (p.2 : ℝ) / H.scale) * phiE H _ (fun idx₂ => (kronPowCoord c₂ m idx₂).coeff p.2) := by
          refine Finset.sum_fiberwise_of_maps_to (fun p hp => ?_) _
          have hp2 : p.2 ≤ D₂ := Nat.lt_succ_iff.mp (Finset.mem_range.mp (Finset.mem_product.mp hp).2)
          have hsum_r : ∑ s : Fin d, (p.1 s).1 ≤ d * (m * L) := by
            calc ∑ s : Fin d, (p.1 s).1
                ≤ ∑ _s : Fin d, m * L := Finset.sum_le_sum fun s _ => Nat.lt_succ_iff.mp (p.1 s).2
              _ = d * (m * L) := by simp
          exact Finset.mem_range.mpr (by omega)
      _ = ((m * L + 1 : ℝ) ^ d) * normP H b (fun s => n₂ s ^ m) (kronPowCoord c₂ m) := by
          rw [Finset.sum_product, normP]
          simp [R_idx, D₂]
  -- Pass to `m → ∞`!
  have hlog_zero : Tendsto (fun m : ℕ => (d : ℝ) * H.scale * Real.log (m * L + 1 : ℝ) / (m : ℝ))
      atTop (𝓝 0) := by
    have h1 : Tendsto (fun x : ℝ => Real.log x / x) atTop (𝓝 0) := by
      simpa using Real.tendsto_pow_log_div_mul_add_atTop 1 0 1 one_ne_zero
    have hbase : Tendsto (fun m : ℕ => Real.log ((m : ℝ) * L + 1) / (m : ℝ)) atTop (𝓝 0) := by
      by_cases hL : L = 0
      · rw [hL]; simp
      · have hLpos : (0 : ℝ) < L := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hL)
        have harg : Tendsto (fun m : ℕ => (m : ℝ) * L + 1) atTop atTop :=
          (tendsto_natCast_atTop_atTop.atTop_mul_const hLpos).atTop_add tendsto_const_nhds
        have h2 := h1.comp harg
        have hrat : Tendsto (fun m : ℕ => ((m : ℝ) * L + 1) / (m : ℝ)) atTop (𝓝 (L : ℝ)) := by
          have := (tendsto_const_nhds (x := (L : ℝ))).add tendsto_one_div_atTop_nhds_zero_nat
          rw [add_zero] at this
          exact this.congr' (eventually_atTop.mpr ⟨1, fun m hm => by
            have hm0 : (m : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.ne_of_gt hm)
            field_simp [hm0]⟩)
        have h3 := h2.mul hrat; rw [zero_mul] at h3
        exact h3.congr' (eventually_atTop.mpr ⟨1, fun m hm => by
          have hm0 : (m : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.ne_of_gt hm)
          have hpos : (m : ℝ) * L + 1 ≠ 0 := by positivity
          simp only [Function.comp_apply]
          field_simp [hm0, hpos]⟩)
    have h4 := hbase.const_mul ((d : ℝ) * H.scale)
    rw [mul_zero] at h4
    exact h4.congr fun m => by ring
  have ht2 := (tendsto_pPoly H b hc₂).add hlog_zero; rw [add_zero] at ht2
  refine le_of_tendsto_of_tendsto (tendsto_pPoly H b hc₁) ht2 (eventually_atTop.mpr ⟨1, fun m hm => ?_⟩)
  have hm_pos : (0 : ℝ) < m := Nat.cast_pos.mpr hm
  have hlog := Real.log_le_log (normP_kronPow_pos H b hc₁ m) (hnorm_le m)
  rw [Real.log_mul (ne_of_gt (pow_pos (by positivity) _)) (ne_of_gt (normP_kronPow_pos H b hc₂ m)),
    Real.log_pow] at hlog
  have hmul := mul_le_mul_of_nonneg_left hlog (le_of_lt H.scale_pos)
  rw [mul_add] at hmul
  have hdiv := div_le_div_of_nonneg_right hmul (le_of_lt hm_pos)
  rw [add_div] at hdiv
  have hcast : H.scale * ((d : ℝ) * Real.log (↑m * ↑L + 1)) / (m : ℝ) =
      (d : ℝ) * H.scale * Real.log (↑m * ↑L + 1) / (m : ℝ) := by ring
  linarith

end LaurentNorms

/-! ## Section 3B: Convex differentiability, binomial isolation, and multiplicativity of `pPoly` and `pRing` -/

section LaurentMult

/-- Elementary nested-interval lemma: every monotone function `g : ℝ → ℝ` has a continuity
point in every nonempty open interval `(u, v)`. -/
private lemma monotone_exists_cont_in_Ioo {g : ℝ → ℝ} (hg : Monotone g) {u v : ℝ} (huv : u < v) :
    ∃ b ∈ Set.Ioo u v, ∀ ε > 0, ∃ δ > 0, ∀ x : ℝ, |x - b| < δ → |g x - g b| < ε := by
  have hstep : ∀ (a b ε : ℝ), a < b → 0 < ε →
      ∃ a' b' : ℝ, a < a' ∧ a' < b' ∧ b' < b ∧ g b' - g a' ≤ ε := by
    intro a b ε hab hε
    obtain ⟨N, hN⟩ := exists_nat_gt ((g b - g a) / ε)
    let M := N + 1
    have hM_pos : (0 : ℝ) < M := by positivity
    have hM_gt : g b - g a < (M : ℝ) * ε := by
      have h1 : (g b - g a) / ε < (M : ℝ) := lt_trans hN (by exact_mod_cast Nat.lt_succ_self N)
      exact (div_lt_iff₀ hε).mp h1
    let h := (b - a) / ((M + 2 : ℕ) : ℝ)
    have hh_pos : 0 < h := div_pos (by linarith) (by positivity)
    let x (k : ℕ) : ℝ := a + ((k + 1 : ℕ) : ℝ) * h
    have hx_mono : ∀ k, x k < x (k + 1) := fun k => by
      dsimp only [x]; push_cast; linarith
    have hx0 : a < x 0 := by dsimp only [x]; simp; linarith
    have hxM : x M < b := by
      dsimp only [x, h]
      have hden : (0 : ℝ) < ((M + 2 : ℕ) : ℝ) := by positivity
      rw [← sub_pos]
      have : b - (a + ((M + 1 : ℕ) : ℝ) * ((b - a) / ((M + 2 : ℕ) : ℝ))) =
          (b - a) / ((M + 2 : ℕ) : ℝ) := by
        have hne : ((M + 2 : ℕ) : ℝ) ≠ 0 := ne_of_gt hden
        field_simp [hne]; push_cast; ring
      rw [this]; exact hh_pos
    have htele : ∑ k ∈ Finset.range M, (g (x (k + 1)) - g (x k)) = g (x M) - g (x 0) :=
      Finset.sum_range_sub (fun k => g (x k)) M
    have hsum_lt : ∑ k ∈ Finset.range M, (g (x (k + 1)) - g (x k)) < ∑ _k ∈ Finset.range M, ε := by
      rw [htele, Finset.sum_const, Finset.card_range, nsmul_eq_mul]
      have h1 : g (x M) ≤ g b := hg (le_of_lt hxM)
      have h2 : g a ≤ g (x 0) := hg (le_of_lt hx0)
      linarith
    have hex : ∃ k ∈ Finset.range M, g (x (k + 1)) - g (x k) < ε := by
      by_contra hall; push Not at hall
      have := Finset.sum_le_sum hall
      linarith
    obtain ⟨k, hk, hgk⟩ := hex
    have hk_lt : k < M := Finset.mem_range.mp hk
    refine ⟨x k, x (k + 1), ?_, hx_mono k, ?_, le_of_lt hgk⟩
    · dsimp only [x]
      have : (0 : ℝ) < ((k + 1 : ℕ) : ℝ) := by positivity
      nlinarith
    · have hle : x (k + 1) ≤ x M := by
        dsimp only [x]
        have hkm : ((k + 1 + 1 : ℕ) : ℝ) ≤ ((M + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.succ_le_succ hk_lt
        nlinarith
      exact lt_of_le_of_lt hle hxM
  -- Construct nested sequence `I k = (a k, b k)` with `g (b k) - g (a k) ≤ 1 / (k + 1)`.
  let next (p : ℝ × ℝ) (k : ℕ) : ℝ × ℝ :=
    if h : p.1 < p.2 then
      let h1 := hstep p.1 p.2 (1 / ((k + 1 : ℕ) : ℝ)) h (by positivity)
      (Classical.choose h1, Classical.choose (Classical.choose_spec h1))
    else p
  let seq : ℕ → ℝ × ℝ := Nat.rec (u, v) (fun k ih => next ih k)
  have hseq_prop : ∀ k : ℕ, (seq k).1 < (seq k).2 ∧
      (seq k).1 < (seq (k + 1)).1 ∧ (seq (k + 1)).1 < (seq (k + 1)).2 ∧ (seq (k + 1)).2 < (seq k).2 ∧
      g (seq (k + 1)).2 - g (seq (k + 1)).1 ≤ 1 / ((k + 1 : ℕ) : ℝ) := by
    intro k
    have hlt : ∀ m : ℕ, (seq m).1 < (seq m).2 := by
      intro m; induction m with
      | zero => exact huv
      | succ m ih =>
        show (next (seq m) m).1 < (next (seq m) m).2
        simp only [next, dif_pos ih]
        exact (Classical.choose_spec (Classical.choose_spec
          (hstep (seq m).1 (seq m).2 (1 / ((m + 1 : ℕ) : ℝ)) ih (by positivity)))).2.1
    have hk := hlt k
    refine ⟨hk, ?_⟩
    show (seq k).1 < (next (seq k) k).1 ∧ (next (seq k) k).1 < (next (seq k) k).2 ∧
      (next (seq k) k).2 < (seq k).2 ∧
      g (next (seq k) k).2 - g (next (seq k) k).1 ≤ 1 / ((k + 1 : ℕ) : ℝ)
    simp only [next, dif_pos hk]
    exact Classical.choose_spec (Classical.choose_spec
      (hstep (seq k).1 (seq k).2 (1 / ((k + 1 : ℕ) : ℝ)) hk (by positivity)))
  have ha_mono : StrictMono (fun k => (seq k).1) := strictMono_nat_of_lt_succ fun k => (hseq_prop k).2.1
  have hb_anti : StrictAnti (fun k => (seq k).2) := strictAnti_nat_of_succ_lt fun k => (hseq_prop k).2.2.2.1
  have hab_lt : ∀ m n : ℕ, (seq m).1 < (seq n).2 := fun m n => by
    rcases le_total m n with hle | hle
    · exact lt_of_le_of_lt (ha_mono.monotone hle) (hseq_prop n).1
    · exact lt_of_lt_of_le (hseq_prop m).1 (hb_anti.antitone hle)
  let b := sSup (Set.range fun k => (seq k).1)
  have hbdd : BddAbove (Set.range fun k => (seq k).1) :=
    ⟨(seq 0).2, by rintro _ ⟨k, rfl⟩; exact le_of_lt (hab_lt k 0)⟩
  have ha_lt_b : ∀ k : ℕ, (seq k).1 < b := fun k =>
    lt_of_lt_of_le (ha_mono (Nat.lt_succ_self k)) (le_csSup hbdd ⟨k + 1, rfl⟩)
  have hb_lt_b : ∀ k : ℕ, b < (seq k).2 := fun k => by
    have hle : b ≤ (seq (k + 1)).2 :=
      csSup_le ⟨(seq 0).1, 0, rfl⟩ (by rintro _ ⟨m, rfl⟩; exact le_of_lt (hab_lt m (k + 1)))
    exact lt_of_le_of_lt hle (hb_anti (Nat.lt_succ_self k))
  refine ⟨b, ⟨ha_lt_b 0, hb_lt_b 0⟩, fun ε hε => ?_⟩
  obtain ⟨k, hk⟩ := exists_nat_one_div_lt hε
  let δ := min (b - (seq (k + 1)).1) ((seq (k + 1)).2 - b)
  have hδ : 0 < δ := lt_min (by linarith [ha_lt_b (k + 1)]) (by linarith [hb_lt_b (k + 1)])
  refine ⟨δ, hδ, fun x hx => ?_⟩
  have hx1 : (seq (k + 1)).1 ≤ x := by
    have : -(x - b) < δ := by rw [abs_lt] at hx; linarith
    have : δ ≤ b - (seq (k + 1)).1 := min_le_left _ _
    linarith
  have hx2 : x ≤ (seq (k + 1)).2 := by
    have : x - b < δ := by rw [abs_lt] at hx; linarith
    have : δ ≤ (seq (k + 1)).2 - b := min_le_right _ _
    linarith
  have hgx1 : g (seq (k + 1)).1 ≤ g x := hg hx1
  have hgx2 : g x ≤ g (seq (k + 1)).2 := hg hx2
  have hgb1 : g (seq (k + 1)).1 ≤ g b := hg (le_of_lt (ha_lt_b (k + 1)))
  have hgb2 : g b ≤ g (seq (k + 1)).2 := hg (le_of_lt (hb_lt_b (k + 1)))
  have hdiff : g (seq (k + 1)).2 - g (seq (k + 1)).1 ≤ 1 / ((k + 1 : ℕ) : ℝ) := (hseq_prop k).2.2.2.2
  have hdiff_lt : g (seq (k + 1)).2 - g (seq (k + 1)).1 < ε := by
    refine lt_of_le_of_lt hdiff ?_
    simpa [Nat.cast_add, Nat.cast_one] using hk
  rw [abs_lt]; constructor <;> linarith

/-- Every globally convex `f : ℝ → ℝ` has a differentiability point in every `(u, v) ⊆ (0, ∞)`. -/
private lemma exists_convex_diff_point {f : ℝ → ℝ} (hf : ConvexOn ℝ Set.univ f)
    {u v : ℝ} (hu : 0 < u) (huv : u < v) :
    ∃ (b : ℝ) (_ : b ∈ Set.Ioo u v) (α : ℝ),
      ∀ ε > 0, ∃ τ : ℝ, 0 < τ ∧ τ < b ∧
        f (b + τ) ≤ f b - α * τ + ε * τ ∧
        f (b - τ) ≤ f b + α * τ + ε * τ := by
  let g (x : ℝ) : ℝ := sInf { r : ℝ | ∃ y : ℝ, x < y ∧ r = (f y - f x) / (y - x) }
  have hbdd : ∀ x : ℝ, BddBelow { r : ℝ | ∃ y : ℝ, x < y ∧ r = (f y - f x) / (y - x) } := by
    intro x
    refine ⟨(f (x - 1) - f x) / ((x - 1) - x), ?_⟩
    rintro _ ⟨y, hxy, rfl⟩
    exact hf.secant_mono (Set.mem_univ x) (Set.mem_univ (x - 1)) (Set.mem_univ y)
      (by linarith) (by linarith) (by linarith)
  have hne : ∀ x : ℝ, { r : ℝ | ∃ y : ℝ, x < y ∧ r = (f y - f x) / (y - x) }.Nonempty := fun x =>
    ⟨_, x + 1, by linarith, rfl⟩
  have hsec : ∀ {x₁ x₂ : ℝ}, x₁ < x₂ →
      g x₁ ≤ (f x₂ - f x₁) / (x₂ - x₁) ∧ (f x₂ - f x₁) / (x₂ - x₁) ≤ g x₂ := by
    intro x₁ x₂ h12
    constructor
    · exact csInf_le (hbdd x₁) ⟨x₂, h12, rfl⟩
    · refine le_csInf (hne x₂) ?_
      rintro _ ⟨y, h2y, rfl⟩
      have h1 := hf.secant_mono (Set.mem_univ x₂) (Set.mem_univ x₁) (Set.mem_univ y)
        (by linarith) (by linarith) (by linarith)
      have heq : (f x₁ - f x₂) / (x₁ - x₂) = (f x₂ - f x₁) / (x₂ - x₁) := by
        have hne' : x₂ - x₁ ≠ 0 := by linarith
        have hne'' : x₁ - x₂ ≠ 0 := by linarith
        field_simp [hne', hne'']; ring
      rwa [heq] at h1
  have hg_mono : Monotone g := by
    intro x₁ x₂ hle
    rcases eq_or_lt_of_le hle with rfl | hlt
    · exact le_refl _
    · exact le_trans (hsec hlt).1 (hsec hlt).2
  obtain ⟨b, hb_mem, hb_cont⟩ := monotone_exists_cont_in_Ioo hg_mono huv
  have hb_pos : 0 < b := lt_trans hu hb_mem.1
  refine ⟨b, hb_mem, -g b, fun ε hε => ?_⟩
  obtain ⟨δ, hδ, hcont⟩ := hb_cont ε hε
  let τ := min (δ / 2) (b / 2)
  have hτ_pos : 0 < τ := lt_min (by linarith) (by linarith)
  have hτ_lt_b : τ < b := lt_of_le_of_lt (min_le_right _ _) (by linarith)
  have hτ_lt_δ : τ < δ := lt_of_le_of_lt (min_le_left _ _) (by linarith)
  have hplus := hcont (b + τ) (by rw [show b + τ - b = τ by ring, abs_of_pos hτ_pos]; exact hτ_lt_δ)
  have hminus := hcont (b - τ) (by rw [show b - τ - b = -τ by ring, abs_neg, abs_of_pos hτ_pos]; exact hτ_lt_δ)
  refine ⟨τ, hτ_pos, hτ_lt_b, ?_, ?_⟩
  · have h1 := (hsec (show b < b + τ by linarith)).2
    rw [show b + τ - b = τ by ring, div_le_iff₀ hτ_pos] at h1
    have h2 : g (b + τ) < g b + ε := by rw [abs_lt] at hplus; linarith
    nlinarith
  · have h1 := (hsec (show b - τ < b by linarith)).1
    rw [show b - (b - τ) = τ by ring, le_div_iff₀ hτ_pos] at h1
    have h2 : g b - ε < g (b - τ) := by rw [abs_lt] at hminus; linarith
    nlinarith

/-- Over ANY field `E`, the `μ × μ` binomial matrix `M a s = choose (h₀ + a) s` has `det = 1`,
so any row `r : Fin μ` is isolated by an `E`-linear combination of columns. -/
private lemma binomial_matrix_isolate (E : Type) [Field E] (h₀ μ : ℕ) (r : Fin μ) :
    ∃ γ : Fin μ → E, ∀ a : Fin μ,
      ∑ s : Fin μ, γ s * (((h₀ + a.1).choose s.1 : ℕ) : E) = if a = r then 1 else 0 := by
  let M : Matrix (Fin μ) (Fin μ) E := fun a s => (((h₀ + a.1).choose s.1 : ℕ) : E)
  let L : Matrix (Fin μ) (Fin μ) E := fun a j => ((a.1.choose j.1 : ℕ) : E)
  let U : Matrix (Fin μ) (Fin μ) E := fun j s => if j.1 ≤ s.1 then ((h₀.choose (s.1 - j.1) : ℕ) : E) else 0
  have hMLU : M = L * U := by
    ext a s
    rw [Matrix.mul_apply]
    dsimp only [M, L, U]
    have hv := Nat.add_choose_eq a.1 h₀ s.1
    rw [add_comm a.1 h₀] at hv
    rw [hv, Nat.cast_sum]
    rw [Finset.Nat.sum_antidiagonal_eq_sum_range_succ (fun x y => ((a.1.choose x * h₀.choose y : ℕ) : E)) s.1]
    have hsum_eq : ∑ x ∈ Finset.range (s.1 + 1), ((a.1.choose x * h₀.choose (s.1 - x) : ℕ) : E) =
        ∑ j : Fin μ, ((a.1.choose j.1 : ℕ) : E) *
          if j.1 ≤ s.1 then ((h₀.choose (s.1 - j.1) : ℕ) : E) else 0 := by
      have hsplit : ∑ j : Fin μ, ((a.1.choose j.1 : ℕ) : E) *
            (if j.1 ≤ s.1 then ((h₀.choose (s.1 - j.1) : ℕ) : E) else 0) =
          ∑ j ∈ Finset.univ.filter (fun j : Fin μ => j.1 ≤ s.1),
            ((a.1.choose j.1 : ℕ) : E) * ((h₀.choose (s.1 - j.1) : ℕ) : E) := by
        rw [Finset.sum_filter]
        refine Finset.sum_congr rfl fun j _ => by split_ifs <;> simp
      rw [hsplit]
      refine Finset.sum_bij (fun x hx => ⟨x, lt_of_le_of_lt (Nat.lt_succ_iff.mp (Finset.mem_range.mp hx)) s.2⟩)
        ?_ ?_ ?_ ?_
      · intro x hx; exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, Nat.lt_succ_iff.mp (Finset.mem_range.mp hx)⟩
      · intro x₁ _ x₂ _ h; exact congrArg Fin.val h
      · intro j hj; exact ⟨j.1, Finset.mem_range.mpr (Nat.lt_succ_of_le (Finset.mem_filter.mp hj).2), Fin.ext rfl⟩
      · intro x _; push_cast; rfl
    exact hsum_eq
  have hL_det : L.det = 1 := by
    have htri : L.IsLowerTriangular := fun i j hij => by
      dsimp only [L]
      have hlt : i.1 < j.1 := hij
      rw [Nat.choose_eq_zero_of_lt hlt]; simp
    rw [Matrix.det_of_isLowerTriangular L htri]
    exact Finset.prod_eq_one fun i _ => by simp [L]
  have hU_det : U.det = 1 := by
    have htri : U.IsUpperTriangular := fun i j hij => by
      dsimp only [U]
      have hlt : j.1 < i.1 := hij
      rw [if_neg (not_le.mpr hlt)]
    rw [Matrix.det_of_isUpperTriangular htri]
    exact Finset.prod_eq_one fun i _ => by simp [U]
  have hM_det : M.det = 1 := by rw [hMLU, Matrix.det_mul, hL_det, hU_det, mul_one]
  have hunit : IsUnit M.det := by rw [hM_det]; exact isUnit_one
  have hinv : M * M⁻¹ = 1 := Matrix.mul_nonsing_inv M hunit
  refine ⟨fun s => M⁻¹ s r, fun a => ?_⟩
  have h := congrFun (congrFun hinv a) r
  simp only [Matrix.mul_apply, Matrix.one_apply] at h
  rw [← h]
  refine Finset.sum_congr rfl fun s _ => mul_comm _ _

/-- Elementary binomial entropy bound without Stirling: for `0 < η < 1` and `s ≤ η * n`,
`choose (n + s) s ≤ exp(n * ((1 + η) log (1 + η) - η log η))`. -/
private lemma binom_choose_le_exp {η : ℝ} (hη0 : 0 < η) (hη1 : η < 1) {n s : ℕ}
    (hs : (s : ℝ) ≤ η * (n : ℝ)) :
    ((n + s).choose s : ℝ) ≤
      Real.exp ((n : ℝ) * ((1 + η) * Real.log (1 + η) - η * Real.log η)) := by
  have hadd : ((n + s).choose s : ℝ) * η ^ s ≤ (1 + η) ^ (n + s) := by
    rw [add_pow]
    have hmem : s ∈ Finset.range (n + s + 1) := Finset.mem_range.mpr (by omega)
    have hle := Finset.single_le_sum (f := fun k : ℕ =>
        (1 : ℝ) ^ k * η ^ (n + s - k) * ((n + s).choose k : ℝ))
      (fun k _ => by positivity) (show n ∈ Finset.range (n + s + 1) from Finset.mem_range.mpr (by omega))
    simp only [one_pow, one_mul, Nat.add_sub_cancel_left] at hle ⊢
    rw [Nat.choose_symm_add] at hle
    linarith
  have hpow_le : (1 + η) ^ (n + s) * (η ^ s)⁻¹ ≤
      Real.exp ((n : ℝ) * ((1 + η) * Real.log (1 + η) - η * Real.log η)) := by
    have h1η : 0 < 1 + η := by linarith
    have h1 : (1 + η) ^ (n + s) = Real.exp (((n + s : ℕ) : ℝ) * Real.log (1 + η)) := by
      rw [Real.exp_nat_mul, Real.exp_log h1η]
    have h2 : (η ^ s)⁻¹ = Real.exp (-(s : ℝ) * Real.log η) := by
      rw [neg_mul, Real.exp_neg, Real.exp_nat_mul, Real.exp_log hη0]
    rw [h1, h2, ← Real.exp_add]
    apply Real.exp_le_exp.mpr
    have hlog1 : 0 ≤ Real.log (1 + η) := Real.log_nonneg (by linarith)
    have hlog2 : Real.log η ≤ 0 := Real.log_nonpos (le_of_lt hη0) (le_of_lt hη1)
    push_cast
    nlinarith
  have hηs : 0 < η ^ s := pow_pos hη0 s
  have hdiv : ((n + s).choose s : ℝ) ≤ (1 + η) ^ (n + s) * (η ^ s)⁻¹ := by
    rw [← div_eq_mul_inv, le_div_iff₀ hηs]; exact hadd
  exact le_trans hdiv hpow_le

/-- Stars-and-bars bound: `|{f : Fin m → Fin (dT + 1) | ∑ q, (f q).1 = s}| ≤ choose (m + s) s`. -/
private lemma card_tuples_sum_eq_le (dT m s : ℕ) :
    (Finset.univ.filter (fun f : Fin m → Fin (dT + 1) => ∑ q : Fin m, (f q).1 = s)).card ≤
      (m + s).choose s := by
  have hhockey : ∀ a b : ℕ, ∑ t ∈ Finset.range (b + 1), (a + t).choose t ≤ (a + 1 + b).choose b := by
    intro a b; induction b with
    | zero => simp
    | succ b ih =>
      rw [Finset.sum_range_succ]
      have hpascal : (a + 1 + (b + 1)).choose (b + 1) =
          (a + 1 + b).choose b + (a + 1 + b).choose (b + 1) := by
        rw [show a + 1 + (b + 1) = (a + 1 + b) + 1 by omega, Nat.choose_succ_succ, add_comm]
      have hmono : (a + (b + 1)).choose (b + 1) ≤ (a + 1 + b).choose (b + 1) := by
        rw [show a + 1 + b = a + (b + 1) by omega]
      linarith
  induction m generalizing s with
  | zero =>
    calc (Finset.univ.filter (fun f : Fin 0 → Fin (dT + 1) => ∑ q : Fin 0, (f q).1 = s)).card
        ≤ (Finset.univ : Finset (Fin 0 → Fin (dT + 1))).card := Finset.card_filter_le _ _
      _ = 1 := by simp
      _ ≤ (0 + s).choose s := by simp
  | succ m ih =>
    let F_s := Finset.univ.filter (fun f : Fin (m + 1) → Fin (dT + 1) => ∑ q, (f q).1 = s)
    let split : (Fin (m + 1) → Fin (dT + 1)) → ℕ := fun f => (f (Fin.last m)).1
    have hmaps : ∀ f ∈ F_s, split f ∈ Finset.range (s + 1) := fun f hf => by
      have hsum : ∑ q : Fin (m + 1), (f q).1 = s := (Finset.mem_filter.mp hf).2
      have hle : (f (Fin.last m)).1 ≤ s := by
        rw [← hsum]
        exact Finset.single_le_sum (f := fun q : Fin (m + 1) => (f q).1)
          (fun _ _ => Nat.zero_le _) (Finset.mem_univ (Fin.last m))
      exact Finset.mem_range.mpr (Nat.lt_succ_of_le hle)
    rw [show F_s.card = ∑ r ∈ Finset.range (s + 1), (F_s.filter (fun f => split f = r)).card from by
      rw [← Finset.card_biUnion (fun a _ b _ hab => Finset.disjoint_left.mpr fun f hfa hfb =>
        hab ((Finset.mem_filter.mp hfa).2.symm.trans (Finset.mem_filter.mp hfb).2))]
      congr 1; ext f; simp only [Finset.mem_biUnion, Finset.mem_filter]
      exact ⟨fun hf => ⟨split f, hmaps f hf, hf, rfl⟩, fun ⟨_, _, hf, _⟩ => hf⟩]
    calc ∑ r ∈ Finset.range (s + 1), (F_s.filter (fun f => split f = r)).card
        ≤ ∑ r ∈ Finset.range (s + 1), (m + (s - r)).choose (s - r) := by
          refine Finset.sum_le_sum fun r hr => ?_
          have hr_le : r ≤ s := Nat.lt_succ_iff.mp (Finset.mem_range.mp hr)
          have hinj : Set.InjOn (fun (f : Fin (m + 1) → Fin (dT + 1)) (q : Fin m) => f q.castSucc)
              (F_s.filter (fun f => split f = r) : Set _) := by
            intro f₁ hf₁ f₂ hf₂ heq
            funext q
            refine Fin.lastCases ?_ ?_ q
            · exact Fin.ext ((Finset.mem_filter.mp hf₁).2.trans (Finset.mem_filter.mp hf₂).2.symm)
            · intro i; exact congrFun heq i
          have hsub : (F_s.filter (fun f => split f = r)).image (fun f q => f q.castSucc) ⊆
              Finset.univ.filter (fun g : Fin m → Fin (dT + 1) => ∑ q : Fin m, (g q).1 = s - r) := by
            intro g hg
            obtain ⟨f, hf, rfl⟩ := Finset.mem_image.mp hg
            have hsum := (Finset.mem_filter.mp (Finset.mem_filter.mp hf).1).2
            have hlast : (f (Fin.last m)).1 = r := (Finset.mem_filter.mp hf).2
            rw [Fin.sum_univ_castSucc, hlast] at hsum
            exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, by dsimp only; omega⟩
          calc (F_s.filter (fun f => split f = r)).card
              = ((F_s.filter (fun f => split f = r)).image (fun f q => f q.castSucc)).card :=
                (Finset.card_image_of_injOn hinj).symm
            _ ≤ (Finset.univ.filter (fun g : Fin m → Fin (dT + 1) => ∑ q : Fin m, (g q).1 = s - r)).card :=
                Finset.card_le_card hsub
            _ ≤ (m + (s - r)).choose (s - r) := ih (s - r)
      _ = ∑ t ∈ Finset.range (s + 1), (m + t).choose t := by
          refine Finset.sum_bij (fun r _ => s - r) ?_ ?_ ?_ ?_
          · intro r hr; exact Finset.mem_range.mpr (by have := Finset.mem_range.mp hr; omega)
          · intro r₁ hr₁ r₂ hr₂ h
            have := Finset.mem_range.mp hr₁; have := Finset.mem_range.mp hr₂; omega
          · intro t ht; exact ⟨s - t, Finset.mem_range.mpr (by have := Finset.mem_range.mp ht; omega),
              by have := Finset.mem_range.mp ht; omega⟩
          · intro _ _; rfl
      _ ≤ (m + 1 + s).choose s := hhockey m s

/-- Scalar binomial shift identity (no extra polynomial variable `w` needed!). -/
private lemma shift_poly_binom_identity {E : Type} [CommRing E] (dT : ℕ) :
    ∀ (m : ℕ) (p : Fin m → Polynomial E), (∀ q, (p q).natDegree ≤ dT) →
      let shiftP (ℓ : ℕ) (q : Fin m) : Polynomial E :=
        ∑ i ∈ Finset.range (dT + 1), Polynomial.C (((i.choose ℓ : ℕ) : E) * (p q).coeff i) * Polynomial.X ^ i
      ∀ (h s : ℕ),
        ((h.choose s : ℕ) : E) * (∏ q : Fin m, p q).coeff h =
        ∑ f ∈ Finset.univ.filter (fun f : Fin m → Fin (dT + 1) => ∑ q, (f q).1 = s),
          (∏ q : Fin m, shiftP (f q).1 q).coeff h := by
  intro m
  induction m with
  | zero =>
    intro p _ shiftP h s
    simp only [Finset.univ_eq_empty, Finset.prod_empty, Finset.sum_empty, Polynomial.coeff_one]
    by_cases hh : h = 0
    · subst hh
      by_cases hs : s = 0
      · subst hs; simp
      · have hfilt : (Finset.univ.filter (fun _ : Fin 0 → Fin (dT + 1) => (0 : ℕ) = s)) = ∅ := by
          ext f; simp [Ne.symm hs]
        rw [hfilt, Finset.sum_empty, Nat.choose_eq_zero_of_lt (Nat.pos_of_ne_zero hs)]; simp
    · rw [if_neg hh, mul_zero]; simp
  | succ m ih =>
    intro p hp shiftP h s
    let p' : Fin m → Polynomial E := fun q => p q.castSucc
    have hp' : ∀ q, (p' q).natDegree ≤ dT := fun q => hp q.castSucc
    have hshift_coeff : ∀ (ℓ : ℕ) (q : Fin (m + 1)) (i : ℕ),
        (shiftP ℓ q).coeff i = ((i.choose ℓ : ℕ) : E) * (p q).coeff i := by
      intro ℓ q i
      dsimp only [shiftP]
      rw [Polynomial.finsetSum_coeff]
      by_cases hi : i < dT + 1
      · rw [Finset.sum_eq_single i]
        · rw [Polynomial.coeff_C_mul_X_pow, if_pos rfl]
        · intro j _ hji; rw [Polynomial.coeff_C_mul_X_pow, if_neg (Ne.symm hji)]
        · intro h; exact absurd (Finset.mem_range.mpr hi) h
      · have hdeg : (p q).natDegree < i := lt_of_le_of_lt (hp q) (by omega)
        rw [Polynomial.coeff_eq_zero_of_natDegree_lt hdeg, mul_zero]
        refine Finset.sum_eq_zero fun j hj => ?_
        have hji : j ≠ i := by have := Finset.mem_range.mp hj; omega
        rw [Polynomial.coeff_C_mul_X_pow, if_neg (Ne.symm hji)]
    rw [Fin.prod_univ_castSucc, Polynomial.coeff_mul, Finset.mul_sum]
    -- Expand `((h₁ + h₂).choose s)` via Vandermonde!
    have hlhs : ∑ x ∈ Finset.antidiagonal h, ((h.choose s : ℕ) : E) *
          ((∏ q : Fin m, p' q).coeff x.1 * (p (Fin.last m)).coeff x.2) =
        ∑ r ∈ Finset.range (dT + 1),
          if hr : r ≤ s then
            ∑ x ∈ Finset.antidiagonal h,
              (((x.1.choose (s - r) : ℕ) : E) * (∏ q : Fin m, p' q).coeff x.1) *
              (((x.2.choose r : ℕ) : E) * (p (Fin.last m)).coeff x.2)
          else 0 := by
      have hterm : ∀ x ∈ Finset.antidiagonal h,
          ((h.choose s : ℕ) : E) * ((∏ q : Fin m, p' q).coeff x.1 * (p (Fin.last m)).coeff x.2) =
          ∑ r ∈ Finset.range (dT + 1),
            if r ≤ s then
              (((x.1.choose (s - r) : ℕ) : E) * (∏ q : Fin m, p' q).coeff x.1) *
              (((x.2.choose r : ℕ) : E) * (p (Fin.last m)).coeff x.2)
            else 0 := by
        intro x hx
        have hxsum : x.1 + x.2 = h := Finset.mem_antidiagonal.mp hx
        rw [← hxsum, Nat.add_choose_eq x.1 x.2 s, Nat.cast_sum,
          Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk, Finset.sum_mul]
        -- Reindex `y ∈ range (s + 1)` by `r = s - y` (so `y = s - r`) and truncate at `r ≤ dT`!
        have hrev : ∑ y ∈ Finset.range (s + 1),
              ((x.1.choose y * x.2.choose (s - y) : ℕ) : E) *
                ((∏ q : Fin m, p' q).coeff x.1 * (p (Fin.last m)).coeff x.2) =
            ∑ r ∈ Finset.range (s + 1),
              (((x.1.choose (s - r) : ℕ) : E) * (∏ q : Fin m, p' q).coeff x.1) *
              (((x.2.choose r : ℕ) : E) * (p (Fin.last m)).coeff x.2) := by
          refine Finset.sum_bij (fun y _ => s - y) ?_ ?_ ?_ ?_
          · intro y hy; exact Finset.mem_range.mpr (by have := Finset.mem_range.mp hy; omega)
          · intro y₁ hy₁ y₂ hy₂ heq; have := Finset.mem_range.mp hy₁; have := Finset.mem_range.mp hy₂; omega
          · intro r hr; exact ⟨s - r, Finset.mem_range.mpr (by have := Finset.mem_range.mp hr; omega),
              by have := Finset.mem_range.mp hr; omega⟩
          · intro y hy
            have hy_le : y ≤ s := Nat.lt_succ_iff.mp (Finset.mem_range.mp hy)
            rw [Nat.sub_sub_self hy_le]; push_cast; ring
        rw [hrev]
        -- Terms with `r > dT` vanish because either `x.2 < r` (choose=0) or `x.2 > dT` (coeff=0)!
        have hvan : ∀ r, dT < r → (((x.2.choose r : ℕ) : E) * (p (Fin.last m)).coeff x.2) = 0 := by
          intro r hr
          by_cases hx2 : x.2 < r
          · rw [Nat.choose_eq_zero_of_lt hx2]; simp
          · rw [Polynomial.coeff_eq_zero_of_natDegree_lt (lt_of_le_of_lt (hp (Fin.last m)) (by omega)), mul_zero]
        refine Finset.sum_bij_ne_zero (fun r _ _ => r) ?_ ?_ ?_ ?_
        · intro r hr hne
          have hr_le : r ≤ dT := by
            by_contra hgt; push Not at hgt
            rw [hvan r hgt, mul_zero] at hne; exact hne rfl
          exact Finset.mem_range.mpr (Nat.lt_succ_of_le hr_le)
        · intro _ _ _ _ _ _ h; exact h
        · intro r hr hne
          have hrs : r ≤ s := by by_contra hgt; simp [hgt] at hne
          exact ⟨r, Finset.mem_range.mpr (Nat.lt_succ_of_le hrs), by rwa [if_pos hrs] at hne, rfl⟩
        · intro r hr _; rw [if_pos (Nat.lt_succ_iff.mp (Finset.mem_range.mp hr))]
      rw [Finset.sum_congr rfl hterm, Finset.sum_comm]
      refine Finset.sum_congr rfl fun r _ => by split_ifs <;> simp
    rw [hlhs]
    -- Apply IH for each `r ≤ min dT s` and match with splitting `f : Fin (m + 1) → Fin (dT + 1)` by `f (Fin.last m)`!
    let F_s := Finset.univ.filter (fun f : Fin (m + 1) → Fin (dT + 1) => ∑ q, (f q).1 = s)
    rw [show ∑ f ∈ F_s, (∏ q : Fin (m + 1), shiftP (f q).1 q).coeff h =
        ∑ r : Fin (dT + 1), ∑ f ∈ F_s.filter (fun f => f (Fin.last m) = r),
          (∏ q : Fin (m + 1), shiftP (f q).1 q).coeff h from by
      rw [← Finset.sum_biUnion (fun a _ b _ hab => Finset.disjoint_left.mpr fun f hfa hfb =>
        hab ((Finset.mem_filter.mp hfa).2.symm.trans (Finset.mem_filter.mp hfb).2))]
      congr 1; ext f; simp only [Finset.mem_biUnion, Finset.mem_univ, true_and, Finset.mem_filter]
      exact ⟨fun hf => ⟨f (Fin.last m), hf, rfl⟩, fun ⟨_, hf, _⟩ => hf⟩]
    rw [← Fin.sum_univ_eq_sum_range (fun r =>
      if hr : r ≤ s then
        ∑ x ∈ Finset.antidiagonal h,
          (((x.1.choose (s - r) : ℕ) : E) * (∏ q : Fin m, p' q).coeff x.1) *
          (((x.2.choose r : ℕ) : E) * (p (Fin.last m)).coeff x.2)
      else 0) (dT + 1)]
    refine Finset.sum_congr rfl fun r _ => ?_
    by_cases hr : r.1 ≤ s
    · rw [dif_pos hr]
      have hsub : ∀ x ∈ Finset.antidiagonal h,
          (((x.1.choose (s - r.1) : ℕ) : E) * (∏ q : Fin m, p' q).coeff x.1) *
            (((x.2.choose r.1 : ℕ) : E) * (p (Fin.last m)).coeff x.2) =
          (∑ f' ∈ Finset.univ.filter (fun f' : Fin m → Fin (dT + 1) => ∑ q, (f' q).1 = s - r.1),
            (∏ q : Fin m, shiftP (f' q).1 q.castSucc).coeff x.1) * (shiftP r.1 (Fin.last m)).coeff x.2 := fun x _ => by
        rw [ih p' hp' x.1 (s - r.1), hshift_coeff r.1 (Fin.last m) x.2]
      rw [Finset.sum_congr rfl hsub]
      simp_rw [Finset.sum_mul]
      rw [Finset.sum_comm]
      have hmul_sum : ∀ f' ∈ Finset.univ.filter (fun f' : Fin m → Fin (dT + 1) => ∑ q, (f' q).1 = s - r.1),
          ∑ x ∈ Finset.antidiagonal h,
            (∏ q : Fin m, shiftP (f' q).1 q.castSucc).coeff x.1 * (shiftP r.1 (Fin.last m)).coeff x.2 =
          ((∏ q : Fin m, shiftP (f' q).1 q.castSucc) * shiftP r.1 (Fin.last m)).coeff h := fun f' _ =>
        (Polynomial.coeff_mul _ _ h).symm
      rw [Finset.sum_congr rfl hmul_sum]
      refine Finset.sum_bij (fun f' _ => Fin.snoc f' r) ?_ ?_ ?_ ?_
      · intro f' hf'
        have hsum' := (Finset.mem_filter.mp hf').2
        refine Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩,
          Fin.snoc_last (α := fun _ => Fin (dT + 1)) r f'⟩
        rw [Fin.sum_univ_castSucc]; simp [Fin.snoc_castSucc, Fin.snoc_last, hsum', Nat.sub_add_cancel hr]
      · intro f₁ _ f₂ _ heq; funext q
        have := congrFun heq q.castSucc; simpa [Fin.snoc_castSucc] using this
      · intro f hf
        have hsum := (Finset.mem_filter.mp (Finset.mem_filter.mp hf).1).2
        have hlast : f (Fin.last m) = r := (Finset.mem_filter.mp hf).2
        rw [Fin.sum_univ_castSucc, hlast] at hsum
        refine ⟨fun q => f q.castSucc, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by dsimp only; omega⟩, ?_⟩
        funext q; refine Fin.lastCases ?_ ?_ q
        · simp [Fin.snoc_last, hlast]
        · intro i; simp [Fin.snoc_castSucc]
      · intro f' _
        rw [Fin.prod_univ_castSucc]; simp [Fin.snoc_castSucc, Fin.snoc_last]
    · rw [dif_neg hr]
      refine (Finset.sum_eq_zero fun f hf => ?_).symm
      exfalso
      have hsum := (Finset.mem_filter.mp (Finset.mem_filter.mp hf).1).2
      have hlast : f (Fin.last m) = r := (Finset.mem_filter.mp hf).2
      rw [Fin.sum_univ_castSucc, hlast] at hsum
      omega

private def unrollEquiv (a : ℕ) : ∀ m : ℕ, Fin (a ^ m) ≃ (Fin m → Fin a)
  | 0 =>
    { toFun := fun _ q => Fin.elim0 q
      invFun := fun _ => ⟨0, Nat.zero_lt_one⟩
      left_inv := fun i => Fin.ext (by have := i.2; simp only [pow_zero] at this; dsimp only; omega)
      right_inv := fun f => funext fun q => Fin.elim0 q }
  | m + 1 =>
    { toFun := fun i =>
        let p := finProdFinEquiv.symm (Fin.cast (Nat.pow_succ a m) i)
        Fin.snoc (α := fun _ => Fin a) (unrollEquiv a m p.1) p.2
      invFun := fun f =>
        Fin.cast (Nat.pow_succ a m).symm
          (finProdFinEquiv ((unrollEquiv a m).symm (fun q => f q.castSucc), f (Fin.last m)))
      left_inv := fun i => by
        dsimp only
        have h1 : (fun q : Fin m =>
            Fin.snoc (α := fun _ => Fin a)
              (unrollEquiv a m (finProdFinEquiv.symm (Fin.cast (Nat.pow_succ a m) i)).1)
              (finProdFinEquiv.symm (Fin.cast (Nat.pow_succ a m) i)).2 q.castSucc) =
            unrollEquiv a m (finProdFinEquiv.symm (Fin.cast (Nat.pow_succ a m) i)).1 := by
          funext q; exact Fin.snoc_castSucc _ _ q
        rw [h1, Equiv.symm_apply_apply, Fin.snoc_last, Prod.mk.eta, Equiv.apply_symm_apply]
        exact Fin.ext rfl
      right_inv := fun f => by
        dsimp only
        have hcast : Fin.cast (Nat.pow_succ a m) (Fin.cast (Nat.pow_succ a m).symm
            (finProdFinEquiv ((unrollEquiv a m).symm (fun q => f q.castSucc), f (Fin.last m)))) =
            finProdFinEquiv ((unrollEquiv a m).symm (fun q => f q.castSucc), f (Fin.last m)) :=
          Fin.ext rfl
        rw [hcast, Equiv.symm_apply_apply, Equiv.apply_symm_apply]
        funext q; refine Fin.lastCases ?_ ?_ q
        · exact Fin.snoc_last _ _
        · intro i; exact Fin.snoc_castSucc _ _ i }

private lemma bigKronCoord_eq_prod {d : ℕ} {A : Type} [CommSemiring A] {dims : Fin d → ℕ} :
    ∀ (m : ℕ) (B : Fin m → ((∀ s, Fin (dims s)) → A)) (idx : ∀ s, Fin (dims s ^ m)),
      bigKronCoord B idx = ∏ q : Fin m, B q (fun s => unrollEquiv (dims s) m (idx s) q)
  | 0, _, _ => by simp [bigKronCoord]
  | m + 1, B, idx => by
    change kronCoord (bigKronCoord (fun i => B i.castSucc)) (B (Fin.last m)) idx = _
    dsimp only [kronCoord]
    rw [bigKronCoord_eq_prod m (fun i => B i.castSucc), Fin.prod_univ_castSucc]
    congr 1
    · refine Finset.prod_congr rfl fun q _ => ?_
      congr 1; funext s
      have hcast : Fin.cast (Nat.pow_succ (dims s) m) (idx s) = idx s := Fin.ext rfl
      show unrollEquiv (dims s) m (finProdFinEquiv.symm (idx s)).1 q =
        Fin.snoc (α := fun _ => Fin (dims s))
          (unrollEquiv (dims s) m (finProdFinEquiv.symm (Fin.cast (Nat.pow_succ (dims s) m) (idx s))).1)
          (finProdFinEquiv.symm (Fin.cast (Nat.pow_succ (dims s) m) (idx s))).2 q.castSucc
      rw [Fin.snoc_castSucc, hcast]
    · congr 1; funext s
      have hcast : Fin.cast (Nat.pow_succ (dims s) m) (idx s) = idx s := Fin.ext rfl
      show (finProdFinEquiv.symm (idx s)).2 =
        Fin.snoc (α := fun _ => Fin (dims s))
          (unrollEquiv (dims s) m (finProdFinEquiv.symm (Fin.cast (Nat.pow_succ (dims s) m) (idx s))).1)
          (finProdFinEquiv.symm (Fin.cast (Nat.pow_succ (dims s) m) (idx s))).2 (Fin.last m)
      rw [Fin.snoc_last, hcast]

private lemma kronPowCoord_eq_prod {d : ℕ} {A : Type} [CommSemiring A] {dims : Fin d → ℕ}
    (c : (∀ s, Fin (dims s)) → A) (m : ℕ) (idx : ∀ s, Fin (dims s ^ m)) :
    kronPowCoord c m idx = ∏ q : Fin m, c (fun s => unrollEquiv (dims s) m (idx s) q) := by
  have heq : ∀ k : ℕ, kronPowCoord c k = bigKronCoord (fun _ : Fin k => c) := fun k => by
    induction k with
    | zero => rfl
    | succ k ih =>
      funext i
      change kronCoord (kronPowCoord c k) c i = kronCoord (bigKronCoord (fun _ : Fin k => c)) c i
      rw [ih]
  rw [heq m, bigKronCoord_eq_prod]

/-- Coordinate reindexing `Fin ((n₁ s * n₂ s) ^ m) ≃ Fin (n₁ s ^ m * n₂ s ^ m)`. -/
private def unrollKronEquiv {d : ℕ} {n₁ n₂ : Fin d → ℕ} (m : ℕ) (s : Fin d) :
    Fin ((n₁ s * n₂ s) ^ m) ≃ Fin (n₁ s ^ m * n₂ s ^ m) :=
  (unrollEquiv (n₁ s * n₂ s) m).trans
    ((Equiv.piCongrRight fun _ => finProdFinEquiv.symm).trans
      ((Equiv.arrowProdEquivProdArrow _ _ _).trans
        ((Equiv.prodCongr (unrollEquiv (n₁ s) m).symm (unrollEquiv (n₂ s) m).symm).trans
          finProdFinEquiv)))

section PolyMultMain

variable {E : Type} [Field E]
variable {d : ℕ} {hd : 1 < d} (H : ScalePrice E d hd)

private lemma equivCoord_kronPow_congr {A : Type} [CommSemiring A] {dims : Fin d → ℕ}
    (c : (∀ s, Fin (dims s)) → A) {a b : ℕ} (h : a = b) :
    EquivCoord (kronPowCoord c a) (kronPowCoord c b) := by
  subst h; exact equivCoord_refl _

private lemma bigKronCoord_normP_le (b : ℝ) {dims : Fin d → ℕ} {dT : ℕ}
    (B : Fin (dT + 1) → ((∀ s, Fin (dims s)) → Polynomial (E)))
    (C : ℝ) (hC1 : 1 ≤ C) (hCB : ∀ ℓ : Fin (dT + 1), normP H b dims (B ℓ) ≤ C) :
    ∀ (m : ℕ) (f : Fin m → Fin (dT + 1)),
      let m₀ := (Finset.univ.filter (fun q : Fin m => f q = 0)).card
      normP H b (fun s => dims s ^ m) (bigKronCoord (fun q => B (f q))) ≤
        normP H b (fun s => dims s ^ m₀) (kronPowCoord (B 0) m₀) * C ^ (m - m₀) := by
  have hstrong : ∀ (m : ℕ) (f : Fin m → Fin (dT + 1)),
      let m₀ := (Finset.univ.filter (fun q : Fin m => f q = 0)).card
      ∃ (tail : (∀ s, Fin (dims s ^ (m - m₀))) → Polynomial (E)),
        EquivCoord (bigKronCoord (fun q => B (f q))) (kronCoord (kronPowCoord (B 0) m₀) tail) ∧
        normP H b (fun s => dims s ^ (m - m₀)) tail ≤ C ^ (m - m₀) := by
    intro m; induction m with
    | zero =>
      intro f
      refine ⟨fun _ => 1, equivCoord_symm (equivCoord_kron_one_right _), ?_⟩
      have hnorm1 : normP H b (fun s => dims s ^ 0)
          (fun _ : ∀ s, Fin (dims s ^ 0) => (1 : Polynomial (E))) = 1 := by
        have hdeg0 : degBound (fun _ : ∀ s : Fin d, Fin (dims s ^ 0) => (1 : Polynomial (E))) = 0 := by
          refine le_antisymm (Finset.sup_le fun _ _ => by simp) (Nat.zero_le _)
        rw [normP, hdeg0, Finset.sum_range_one]
        simp only [Nat.cast_zero, mul_zero, zero_div, Real.exp_zero, one_mul, Polynomial.coeff_one_zero]
        have hiso := (oneObj_iso_coordTensor (K := E) (Nat.zero_lt_of_lt hd)).symm
        have hq := MME.TensorQ.toQ_eq_iff.mpr hiso
        have heq_idx : EquivCoord (fun _ : ∀ s : Fin d, Fin (dims s ^ 0) => (1 : E))
            (fun _ : ∀ _ : Fin d, Fin 1 => (1 : E)) :=
          ⟨fun s => finCongr (pow_zero _), fun _ => rfl⟩
        have hphi : phiE H (fun s => dims s ^ 0) (fun _ => 1) = phiE H (fun _ => 1) (fun _ => 1) :=
          le_antisymm (phiE_mono H (equivCoord_restrict (S := Set.univ) trivial trivial heq_idx))
            (phiE_mono H (equivCoord_restrict (S := Set.univ) trivial trivial (equivCoord_symm heq_idx)))
        rw [hphi, phiE, hq, ← MME.TensorQ.toQ_one, map_one]
      have hsub0 : (0 : ℕ) - (Finset.univ.filter (fun q : Fin 0 => f q = 0)).card = 0 := Nat.zero_sub _
      simp only [hsub0, pow_zero]
      exact le_of_eq hnorm1
    | succ m ih =>
      intro f
      let f' : Fin m → Fin (dT + 1) := fun q => f q.castSucc
      obtain ⟨tail, htail_eq, htail_norm⟩ := ih f'
      let m₀' := (Finset.univ.filter (fun q : Fin m => f' q = 0)).card
      have hm₀'_le : m₀' ≤ m := by
        simpa using Finset.card_filter_le (Finset.univ : Finset (Fin m)) (fun q => f' q = 0)
      let m₀ := (Finset.univ.filter (fun q : Fin (m + 1) => f q = 0)).card
      have hcard_split : m₀ = m₀' + if f (Fin.last m) = 0 then 1 else 0 := by
        have hbij : (Finset.univ.filter (fun q : Fin (m + 1) => f q = 0)).card =
            ((Finset.univ.filter (fun q : Fin m => f' q = 0)).image Fin.castSucc).card +
            (if f (Fin.last m) = 0 then 1 else 0) := by
          by_cases hl : f (Fin.last m) = 0
          · rw [if_pos hl]
            have hset : Finset.univ.filter (fun q : Fin (m + 1) => f q = 0) =
                insert (Fin.last m) ((Finset.univ.filter (fun q : Fin m => f' q = 0)).image Fin.castSucc) := by
              ext q; refine Fin.lastCases ?_ ?_ q
              · simp [hl]
              · intro i; simp [f', Fin.castSucc_ne_last]
            rw [hset, Finset.card_insert_of_notMem (by simp [Fin.castSucc_ne_last])]
          · rw [if_neg hl, add_zero]
            congr 1; ext q; refine Fin.lastCases ?_ ?_ q
            · simp [hl, Fin.castSucc_ne_last]
            · intro i; simp [f']
        dsimp only [m₀, m₀']
        rw [hbij, Finset.card_image_of_injective _ (Fin.castSucc_injective m)]
      by_cases hl : f (Fin.last m) = 0
      · have hm₀_eq : m₀ = m₀' + 1 := by rw [hcard_split, if_pos hl]
        have hsub_eq : m + 1 - m₀ = m - m₀' := by omega
        let tail1 : (∀ s, Fin (dims s ^ (m + 1 - m₀))) → Polynomial (E) :=
          fun idx => tail (fun s => Fin.cast (by change dims s ^ (m + 1 - m₀) = dims s ^ (m - m₀'); rw [hsub_eq]) (idx s))
        refine ⟨tail1, ?_, ?_⟩
        · have h1 : EquivCoord (bigKronCoord (fun q => B (f q)))
              (kronCoord (kronCoord (kronPowCoord (B 0) m₀') tail) (B 0)) := by
            show EquivCoord (kronCoord (bigKronCoord (fun q => B (f' q))) (B (f (Fin.last m)))) _
            rw [hl]
            exact equivCoord_kron htail_eq (equivCoord_refl (B 0))
          have h2 : EquivCoord (kronCoord (kronCoord (kronPowCoord (B 0) m₀') tail) (B 0))
              (kronCoord (kronCoord (kronPowCoord (B 0) m₀') (B 0)) tail) :=
            equivCoord_trans (equivCoord_kron_assoc _ _ _)
              (equivCoord_trans (equivCoord_kron (equivCoord_refl _) (equivCoord_kron_comm tail (B 0)))
                (equivCoord_symm (equivCoord_kron_assoc _ _ _)))
          have h3 : EquivCoord (kronCoord (kronPowCoord (B 0) m₀') (B 0))
              (kronPowCoord (B 0) m₀) := by
            change EquivCoord (kronPowCoord (B 0) (m₀' + 1)) (kronPowCoord (B 0) m₀)
            exact equivCoord_kronPow_congr (B 0) hm₀_eq.symm
          have h4 : EquivCoord tail tail1 :=
            ⟨fun s => finCongr (by change dims s ^ (m - m₀') = dims s ^ (m + 1 - m₀); rw [hsub_eq]),
              fun idx => by dsimp only [tail1]; congr 1⟩
          exact equivCoord_trans h1 (equivCoord_trans h2 (equivCoord_kron h3 h4))
        · have heq_tail : EquivCoord tail1 tail :=
            ⟨fun s => finCongr (by change dims s ^ (m + 1 - m₀) = dims s ^ (m - m₀'); rw [hsub_eq]),
              fun _ => rfl⟩
          rw [normP_equiv H b heq_tail, hsub_eq]
          exact htail_norm
      · have hm₀_eq : m₀ = m₀' := by rw [hcard_split, if_neg hl, add_zero]
        have hsub_eq : m + 1 - m₀ = (m - m₀') + 1 := by omega
        let tail' : (∀ s, Fin (dims s ^ (m + 1 - m₀))) → Polynomial (E) :=
          fun idx => kronCoord tail (B (f (Fin.last m)))
            (fun s => Fin.cast (by change dims s ^ (m + 1 - m₀) = dims s ^ (m - m₀') * dims s; rw [hsub_eq, pow_succ]) (idx s))
        refine ⟨tail', ?_, ?_⟩
        · have h1 : EquivCoord (bigKronCoord (fun q => B (f q)))
              (kronCoord (kronCoord (kronPowCoord (B 0) m₀') tail) (B (f (Fin.last m)))) :=
            equivCoord_kron htail_eq (equivCoord_refl _)
          have h2 := equivCoord_kron_assoc (kronPowCoord (B 0) m₀') tail (B (f (Fin.last m)))
          have h3 : EquivCoord (kronPowCoord (B 0) m₀') (kronPowCoord (B 0) m₀) :=
            equivCoord_kronPow_congr (B 0) hm₀_eq.symm
          have h4 : EquivCoord (kronCoord tail (B (f (Fin.last m)))) tail' :=
            ⟨fun s => finCongr (by change dims s ^ (m - m₀') * dims s = dims s ^ (m + 1 - m₀); rw [hsub_eq, pow_succ]),
              fun idx => by dsimp only [tail']; congr 1⟩
          exact equivCoord_trans h1 (equivCoord_trans h2 (equivCoord_kron h3 h4))
        · have heq_t : EquivCoord tail' (kronCoord tail (B (f (Fin.last m)))) :=
            ⟨fun s => finCongr (by change dims s ^ (m + 1 - m₀) = dims s ^ (m - m₀') * dims s; rw [hsub_eq, pow_succ]),
              fun _ => rfl⟩
          rw [normP_equiv H b heq_t, hsub_eq, pow_succ]
          exact le_trans (normP_kron H b tail (B (f (Fin.last m))))
            (mul_le_mul htail_norm (hCB (f (Fin.last m))) (normP_nonneg H b _ _) (by positivity))
  intro m f
  obtain ⟨tail, heq, hnorm⟩ := hstrong m f
  rw [normP_equiv H b heq]
  exact le_trans (normP_kron H b _ tail)
    (mul_le_mul_of_nonneg_left hnorm (normP_nonneg H b _ _))

/-- Exact binomial shift identity on coordinate tensors. -/
private lemma shift_kron_identity {n₁ n₂ : Fin d → ℕ}
    (T : (∀ s, Fin (n₁ s)) → Polynomial (E))
    (U : (∀ s, Fin (n₂ s)) → Polynomial (E)) :
    let dT := degBound T
    let T_shift (ℓ : Fin (dT + 1)) : (∀ s, Fin (n₁ s)) → Polynomial (E) :=
      fun idx => ∑ i ∈ Finset.range (dT + 1),
        Polynomial.C (((i.choose ℓ.1 : ℕ) : E) * (T idx).coeff i) * Polynomial.X ^ i
    let B (ℓ : Fin (dT + 1)) : (∀ s, Fin (n₁ s * n₂ s)) → Polynomial (E) :=
      kronCoord (T_shift ℓ) U
    ∀ (m k s : ℕ) (idx : ∀ s', Fin ((n₁ s' * n₂ s') ^ m)),
      ∑ h ∈ Finset.range (k + 1), ((h.choose s : ℕ) : E) *
        kronCoord (fun a => (kronPowCoord T m a).coeff h)
                  (fun c => (kronPowCoord U m c).coeff (k - h))
                  (fun s' => unrollKronEquiv (n₁ := n₁) (n₂ := n₂) m s' (idx s')) =
      ∑ f ∈ Finset.univ.filter (fun f : Fin m → Fin (dT + 1) => ∑ q, (f q).1 = s),
        (bigKronCoord (fun q => B (f q)) idx).coeff k := by
  intro dT T_shift B m k s idx
  let i₁ (q : Fin m) : ∀ s', Fin (n₁ s') := fun s' =>
    (finProdFinEquiv.symm (unrollEquiv (n₁ s' * n₂ s') m (idx s') q)).1
  let i₂ (q : Fin m) : ∀ s', Fin (n₂ s') := fun s' =>
    (finProdFinEquiv.symm (unrollEquiv (n₁ s' * n₂ s') m (idx s') q)).2
  have hT_eq : kronPowCoord T m (fun s' => (finProdFinEquiv.symm (unrollKronEquiv (n₁ := n₁) (n₂ := n₂) m s' (idx s'))).1) =
      ∏ q : Fin m, T (i₁ q) := by
    rw [kronPowCoord_eq_prod]
    refine Finset.prod_congr rfl fun q _ => ?_
    congr 1; funext s'; simp [unrollKronEquiv, i₁]
  have hU_eq : kronPowCoord U m (fun s' => (finProdFinEquiv.symm (unrollKronEquiv (n₁ := n₁) (n₂ := n₂) m s' (idx s'))).2) =
      ∏ q : Fin m, U (i₂ q) := by
    rw [kronPowCoord_eq_prod]
    refine Finset.prod_congr rfl fun q _ => ?_
    congr 1; funext s'; simp [unrollKronEquiv, i₂]
  have hB_eq : ∀ f : Fin m → Fin (dT + 1),
      bigKronCoord (fun q => B (f q)) idx =
      (∏ q : Fin m, T_shift (f q) (i₁ q)) * (∏ q : Fin m, U (i₂ q)) := fun f => by
    rw [bigKronCoord_eq_prod, ← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun q _ => rfl
  have hp_deg : ∀ q : Fin m, (T (i₁ q)).natDegree ≤ dT := fun q =>
    Finset.le_sup (f := fun i => (T i).natDegree) (Finset.mem_univ (i₁ q))
  have hmain : ∀ h ∈ Finset.range (k + 1),
      ((h.choose s : ℕ) : E) *
        kronCoord (fun a => (kronPowCoord T m a).coeff h)
                  (fun c => (kronPowCoord U m c).coeff (k - h))
                  (fun s' => unrollKronEquiv (n₁ := n₁) (n₂ := n₂) m s' (idx s')) =
      ∑ f ∈ Finset.univ.filter (fun f : Fin m → Fin (dT + 1) => ∑ q, (f q).1 = s),
        (∏ q : Fin m, T_shift (f q) (i₁ q)).coeff h * (∏ q : Fin m, U (i₂ q)).coeff (k - h) := by
    intro h _
    dsimp only [kronCoord]
    rw [hT_eq, hU_eq, ← mul_assoc]
    have hsc := shift_poly_binom_identity dT m (fun q => T (i₁ q)) hp_deg h s
    dsimp only at hsc
    rw [hsc, Finset.sum_mul]
  rw [Finset.sum_congr rfl hmain, Finset.sum_comm]
  refine Finset.sum_congr rfl fun f _ => ?_
  rw [hB_eq f, Polynomial.coeff_mul,
    Finset.Nat.sum_antidiagonal_eq_sum_range_succ
      (fun x y => (∏ q, T_shift (f q) (i₁ q)).coeff x * (∏ q, U (i₂ q)).coeff y) k]

/-- Degree bound for Kronecker powers of polynomial tensors. -/
private lemma degBound_kronPow_le {n : Fin d → ℕ}
    (T : (∀ s, Fin (n s)) → Polynomial (E)) (m : ℕ) :
    degBound (kronPowCoord T m) ≤ m * degBound T := by
  induction m with
  | zero =>
    refine Finset.sup_le fun idx _ => ?_
    have h1 : kronPowCoord T 0 idx = (1 : Polynomial (E)) := rfl
    rw [h1]; simp
  | succ m ih =>
    refine Finset.sup_le fun idx _ => ?_
    change (kronCoord (kronPowCoord T m) T idx).natDegree ≤ (m + 1) * degBound T
    dsimp only [kronCoord]
    calc _ ≤ _ + _ := Polynomial.natDegree_mul_le
      _ ≤ m * degBound T + degBound T := add_le_add
          (le_trans (Finset.le_sup (f := fun i => (kronPowCoord T m i).natDegree) (Finset.mem_univ _)) ih)
          (Finset.le_sup (f := fun i => (T i).natDegree) (Finset.mem_univ _))
      _ = (m + 1) * degBound T := by ring

/-- Exponential deficit bound away from slope `α` at a differentiability point `b`. -/
private lemma pPoly_kron_deficit {n₁ : Fin d → ℕ}
    {T : (∀ s, Fin (n₁ s)) → Polynomial (E)}
    (hT : ∃ idx, T idx ≠ 0)
    {b α η τ : ℝ} (hη0 : 0 < η) (hτ0 : 0 < τ)
    (hplus : pPoly H (b + τ) n₁ T ≤ pPoly H b n₁ T - α * τ + (η / 24) * τ)
    (hminus : pPoly H (b - τ) n₁ T ≤ pPoly H b n₁ T + α * τ + (η / 24) * τ)
    {m : ℕ} (hm1 : 1 ≤ m)
    (hm_Tp : H.scale * Real.log (normP H (b + τ) _ (kronPowCoord T m)) / (m : ℝ) < pPoly H (b + τ) n₁ T + η * τ / 24)
    (hm_Tm : H.scale * Real.log (normP H (b - τ) _ (kronPowCoord T m)) / (m : ℝ) < pPoly H (b - τ) n₁ T + η * τ / 24)
    {h : ℕ} (hh : h ≤ m * degBound T) (hfar : |(h : ℝ) / (m : ℝ) - α| > η / 6) :
    Real.exp (-b * (h : ℝ) / H.scale) * phiE H _ (fun idx => (kronPowCoord T m idx).coeff h) ≤
      Real.exp ((m : ℝ) * (pPoly H b n₁ T - η * τ / 24) / H.scale) := by
  let dT := degBound T
  let δ : ℝ := η * τ / 24
  have hm_pos : (0 : ℝ) < m := Nat.cast_pos.mpr hm1
  have hdegT_pow : degBound (kronPowCoord T m) ≤ m * dT := degBound_kronPow_le T m
  have hlogT_p : Real.exp (-(b + τ) * (h : ℝ) / H.scale) *
      phiE H _ (fun idx => (kronPowCoord T m idx).coeff h) ≤
      Real.exp ((m : ℝ) * (pPoly H (b + τ) n₁ T + δ) / H.scale) := by
    have h1 : Real.exp (-(b + τ) * (h : ℝ) / H.scale) *
        phiE H _ (fun idx => (kronPowCoord T m idx).coeff h) ≤
        normP H (b + τ) _ (kronPowCoord T m) := by
      rw [normP_eq_sum_of_ge H (b + τ) (kronPowCoord T m) (m * dT) hdegT_pow]
      exact Finset.single_le_sum (f := fun i : ℕ =>
        Real.exp (-(b + τ) * (i : ℝ) / H.scale) * phiE H _ (fun idx => (kronPowCoord T m idx).coeff i))
        (fun _ _ => mul_nonneg (le_of_lt (Real.exp_pos _)) (phiE_nonneg H _ _))
        (Finset.mem_range.mpr (Nat.lt_succ_of_le hh))
    refine le_trans h1 ?_
    rw [← Real.exp_log (normP_kronPow_pos H (b + τ) hT m)]
    apply Real.exp_le_exp.mpr
    have h2 : H.scale * Real.log (normP H (b + τ) _ (kronPowCoord T m)) < (m : ℝ) * (pPoly H (b + τ) n₁ T + δ) := by
      have := (div_lt_iff₀ hm_pos).mp hm_Tp; dsimp only [δ]; linarith
    exact le_of_lt ((lt_div_iff₀ H.scale_pos).mpr (by linarith))
  have hlogT_m : Real.exp (-(b - τ) * (h : ℝ) / H.scale) *
      phiE H _ (fun idx => (kronPowCoord T m idx).coeff h) ≤
      Real.exp ((m : ℝ) * (pPoly H (b - τ) n₁ T + δ) / H.scale) := by
    have h1 : Real.exp (-(b - τ) * (h : ℝ) / H.scale) *
        phiE H _ (fun idx => (kronPowCoord T m idx).coeff h) ≤
        normP H (b - τ) _ (kronPowCoord T m) := by
      rw [normP_eq_sum_of_ge H (b - τ) (kronPowCoord T m) (m * dT) hdegT_pow]
      exact Finset.single_le_sum (f := fun i : ℕ =>
        Real.exp (-(b - τ) * (i : ℝ) / H.scale) * phiE H _ (fun idx => (kronPowCoord T m idx).coeff i))
        (fun _ _ => mul_nonneg (le_of_lt (Real.exp_pos _)) (phiE_nonneg H _ _))
        (Finset.mem_range.mpr (Nat.lt_succ_of_le hh))
    refine le_trans h1 ?_
    rw [← Real.exp_log (normP_kronPow_pos H (b - τ) hT m)]
    apply Real.exp_le_exp.mpr
    have h2 : H.scale * Real.log (normP H (b - τ) _ (kronPowCoord T m)) < (m : ℝ) * (pPoly H (b - τ) n₁ T + δ) := by
      have := (div_lt_iff₀ hm_pos).mp hm_Tm; dsimp only [δ]; linarith
    exact le_of_lt ((lt_div_iff₀ H.scale_pos).mpr (by linarith))
  rcases lt_or_ge (η / 6) ((h : ℝ) / (m : ℝ) - α) with hgt | hle
  · have hshift : Real.exp (-b * (h : ℝ) / H.scale) * phiE H _ (fun idx => (kronPowCoord T m idx).coeff h) =
        Real.exp (-τ * (h : ℝ) / H.scale) *
          (Real.exp (-(b - τ) * (h : ℝ) / H.scale) * phiE H _ (fun idx => (kronPowCoord T m idx).coeff h)) := by
      rw [← mul_assoc, ← Real.exp_add]; congr 2; ring
    rw [hshift]
    calc Real.exp (-τ * (h : ℝ) / H.scale) * _
        ≤ Real.exp (-τ * (h : ℝ) / H.scale) *
            Real.exp ((m : ℝ) * (pPoly H (b - τ) n₁ T + δ) / H.scale) :=
          mul_le_mul_of_nonneg_left hlogT_m (le_of_lt (Real.exp_pos _))
      _ = Real.exp ((-τ * (h : ℝ) + (m : ℝ) * (pPoly H (b - τ) n₁ T + δ)) / H.scale) := by
          rw [← Real.exp_add, ← add_div]
      _ ≤ Real.exp ((m : ℝ) * (pPoly H b n₁ T - δ) / H.scale) := by
          apply Real.exp_le_exp.mpr
          refine div_le_div_of_nonneg_right ?_ (le_of_lt H.scale_pos)
          have hhm : (m : ℝ) * (α + η / 6) < (h : ℝ) := by
            have := (lt_div_iff₀ hm_pos).mp (show α + η / 6 < (h : ℝ) / (m : ℝ) by linarith)
            linarith
          have hτ_ineq : τ * ((m : ℝ) * (α + η / 6)) < τ * (h : ℝ) := by nlinarith
          have hmul_m : (m : ℝ) * pPoly H (b - τ) n₁ T ≤ (m : ℝ) * (pPoly H b n₁ T + α * τ + (η / 24) * τ) :=
            mul_le_mul_of_nonneg_left hminus (le_of_lt hm_pos)
          have hpos_m : 0 < (m : ℝ) * (η * τ / 24) := by positivity
          have heq1 : τ * ((m : ℝ) * (α + η / 6)) = (m : ℝ) * (α * τ) + 4 * ((m : ℝ) * (η * τ / 24)) := by ring
          have heq2 : (m : ℝ) * (pPoly H b n₁ T + α * τ + (η / 24) * τ) =
              (m : ℝ) * pPoly H b n₁ T + (m : ℝ) * (α * τ) + (m : ℝ) * (η * τ / 24) := by ring
          have heq3 : (m : ℝ) * (pPoly H (b - τ) n₁ T + δ) =
              (m : ℝ) * pPoly H (b - τ) n₁ T + (m : ℝ) * (η * τ / 24) := by dsimp only [δ]; ring
          have heq4 : (m : ℝ) * (pPoly H b n₁ T - δ) =
              (m : ℝ) * pPoly H b n₁ T - (m : ℝ) * (η * τ / 24) := by dsimp only [δ]; ring
          rw [heq1] at hτ_ineq; rw [heq2] at hmul_m; rw [heq3, heq4]
          linarith
  · have hlt' : α - (h : ℝ) / (m : ℝ) > η / 6 := by
      rcases le_or_gt 0 ((h : ℝ) / (m : ℝ) - α) with hnn | hneg
      · rw [abs_of_nonneg hnn] at hfar; linarith
      · rw [abs_of_neg hneg] at hfar; linarith
    have hshift : Real.exp (-b * (h : ℝ) / H.scale) * phiE H _ (fun idx => (kronPowCoord T m idx).coeff h) =
        Real.exp (τ * (h : ℝ) / H.scale) *
          (Real.exp (-(b + τ) * (h : ℝ) / H.scale) * phiE H _ (fun idx => (kronPowCoord T m idx).coeff h)) := by
      rw [← mul_assoc, ← Real.exp_add]; congr 2; ring
    rw [hshift]
    calc Real.exp (τ * (h : ℝ) / H.scale) * _
        ≤ Real.exp (τ * (h : ℝ) / H.scale) *
            Real.exp ((m : ℝ) * (pPoly H (b + τ) n₁ T + δ) / H.scale) :=
          mul_le_mul_of_nonneg_left hlogT_p (le_of_lt (Real.exp_pos _))
      _ = Real.exp ((τ * (h : ℝ) + (m : ℝ) * (pPoly H (b + τ) n₁ T + δ)) / H.scale) := by
          rw [← Real.exp_add, ← add_div]
      _ ≤ Real.exp ((m : ℝ) * (pPoly H b n₁ T - δ) / H.scale) := by
          apply Real.exp_le_exp.mpr
          refine div_le_div_of_nonneg_right ?_ (le_of_lt H.scale_pos)
          have hhm : (h : ℝ) < (m : ℝ) * (α - η / 6) := by
            have := (div_lt_iff₀ hm_pos).mp (show (h : ℝ) / (m : ℝ) < α - η / 6 by linarith)
            linarith
          have hτ_ineq : τ * (h : ℝ) < τ * ((m : ℝ) * (α - η / 6)) := by nlinarith
          have hmul_m : (m : ℝ) * pPoly H (b + τ) n₁ T ≤ (m : ℝ) * (pPoly H b n₁ T - α * τ + (η / 24) * τ) :=
            mul_le_mul_of_nonneg_left hplus (le_of_lt hm_pos)
          have hpos_m : 0 < (m : ℝ) * (η * τ / 24) := by positivity
          have heq1 : τ * ((m : ℝ) * (α - η / 6)) = (m : ℝ) * (α * τ) - 4 * ((m : ℝ) * (η * τ / 24)) := by ring
          have heq2 : (m : ℝ) * (pPoly H b n₁ T - α * τ + (η / 24) * τ) =
              (m : ℝ) * pPoly H b n₁ T - (m : ℝ) * (α * τ) + (m : ℝ) * (η * τ / 24) := by ring
          have heq3 : (m : ℝ) * (pPoly H (b + τ) n₁ T + δ) =
              (m : ℝ) * pPoly H (b + τ) n₁ T + (m : ℝ) * (η * τ / 24) := by dsimp only [δ]; ring
          have heq4 : (m : ℝ) * (pPoly H b n₁ T - δ) =
              (m : ℝ) * pPoly H b n₁ T - (m : ℝ) * (η * τ / 24) := by dsimp only [δ]; ring
          rw [heq1] at hτ_ineq; rw [heq2] at hmul_m; rw [heq3, heq4]
          linarith

/-- Algebraic binomial-matrix isolation step on `phiE`: isolates `P_term i_m` from `W s` and the outside sum. -/
private lemma pPoly_kron_isolate_alg {n₁ n₂ : Fin d → ℕ}
    (T : (∀ s, Fin (n₁ s)) → Polynomial (E))
    (U : (∀ s, Fin (n₂ s)) → Polynomial (E))
    (b : ℝ) (m i_m j_m h₀ h₁ : ℕ) (him_ge : h₀ ≤ i_m) (him_le : i_m ≤ h₁) :
    let k := i_m + j_m
    let μ := h₁ - h₀ + 1
    let termT (h : ℕ) : ℝ := Real.exp (-b * (h : ℝ) / H.scale) *
      phiE H _ (fun idx => (kronPowCoord T m idx).coeff h)
    let termU (j : ℕ) : ℝ := Real.exp (-b * (j : ℝ) / H.scale) *
      phiE H _ (fun idx => (kronPowCoord U m idx).coeff j)
    let out_fin : Finset ℕ := (Finset.range (k + 1)).filter (fun h => ¬ (h₀ ≤ h ∧ h ≤ h₁))
    termT i_m * termU j_m ≤
      (∑ s : Fin μ, Real.exp (-b * (k : ℝ) / H.scale) *
        phiE H _ (fun idx => ∑ h ∈ Finset.range (k + 1), ((h.choose s.1 : ℕ) : E) *
          kronCoord (fun a => (kronPowCoord T m a).coeff h)
                    (fun c => (kronPowCoord U m c).coeff (k - h))
                    (fun s' => unrollKronEquiv (n₁ := n₁) (n₂ := n₂) m s' (idx s')))) +
      (∑ h ∈ out_fin, termT h * termU (k - h)) := by
  intro k μ termT termU out_fin
  have him_lt : i_m - h₀ < μ := by dsimp only [μ]; omega
  let r_idx : Fin μ := ⟨i_m - h₀, him_lt⟩
  obtain ⟨γ_coeff, hγ_iso⟩ := binomial_matrix_isolate (E) h₀ μ r_idx
  let W (s : Fin μ) : (∀ s', Fin ((n₁ s' * n₂ s') ^ m)) → E :=
    fun idx => ∑ h ∈ Finset.range (k + 1), ((h.choose s.1 : ℕ) : E) *
      kronCoord (fun a => (kronPowCoord T m a).coeff h)
                (fun c => (kronPowCoord U m c).coeff (k - h))
                (fun s' => unrollKronEquiv (n₁ := n₁) (n₂ := n₂) m s' (idx s'))
  let P_term (h : ℕ) : (∀ s', Fin ((n₁ s' * n₂ s') ^ m)) → E :=
    fun idx => kronCoord (fun a => (kronPowCoord T m a).coeff h)
                         (fun c => (kronPowCoord U m c).coeff (k - h))
                         (fun s' => unrollKronEquiv (n₁ := n₁) (n₂ := n₂) m s' (idx s'))
  have hphi_Pterm : ∀ h : ℕ, phiE H _ (P_term h) =
      phiE H _ (fun a => (kronPowCoord T m a).coeff h) *
      phiE H _ (fun c => (kronPowCoord U m c).coeff (k - h)) := fun h => by
    have heq : EquivCoord (P_term h)
        (kronCoord (fun a => (kronPowCoord T m a).coeff h)
                   (fun c => (kronPowCoord U m c).coeff (k - h))) :=
      ⟨unrollKronEquiv (n₁ := n₁) (n₂ := n₂) m, fun _ => rfl⟩
    have h1 : phiE H _ (P_term h) = phiE H _
        (kronCoord (fun a => (kronPowCoord T m a).coeff h)
                   (fun c => (kronPowCoord U m c).coeff (k - h))) :=
      le_antisymm
        (phiE_mono H (equivCoord_restrict (S := Set.univ) trivial trivial heq))
        (phiE_mono H (equivCoord_restrict (S := Set.univ) trivial trivial (equivCoord_symm heq)))
    rw [h1, phiE_kron H]
  let I_fin : Finset ℕ := (Finset.range (k + 1)).filter (fun h => h₀ ≤ h ∧ h ≤ h₁)
  have hisolate_eq : ∀ idx,
      P_term i_m idx =
      (∑ s : Fin μ, γ_coeff s * W s idx) +
      (∑ h ∈ out_fin, (-(∑ s : Fin μ, γ_coeff s * ((h.choose s.1 : ℕ) : E))) * P_term h idx) := by
    intro idx
    have hsumW : ∑ s : Fin μ, γ_coeff s * W s idx =
        ∑ h ∈ Finset.range (k + 1),
          (∑ s : Fin μ, γ_coeff s * ((h.choose s.1 : ℕ) : E)) * P_term h idx := by
      dsimp only [W, P_term]
      simp_rw [Finset.mul_sum]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun h _ => ?_
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun s _ => by ring
    rw [hsumW, ← Finset.sum_filter_add_sum_filter_not (Finset.range (k + 1)) (fun h => h₀ ≤ h ∧ h ≤ h₁)]
    have hI_eq : ∑ h ∈ I_fin, (∑ s : Fin μ, γ_coeff s * ((h.choose s.1 : ℕ) : E)) * P_term h idx =
        P_term i_m idx := by
      have him_I : i_m ∈ I_fin := Finset.mem_filter.mpr
        ⟨Finset.mem_range.mpr (by dsimp only [k]; omega), him_ge, him_le⟩
      rw [Finset.sum_eq_single i_m]
      · have h := hγ_iso r_idx
        simp only [r_idx, Nat.add_sub_of_le him_ge, ↓reduceIte] at h
        rw [h, one_mul]
      · intro h hmem hne
        have hh := (Finset.mem_filter.mp hmem).2
        let a_idx : Fin μ := ⟨h - h₀, by dsimp only [μ]; omega⟩
        have ha_ne : a_idx ≠ r_idx := by
          intro heq; apply hne
          have hval := congrArg Fin.val heq
          dsimp only [a_idx, r_idx] at hval; omega
        have h0 := hγ_iso a_idx
        rw [if_neg ha_ne] at h0
        have hadd : h₀ + a_idx.1 = h := Nat.add_sub_of_le hh.1
        rw [hadd] at h0; rw [h0, zero_mul]
      · intro h; exact absurd him_I h
    dsimp only [I_fin, out_fin] at hI_eq ⊢
    rw [hI_eq, add_assoc]
    have hcancel : ∑ h ∈ Finset.filter (fun h => ¬(h₀ ≤ h ∧ h ≤ h₁)) (Finset.range (k + 1)),
          (∑ s : Fin μ, γ_coeff s * ((h.choose s.1 : ℕ) : E)) * P_term h idx +
        ∑ h ∈ Finset.filter (fun h => ¬(h₀ ≤ h ∧ h ≤ h₁)) (Finset.range (k + 1)),
          (-(∑ s : Fin μ, γ_coeff s * ((h.choose s.1 : ℕ) : E))) * P_term h idx = 0 := by
      rw [← Finset.sum_add_distrib]
      exact Finset.sum_eq_zero fun h _ => by ring
    rw [hcancel, add_zero]
  have hlhs_eq : termT i_m * termU j_m =
      Real.exp (-b * (k : ℝ) / H.scale) * phiE H _ (P_term i_m) := by
    rw [hphi_Pterm i_m, show k - i_m = j_m by dsimp only [k]; omega]
    dsimp only [termT, termU]
    have hexp : Real.exp (-b * (k : ℝ) / H.scale) =
        Real.exp (-b * (i_m : ℝ) / H.scale) * Real.exp (-b * (j_m : ℝ) / H.scale) := by
      rw [← Real.exp_add]; congr 1; dsimp only [k]; push_cast; ring
    rw [hexp]; ring
  rw [hlhs_eq]
  have hphi_le : phiE H _ (P_term i_m) ≤
      (∑ s : Fin μ, phiE H _ (W s)) + (∑ h ∈ out_fin, phiE H _ (P_term h)) := by
    have hfun : P_term i_m = fun idx =>
        (∑ s : Fin μ, γ_coeff s * W s idx) +
        (∑ h ∈ out_fin, (-(∑ s : Fin μ, γ_coeff s * ((h.choose s.1 : ℕ) : E))) * P_term h idx) :=
      funext hisolate_eq
    rw [hfun]
    refine le_trans (phiE_add_le H _ _) (add_le_add ?_ ?_)
    · exact le_trans (phiE_sum_le H _ _) (Finset.sum_le_sum fun s _ => phiE_smul_le H _ _)
    · exact le_trans (phiE_sum_le H _ _) (Finset.sum_le_sum fun h _ => phiE_smul_le H _ _)
  have hmul := mul_le_mul_of_nonneg_left hphi_le (le_of_lt (Real.exp_pos (-b * (k : ℝ) / H.scale)))
  rw [mul_add, Finset.mul_sum, Finset.mul_sum] at hmul
  refine le_trans hmul (add_le_add (le_refl _) (Finset.sum_le_sum fun h hh => ?_))
  have hhk : h ≤ k := Nat.lt_succ_iff.mp (Finset.mem_range.mp (Finset.mem_filter.mp hh).1)
  rw [hphi_Pterm h]
  dsimp only [termT, termU]
  have hexp : Real.exp (-b * (k : ℝ) / H.scale) =
      Real.exp (-b * (h : ℝ) / H.scale) * Real.exp (-b * ((k - h : ℕ) : ℝ) / H.scale) := by
    rw [← Real.exp_add]; congr 1
    rw [Nat.cast_sub hhk]; ring
  rw [hexp]; ring_nf; exact le_refl _

/-- Step 1 of the multiplicativity estimate at a differentiability point:
binomial isolation + exponential tail suppression gives
`(1/2) * termT i_m * termU j_m ≤ ∑ s : Fin μ, exp(-b * k / D) * phiE (W s)`. -/
private lemma pPoly_kron_isolate_bound {n₁ n₂ : Fin d → ℕ}
    {T : (∀ s, Fin (n₁ s)) → Polynomial (E)}
    {U : (∀ s, Fin (n₂ s)) → Polynomial (E)}
    (hT : ∃ idx, T idx ≠ 0) (hU : ∃ idx, U idx ≠ 0)
    {b α η τ : ℝ} (hη0 : 0 < η) (hτ0 : 0 < τ)
    (hplus : pPoly H (b + τ) n₁ T ≤ pPoly H b n₁ T - α * τ + (η / 24) * τ)
    (hminus : pPoly H (b - τ) n₁ T ≤ pPoly H b n₁ T + α * τ + (η / 24) * τ)
    {m : ℕ} (hm1 : 1 ≤ m)
    (hm_T : |H.scale * Real.log (normP H b _ (kronPowCoord T m)) / (m : ℝ) - pPoly H b n₁ T| < (η * τ / 24) / 4)
    (hm_Tp : H.scale * Real.log (normP H (b + τ) _ (kronPowCoord T m)) / (m : ℝ) < pPoly H (b + τ) n₁ T + η * τ / 24)
    (hm_Tm : H.scale * Real.log (normP H (b - τ) _ (kronPowCoord T m)) / (m : ℝ) < pPoly H (b - τ) n₁ T + η * τ / 24)
    (hm_log : H.scale * Real.log (2 * ((m : ℝ) * (degBound T + degBound U + 2) + 2) ^ 3) / (m : ℝ) < (η * τ / 24) / 4)
    (hm_eta : (1 : ℝ) ≤ η * (m : ℝ) / 6) :
    ∃ (k μ : ℕ), 0 < μ ∧ (μ : ℝ) ≤ η * (m : ℝ) ∧
      normP H b _ (kronPowCoord T m) * normP H b _ (kronPowCoord U m) ≤
        2 * ((m * degBound T + 1 : ℕ) : ℝ) * ((m * degBound U + 1 : ℕ) : ℝ) *
        ∑ s : Fin μ, Real.exp (-b * (k : ℝ) / H.scale) *
          phiE H _ (fun idx => ∑ h ∈ Finset.range (k + 1), ((h.choose s.1 : ℕ) : E) *
            kronCoord (fun a => (kronPowCoord T m a).coeff h)
                      (fun c => (kronPowCoord U m c).coeff (k - h))
                      (fun s' => unrollKronEquiv (n₁ := n₁) (n₂ := n₂) m s' (idx s'))) := by
  let dT := degBound T
  let dU := degBound U
  let δ : ℝ := η * τ / 24
  have hδ0 : 0 < δ := by positivity
  have hm_pos : (0 : ℝ) < m := Nat.cast_pos.mpr hm1
  have hdegT_pow : degBound (kronPowCoord T m) ≤ m * dT := degBound_kronPow_le T m
  have hdegU_pow : degBound (kronPowCoord U m) ≤ m * dU := degBound_kronPow_le U m
  let termT (h : ℕ) : ℝ := Real.exp (-b * (h : ℝ) / H.scale) *
    phiE H _ (fun idx => (kronPowCoord T m idx).coeff h)
  let termU (j : ℕ) : ℝ := Real.exp (-b * (j : ℝ) / H.scale) *
    phiE H _ (fun idx => (kronPowCoord U m idx).coeff j)
  obtain ⟨i_m, hi_m_mem, hi_m_max⟩ := Finset.exists_max_image (Finset.range (m * dT + 1)) termT
    ⟨0, Finset.mem_range.mpr (Nat.zero_lt_succ _)⟩
  obtain ⟨j_m, hj_m_mem, hj_m_max⟩ := Finset.exists_max_image (Finset.range (m * dU + 1)) termU
    ⟨0, Finset.mem_range.mpr (Nat.zero_lt_succ _)⟩
  have hi_m_le : i_m ≤ m * dT := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi_m_mem)
  have hnormT_le : normP H b _ (kronPowCoord T m) ≤ ((m * dT + 1 : ℕ) : ℝ) * termT i_m := by
    rw [normP_eq_sum_of_ge H b (kronPowCoord T m) (m * dT) hdegT_pow]
    calc ∑ h ∈ Finset.range (m * dT + 1), termT h
        ≤ ∑ _h ∈ Finset.range (m * dT + 1), termT i_m := Finset.sum_le_sum hi_m_max
      _ = ((m * dT + 1 : ℕ) : ℝ) * termT i_m := by simp
  have hnormU_le : normP H b _ (kronPowCoord U m) ≤ ((m * dU + 1 : ℕ) : ℝ) * termU j_m := by
    rw [normP_eq_sum_of_ge H b (kronPowCoord U m) (m * dU) hdegU_pow]
    calc ∑ j ∈ Finset.range (m * dU + 1), termU j
        ≤ ∑ _j ∈ Finset.range (m * dU + 1), termU j_m := Finset.sum_le_sum hj_m_max
      _ = ((m * dU + 1 : ℕ) : ℝ) * termU j_m := by simp
  have htermT_pos : 0 < termT i_m := by
    have hpos := normP_kronPow_pos H b hT m
    have hfac : (0 : ℝ) < ((m * dT + 1 : ℕ) : ℝ) := by positivity
    nlinarith only [hpos, hfac, hnormT_le]
  have htermU_pos : 0 < termU j_m := by
    have hpos := normP_kronPow_pos H b hU m
    have hfac : (0 : ℝ) < ((m * dU + 1 : ℕ) : ℝ) := by positivity
    nlinarith only [hpos, hfac, hnormU_le]
  have hdeficit : ∀ h : ℕ, h ≤ m * dT → |(h : ℝ) / (m : ℝ) - α| > η / 6 →
      termT h ≤ Real.exp ((m : ℝ) * (pPoly H b n₁ T - δ) / H.scale) := fun h hh hfar =>
    pPoly_kron_deficit H hT hη0 hτ0 hplus hminus hm1 hm_Tp hm_Tm hh hfar
  have him_lower : Real.exp ((m : ℝ) * (pPoly H b n₁ T - δ / 2) / H.scale) < termT i_m := by
    have h1 : pPoly H b n₁ T - δ / 4 < H.scale * Real.log (normP H b _ (kronPowCoord T m)) / (m : ℝ) := by
      rw [abs_lt] at hm_T; dsimp only [δ]; linarith
    have h2 : ((m * dT + 1 : ℕ) : ℝ) ≤ 2 * ((m : ℝ) * (dT + dU + 2) + 2) ^ 3 := by
      set B_poly := (m : ℝ) * (dT + dU + 2) + 2
      have hbase : ((m * dT + 1 : ℕ) : ℝ) ≤ B_poly := by
        dsimp only [B_poly]; push_cast
        have hmu : (0 : ℝ) ≤ (m : ℝ) * ((dU : ℝ) + 2) := by positivity
        linarith
      have hge1 : (1 : ℝ) ≤ B_poly := by
        dsimp only [B_poly]
        have : (0 : ℝ) ≤ (m : ℝ) * (dT + dU + 2) := by positivity
        linarith
      have hB_le : B_poly ≤ B_poly ^ 3 := by
        have hsq : B_poly ≤ B_poly ^ 2 := by nlinarith only [hge1]
        nlinarith only [hge1, hsq]
      linarith
    have h3 : Real.log ((m * dT + 1 : ℕ) : ℝ) ≤ Real.log (2 * ((m : ℝ) * (dT + dU + 2) + 2) ^ 3) :=
      Real.log_le_log (by positivity) h2
    have hlog_norm := Real.log_le_log (normP_kronPow_pos H b hT m) hnormT_le
    rw [Real.log_mul (by positivity) (ne_of_gt htermT_pos)] at hlog_norm
    have hmul1 : (m : ℝ) * (pPoly H b n₁ T - δ / 4) < H.scale * Real.log (normP H b _ (kronPowCoord T m)) := by
      have := (lt_div_iff₀ hm_pos).mp h1; linarith
    have hmul2 : H.scale * Real.log ((m * dT + 1 : ℕ) : ℝ) < (m : ℝ) * (δ / 4) := by
      have h4 : H.scale * Real.log (2 * ((m : ℝ) * (dT + dU + 2) + 2) ^ 3) < (m : ℝ) * (δ / 4) := by
        have := (div_lt_iff₀ hm_pos).mp hm_log; dsimp only [δ, dT, dU] at *; linarith
      have := mul_le_mul_of_nonneg_left h3 (le_of_lt H.scale_pos)
      linarith
    have hterm_log : (m : ℝ) * (pPoly H b n₁ T - δ / 2) / H.scale < Real.log (termT i_m) := by
      rw [div_lt_iff₀ H.scale_pos]
      have := mul_le_mul_of_nonneg_left hlog_norm (le_of_lt H.scale_pos)
      linarith
    rw [← Real.exp_log htermT_pos]
    exact Real.exp_lt_exp.mpr hterm_log
  have him_close : |(i_m : ℝ) / (m : ℝ) - α| ≤ η / 6 := by
    by_contra hfar; push Not at hfar
    have hdef := hdeficit i_m hi_m_le hfar
    have hlt : Real.exp ((m : ℝ) * (pPoly H b n₁ T - δ) / H.scale) <
        Real.exp ((m : ℝ) * (pPoly H b n₁ T - δ / 2) / H.scale) :=
      Real.exp_lt_exp.mpr (div_lt_div_of_pos_right (by nlinarith only [hm_pos, hδ0]) H.scale_pos)
    linarith
  let rad : ℕ := Nat.floor (η * (m : ℝ) / 3)
  have hrad_le : (rad : ℝ) ≤ η * (m : ℝ) / 3 := Nat.floor_le (by positivity)
  let h₀ : ℕ := i_m - rad
  let h₁ : ℕ := i_m + rad
  let μ : ℕ := h₁ - h₀ + 1
  have hμ_le : (μ : ℝ) ≤ η * (m : ℝ) := by
    have hμ_nat : μ ≤ 2 * rad + 1 := by dsimp only [μ, h₁, h₀]; omega
    have h1 : (μ : ℝ) ≤ 2 * (rad : ℝ) + 1 := by exact_mod_cast hμ_nat
    linarith
  have hμ_pos : 0 < μ := by dsimp only [μ]; omega
  have him_ge : h₀ ≤ i_m := Nat.sub_le i_m rad
  have him_le_h1 : i_m ≤ h₁ := by dsimp only [h₁]; omega
  let k : ℕ := i_m + j_m
  let out_fin : Finset ℕ := (Finset.range (k + 1)).filter (fun h => ¬ (h₀ ≤ h ∧ h ≤ h₁))
  have hphi_split := pPoly_kron_isolate_alg H T U b m i_m j_m h₀ h₁ him_ge him_le_h1
  have hout_le : ∑ h ∈ out_fin, termT h * termU (k - h) ≤ (1 / 2) * (termT i_m * termU j_m) := by
    have heach : ∀ h ∈ out_fin, termT h * termU (k - h) ≤
        Real.exp ((m : ℝ) * (pPoly H b n₁ T - δ) / H.scale) * termU j_m := by
      intro h hh
      have hnot : ¬ (h₀ ≤ h ∧ h ≤ h₁) := (Finset.mem_filter.mp hh).2
      by_cases hhT : h ≤ m * dT
      · have hfar : |(h : ℝ) / (m : ℝ) - α| > η / 6 := by
          have hdist_r : (rad : ℝ) + 1 ≤ |(h : ℝ) - (i_m : ℝ)| := by
            rcases lt_or_ge h h₀ with hlt | hge
            · have hnat : rad + 1 ≤ i_m - h := by dsimp only [h₀] at hlt; omega
              have hle_i : h ≤ i_m := by omega
              have hr : ((rad + 1 : ℕ) : ℝ) ≤ ((i_m - h : ℕ) : ℝ) := by exact_mod_cast hnat
              rw [Nat.cast_add, Nat.cast_one, Nat.cast_sub hle_i] at hr
              rw [abs_of_nonpos (by linarith)]; linarith
            · have hgt : h₁ < h := by omega
              have hnat : rad + 1 ≤ h - i_m := by dsimp only [h₁] at hgt; omega
              have hle_h : i_m ≤ h := by omega
              have hr : ((rad + 1 : ℕ) : ℝ) ≤ ((h - i_m : ℕ) : ℝ) := by exact_mod_cast hnat
              rw [Nat.cast_add, Nat.cast_one, Nat.cast_sub hle_h] at hr
              rw [abs_of_nonneg (by linarith)]; linarith
          have hrad_gt : η * (m : ℝ) / 3 < (rad : ℝ) + 1 := Nat.lt_floor_add_one (η * (m : ℝ) / 3)
          have hdiv : η / 3 < |(h : ℝ) / (m : ℝ) - (i_m : ℝ) / (m : ℝ)| := by
            rw [← sub_div, abs_div, abs_of_pos hm_pos, lt_div_iff₀ hm_pos]; linarith
          have htri : |(h : ℝ) / (m : ℝ) - (i_m : ℝ) / (m : ℝ)| ≤
              |(h : ℝ) / (m : ℝ) - α| + |(i_m : ℝ) / (m : ℝ) - α| := by
            have := abs_sub_le ((h : ℝ) / (m : ℝ)) α ((i_m : ℝ) / (m : ℝ))
            rw [abs_sub_comm α ((i_m : ℝ) / (m : ℝ))] at this; exact this
          linarith
        have hT_le := hdeficit h hhT hfar
        have hU_le : termU (k - h) ≤ termU j_m := by
          by_cases hkh : k - h ≤ m * dU
          · exact hj_m_max (k - h) (Finset.mem_range.mpr (Nat.lt_succ_of_le hkh))
          · have h0 : ∀ idx, (kronPowCoord U m idx).coeff (k - h) = 0 := fun idx =>
              Polynomial.coeff_eq_zero_of_natDegree_lt
                (lt_of_le_of_lt (le_trans (Finset.le_sup (f := fun i => (kronPowCoord U m i).natDegree) (Finset.mem_univ idx))
                  hdegU_pow) (by omega))
            dsimp only [termU]; rw [phiE_eq_zero_of_zero H h0, mul_zero]; exact le_of_lt htermU_pos
        exact mul_le_mul hT_le hU_le (mul_nonneg (le_of_lt (Real.exp_pos _)) (phiE_nonneg H _ _))
          (le_of_lt (Real.exp_pos _))
      · have h0 : ∀ idx, (kronPowCoord T m idx).coeff h = 0 := fun idx =>
          Polynomial.coeff_eq_zero_of_natDegree_lt
            (lt_of_le_of_lt (le_trans (Finset.le_sup (f := fun i => (kronPowCoord T m i).natDegree) (Finset.mem_univ idx))
              hdegT_pow) (by omega))
        have ht0 : termT h = 0 := by dsimp only [termT]; rw [phiE_eq_zero_of_zero H h0, mul_zero]
        rw [ht0, zero_mul]
        exact mul_nonneg (le_of_lt (Real.exp_pos _)) (le_of_lt htermU_pos)
    calc ∑ h ∈ out_fin, termT h * termU (k - h)
        ≤ ∑ _h ∈ out_fin, Real.exp ((m : ℝ) * (pPoly H b n₁ T - δ) / H.scale) * termU j_m :=
          Finset.sum_le_sum heach
      _ = (out_fin.card : ℝ) * (Real.exp ((m : ℝ) * (pPoly H b n₁ T - δ) / H.scale) * termU j_m) := by simp
      _ ≤ (1 / 2) * (termT i_m * termU j_m) := by
          have hk_le : k ≤ m * dT + m * dU := by
            have hj_m_le : j_m ≤ m * dU := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj_m_mem)
            dsimp only [k]; omega
          have hcard : (out_fin.card : ℝ) ≤ ((m * dT + m * dU + 1 : ℕ) : ℝ) := by
            exact_mod_cast le_trans (Finset.card_filter_le _ _) (by rw [Finset.card_range]; omega)
          have hcard_exp : 2 * (out_fin.card : ℝ) ≤ Real.exp ((m : ℝ) * (δ / 2) / H.scale) := by
            have hle1 : 2 * (out_fin.card : ℝ) ≤ 2 * ((m : ℝ) * (dT + dU + 2) + 2) ^ 3 := by
              set B_poly := (m : ℝ) * (dT + dU + 2) + 2
              have hbase : ((m * dT + m * dU + 1 : ℕ) : ℝ) ≤ B_poly := by
                dsimp only [B_poly]; push_cast
                have hm_nn : (0 : ℝ) ≤ (m : ℝ) := le_of_lt hm_pos
                linarith
              have hge1 : (1 : ℝ) ≤ B_poly := by
                dsimp only [B_poly]
                have : (0 : ℝ) ≤ (m : ℝ) * (dT + dU + 2) := by positivity
                linarith
              have hB_le : B_poly ≤ B_poly ^ 3 := by
                have hsq : B_poly ≤ B_poly ^ 2 := by nlinarith only [hge1]
                nlinarith only [hge1, hsq]
              linarith
            refine le_trans hle1 ?_
            rw [← Real.exp_log (by positivity : (0 : ℝ) < 2 * ((m : ℝ) * (dT + dU + 2) + 2) ^ 3)]
            apply Real.exp_le_exp.mpr
            have h1 : H.scale * Real.log (2 * ((m : ℝ) * (dT + dU + 2) + 2) ^ 3) < (m : ℝ) * (δ / 4) := by
              have := (div_lt_iff₀ hm_pos).mp hm_log; dsimp only [δ, dT, dU] at *; linarith
            exact le_of_lt ((lt_div_iff₀ H.scale_pos).mpr (by nlinarith only [h1, hm_pos, hδ0]))
          have hprod_le : 2 * (out_fin.card : ℝ) * Real.exp ((m : ℝ) * (pPoly H b n₁ T - δ) / H.scale) ≤ termT i_m := by
            calc 2 * (out_fin.card : ℝ) * Real.exp ((m : ℝ) * (pPoly H b n₁ T - δ) / H.scale)
                ≤ Real.exp ((m : ℝ) * (δ / 2) / H.scale) * Real.exp ((m : ℝ) * (pPoly H b n₁ T - δ) / H.scale) :=
                  mul_le_mul_of_nonneg_right hcard_exp (le_of_lt (Real.exp_pos _))
              _ = Real.exp ((m : ℝ) * (pPoly H b n₁ T - δ / 2) / H.scale) := by
                  rw [← Real.exp_add]; congr 1; ring
              _ ≤ termT i_m := le_of_lt him_lower
          have hmulU := mul_le_mul_of_nonneg_right hprod_le (le_of_lt htermU_pos)
          linarith
  refine ⟨k, μ, hμ_pos, hμ_le, ?_⟩
  have hhalf : (1 / 2) * (termT i_m * termU j_m) ≤
      ∑ s : Fin μ, Real.exp (-b * (k : ℝ) / H.scale) *
        phiE H _ (fun idx => ∑ h ∈ Finset.range (k + 1), ((h.choose s.1 : ℕ) : E) *
          kronCoord (fun a => (kronPowCoord T m a).coeff h)
                    (fun c => (kronPowCoord U m c).coeff (k - h))
                    (fun s' => unrollKronEquiv (n₁ := n₁) (n₂ := n₂) m s' (idx s'))) := by
    dsimp only [k, μ, termT, termU, out_fin] at hphi_split hout_le ⊢
    linarith
  have hprod := mul_le_mul hnormT_le hnormU_le (normP_nonneg H b _ _)
    (mul_nonneg (by positivity) (le_of_lt htermT_pos))
  have hfac_nn : 0 ≤ ((m * dT + 1 : ℕ) : ℝ) * ((m * dU + 1 : ℕ) : ℝ) := by positivity
  have h2 : termT i_m * termU j_m ≤ 2 * ∑ s : Fin μ, Real.exp (-b * (k : ℝ) / H.scale) *
      phiE H _ (fun idx => ∑ h ∈ Finset.range (k + 1), ((h.choose s.1 : ℕ) : E) *
        kronCoord (fun a => (kronPowCoord T m a).coeff h)
                  (fun c => (kronPowCoord U m c).coeff (k - h))
                  (fun s' => unrollKronEquiv (n₁ := n₁) (n₂ := n₂) m s' (idx s'))) := by linarith
  calc normP H b _ (kronPowCoord T m) * normP H b _ (kronPowCoord U m)
      ≤ ((m * dT + 1 : ℕ) : ℝ) * termT i_m * (((m * dU + 1 : ℕ) : ℝ) * termU j_m) := hprod
    _ = ((m * dT + 1 : ℕ) : ℝ) * ((m * dU + 1 : ℕ) : ℝ) * (termT i_m * termU j_m) := by ring
    _ ≤ ((m * dT + 1 : ℕ) : ℝ) * ((m * dU + 1 : ℕ) : ℝ) * (2 * _) :=
        mul_le_mul_of_nonneg_left h2 hfac_nn
    _ = 2 * ((m * dT + 1 : ℕ) : ℝ) * ((m * dU + 1 : ℕ) : ℝ) * _ := by ring

/-- Step 2 of the multiplicativity estimate: bound each shifted tensor `W s` via `bigKronCoord_normP_le`
and stars-and-bars. -/
private lemma pPoly_kron_W_bound {n₁ n₂ : Fin d → ℕ}
    {T : (∀ s, Fin (n₁ s)) → Polynomial (E)}
    {U : (∀ s, Fin (n₂ s)) → Polynomial (E)}
    (hT : ∃ idx, T idx ≠ 0) (hU : ∃ idx, U idx ≠ 0)
    {b η ε C_B : ℝ} (hη0 : 0 < η) (hη1 : η < 1) (hCB1 : 1 ≤ C_B)
    (hCB_le : ∀ ℓ : Fin (degBound T + 1), normP H b _
      (kronCoord (fun idx => ∑ i ∈ Finset.range (degBound T + 1),
        Polynomial.C (((i.choose ℓ.1 : ℕ) : E) * (T idx).coeff i) * Polynomial.X ^ i) U) ≤ C_B)
    {M₀ m k s : ℕ}
    (hM₀ : ∀ m₀, M₀ ≤ m₀ →
      H.scale * Real.log (normP H b _ (kronPowCoord (kronCoord T U) m₀)) / (m₀ : ℝ) <
        pPoly H b _ (kronCoord T U) + ε)
    (hm_M₀ : (M₀ + 1 : ℝ) ≤ (1 - η) * (m : ℝ))
    (hs_le : (s : ℝ) ≤ η * (m : ℝ)) :
    Real.exp (-b * (k : ℝ) / H.scale) *
      phiE H _ (fun idx => ∑ h ∈ Finset.range (k + 1), ((h.choose s : ℕ) : E) *
        kronCoord (fun a => (kronPowCoord T m a).coeff h)
                  (fun c => (kronPowCoord U m c).coeff (k - h))
                  (fun s' => unrollKronEquiv (n₁ := n₁) (n₂ := n₂) m s' (idx s'))) ≤
      Real.exp ((m : ℝ) * (pPoly H b _ (kronCoord T U) + ε +
        η * |pPoly H b _ (kronCoord T U) + ε| +
        H.scale * η * Real.log C_B +
        H.scale * ((1 + η) * Real.log (1 + η) - η * Real.log η)) / H.scale) := by
  let dT := degBound T
  let T_shift (ℓ : Fin (dT + 1)) : (∀ s, Fin (n₁ s)) → Polynomial (E) :=
    fun idx => ∑ i ∈ Finset.range (dT + 1),
      Polynomial.C (((i.choose ℓ.1 : ℕ) : E) * (T idx).coeff i) * Polynomial.X ^ i
  let B (ℓ : Fin (dT + 1)) : (∀ s, Fin (n₁ s * n₂ s)) → Polynomial (E) :=
    kronCoord (T_shift ℓ) U
  have hB0 : B 0 = kronCoord T U := by
    dsimp only [B]; congr 1; funext idx; dsimp only [T_shift]
    simp only [Fin.val_zero, Nat.choose_zero_right, Nat.cast_one, one_mul]
    have hdeg : (T idx).natDegree < dT + 1 :=
      Nat.lt_succ_of_le (Finset.le_sup (f := fun i => (T i).natDegree) (Finset.mem_univ idx))
    exact (Polynomial.as_sum_range_C_mul_X_pow' (p := T idx) (n := dT + 1) hdeg).symm
  have hTU : ∃ idx, kronCoord T U idx ≠ 0 := kronCoord_ne_zero hT hU
  have hW_eq : (fun idx => ∑ h ∈ Finset.range (k + 1), ((h.choose s : ℕ) : E) *
      kronCoord (fun a => (kronPowCoord T m a).coeff h)
                (fun c => (kronPowCoord U m c).coeff (k - h))
                (fun s' => unrollKronEquiv (n₁ := n₁) (n₂ := n₂) m s' (idx s'))) =
      fun idx => ∑ f ∈ Finset.univ.filter (fun f : Fin m → Fin (dT + 1) => ∑ q, (f q).1 = s),
        (bigKronCoord (fun q => B (f q)) idx).coeff k :=
    funext (shift_kron_identity T U m k s)
  rw [hW_eq]
  have hphi_W := phiE_sum_le H (Finset.univ.filter (fun f : Fin m → Fin (dT + 1) => ∑ q, (f q).1 = s))
    (fun f idx => (bigKronCoord (fun q => B (f q)) idx).coeff k)
  have heach_f : ∀ f ∈ Finset.univ.filter (fun f : Fin m → Fin (dT + 1) => ∑ q, (f q).1 = s),
      Real.exp (-b * (k : ℝ) / H.scale) * phiE H _ (fun idx => (bigKronCoord (fun q => B (f q)) idx).coeff k) ≤
      Real.exp ((m : ℝ) * (pPoly H b _ (kronCoord T U) + ε +
        η * |pPoly H b _ (kronCoord T U) + ε| + H.scale * η * Real.log C_B) / H.scale) := by
    intro f hf
    have hf_sum : ∑ q : Fin m, (f q).1 = s := (Finset.mem_filter.mp hf).2
    let m₀ := (Finset.univ.filter (fun q : Fin m => f q = 0)).card
    have hnz_le : m - m₀ ≤ s := by
      have hcard_nz : m - m₀ = (Finset.univ.filter (fun q : Fin m => f q ≠ 0)).card := by
        have hsum_c : (Finset.univ.filter (fun q : Fin m => f q = 0)).card +
            (Finset.univ.filter (fun q : Fin m => f q ≠ 0)).card = m := by
          have := Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset (Fin m))) (p := fun q => f q = 0)
          simpa only [Finset.card_univ, Fintype.card_fin] using this
        dsimp only [m₀]; omega
      rw [hcard_nz, ← hf_sum]
      calc (Finset.univ.filter (fun q : Fin m => f q ≠ 0)).card
          = ∑ _q ∈ Finset.univ.filter (fun q : Fin m => f q ≠ 0), 1 := by simp
        _ ≤ ∑ q ∈ Finset.univ.filter (fun q : Fin m => f q ≠ 0), (f q).1 := by
            refine Finset.sum_le_sum fun q hq => ?_
            have hne : f q ≠ 0 := (Finset.mem_filter.mp hq).2
            have hv : (f q).1 ≠ 0 := fun h0 => hne (Fin.ext h0)
            omega
        _ ≤ ∑ q : Fin m, (f q).1 := Finset.sum_le_sum_of_subset (Finset.filter_subset _ _)
    have hm₀_le_m : m₀ ≤ m := by
      simpa using Finset.card_filter_le (Finset.univ : Finset (Fin m)) (fun q => f q = 0)
    have hnz_r : ((m - m₀ : ℕ) : ℝ) ≤ η * (m : ℝ) := le_trans (by exact_mod_cast hnz_le) hs_le
    have hsub_r : ((m - m₀ : ℕ) : ℝ) = (m : ℝ) - (m₀ : ℝ) := Nat.cast_sub hm₀_le_m
    have hm₀_ge_M₀ : M₀ ≤ m₀ := by
      have h1 : (M₀ : ℝ) ≤ (m₀ : ℝ) := by linarith
      exact_mod_cast h1
    have hm₀_pos : 0 < m₀ := by
      have h1 : (0 : ℝ) < (m₀ : ℝ) := by linarith [Nat.cast_nonneg (α := ℝ) M₀]
      exact_mod_cast h1
    have hterm_norm : Real.exp (-b * (k : ℝ) / H.scale) *
        phiE H _ (fun idx => (bigKronCoord (fun q => B (f q)) idx).coeff k) ≤
        normP H b _ (bigKronCoord (fun q => B (f q))) := by
      by_cases hkdeg : k ≤ degBound (bigKronCoord (fun q => B (f q)))
      · exact Finset.single_le_sum (f := fun i : ℕ =>
          Real.exp (-b * (i : ℝ) / H.scale) * phiE H _ (fun idx => (bigKronCoord (fun q => B (f q)) idx).coeff i))
          (fun _ _ => mul_nonneg (le_of_lt (Real.exp_pos _)) (phiE_nonneg H _ _))
          (Finset.mem_range.mpr (Nat.lt_succ_of_le hkdeg))
      · have h0 : ∀ idx, (bigKronCoord (fun q => B (f q)) idx).coeff k = 0 := fun idx =>
          Polynomial.coeff_eq_zero_of_natDegree_lt
            (lt_of_le_of_lt (Finset.le_sup (f := fun i => (bigKronCoord (fun q => B (f q)) i).natDegree) (Finset.mem_univ idx))
              (by dsimp only [degBound] at hkdeg; omega))
        rw [phiE_eq_zero_of_zero H h0, mul_zero]; exact normP_nonneg H b _ _
    have hbig := bigKronCoord_normP_le H b B C_B hCB1 hCB_le m f
    rw [hB0] at hbig
    have hm₀_bound : normP H b _ (kronPowCoord (kronCoord T U) m₀) ≤
        Real.exp ((m₀ : ℝ) * (pPoly H b _ (kronCoord T U) + ε) / H.scale) := by
      have hlt := hM₀ m₀ hm₀_ge_M₀
      have hm₀_rpos : (0 : ℝ) < m₀ := Nat.cast_pos.mpr hm₀_pos
      have h1 := (div_lt_iff₀ hm₀_rpos).mp hlt
      rw [← Real.exp_log (normP_kronPow_pos H b hTU m₀)]
      apply Real.exp_le_exp.mpr
      exact le_of_lt ((lt_div_iff₀ H.scale_pos).mpr (by linarith))
    have hC_bound : C_B ^ (m - m₀) ≤ Real.exp ((m : ℝ) * (H.scale * η * Real.log C_B) / H.scale) := by
      have hC_pos : 0 < C_B := lt_of_lt_of_le zero_lt_one hCB1
      rw [show C_B ^ (m - m₀) = Real.exp (((m - m₀ : ℕ) : ℝ) * Real.log C_B) from by
        rw [Real.exp_nat_mul, Real.exp_log hC_pos]]
      apply Real.exp_le_exp.mpr
      have hlogC : 0 ≤ Real.log C_B := Real.log_nonneg hCB1
      have hsimp : (m : ℝ) * (H.scale * η * Real.log C_B) / H.scale = η * (m : ℝ) * Real.log C_B := by
        field_simp [ne_of_gt H.scale_pos]
      rw [hsimp]
      exact mul_le_mul_of_nonneg_right hnz_r hlogC
    calc Real.exp (-b * (k : ℝ) / H.scale) * phiE H _ (fun idx => (bigKronCoord (fun q => B (f q)) idx).coeff k)
        ≤ normP H b _ (kronPowCoord (kronCoord T U) m₀) * C_B ^ (m - m₀) := le_trans hterm_norm hbig
      _ ≤ Real.exp ((m₀ : ℝ) * (pPoly H b _ (kronCoord T U) + ε) / H.scale) *
          Real.exp ((m : ℝ) * (H.scale * η * Real.log C_B) / H.scale) :=
          mul_le_mul hm₀_bound hC_bound (by positivity) (le_of_lt (Real.exp_pos _))
      _ = Real.exp (((m₀ : ℝ) * (pPoly H b _ (kronCoord T U) + ε) +
            (m : ℝ) * (H.scale * η * Real.log C_B)) / H.scale) := by
          rw [← Real.exp_add, ← add_div]
      _ ≤ Real.exp ((m : ℝ) * (pPoly H b _ (kronCoord T U) + ε +
            η * |pPoly H b _ (kronCoord T U) + ε| + H.scale * η * Real.log C_B) / H.scale) := by
          apply Real.exp_le_exp.mpr
          refine div_le_div_of_nonneg_right ?_ (le_of_lt H.scale_pos)
          set val := pPoly H b _ (kronCoord T U) + ε
          have hdiff_le : (m₀ : ℝ) * val ≤ (m : ℝ) * val + η * (m : ℝ) * |val| := by
            have h1 : -((m - m₀ : ℕ) : ℝ) * val ≤ ((m - m₀ : ℕ) : ℝ) * |val| := by
              have := neg_le_abs val; nlinarith [Nat.cast_nonneg (α := ℝ) (m - m₀)]
            have h2 : ((m - m₀ : ℕ) : ℝ) * |val| ≤ η * (m : ℝ) * |val| :=
              mul_le_mul_of_nonneg_right hnz_r (abs_nonneg val)
            have h3 : ((m - m₀ : ℕ) : ℝ) * val = (m : ℝ) * val - (m₀ : ℝ) * val := by
              rw [hsub_r]; ring
            linarith
          linarith
  calc Real.exp (-b * (k : ℝ) / H.scale) *
        phiE H _ (fun idx => ∑ f ∈ Finset.univ.filter (fun f : Fin m → Fin (dT + 1) => ∑ q, (f q).1 = s),
          (bigKronCoord (fun q => B (f q)) idx).coeff k)
      ≤ ∑ f ∈ Finset.univ.filter (fun f : Fin m → Fin (dT + 1) => ∑ q, (f q).1 = s),
          Real.exp (-b * (k : ℝ) / H.scale) * phiE H _ (fun idx => (bigKronCoord (fun q => B (f q)) idx).coeff k) := by
        rw [← Finset.mul_sum]
        exact mul_le_mul_of_nonneg_left hphi_W (le_of_lt (Real.exp_pos _))
    _ ≤ ((Finset.univ.filter (fun f : Fin m → Fin (dT + 1) => ∑ q, (f q).1 = s)).card : ℝ) *
          Real.exp ((m : ℝ) * (pPoly H b _ (kronCoord T U) + ε +
            η * |pPoly H b _ (kronCoord T U) + ε| + H.scale * η * Real.log C_B) / H.scale) := by
        calc _ ≤ ∑ _f ∈ Finset.univ.filter (fun f : Fin m → Fin (dT + 1) => ∑ q, (f q).1 = s), _ :=
              Finset.sum_le_sum heach_f
          _ = _ := by simp
    _ ≤ Real.exp ((m : ℝ) * ((1 + η) * Real.log (1 + η) - η * Real.log η)) *
          Real.exp ((m : ℝ) * (pPoly H b _ (kronCoord T U) + ε +
            η * |pPoly H b _ (kronCoord T U) + ε| + H.scale * η * Real.log C_B) / H.scale) := by
        refine mul_le_mul_of_nonneg_right ?_ (le_of_lt (Real.exp_pos _))
        exact le_trans (by exact_mod_cast card_tuples_sum_eq_le dT m s)
          (binom_choose_le_exp hη0 hη1 hs_le)
    _ = _ := by
        rw [← Real.exp_add]; congr 1
        field_simp [ne_of_gt H.scale_pos]; ring

private lemma tendsto_log_cubic_div (D : ℝ) (dT dU : ℕ) :
    Tendsto (fun m : ℕ => D * Real.log (2 * ((m : ℝ) * (dT + dU + 2) + 2) ^ 3) / (m : ℝ)) atTop (𝓝 0) := by
  have h1 : Tendsto (fun x : ℝ => Real.log x / x) atTop (𝓝 0) := by
    simpa using Real.tendsto_pow_log_div_mul_add_atTop 1 0 1 one_ne_zero
  have harg : Tendsto (fun m : ℕ => (m : ℝ) * (dT + dU + 2) + 2) atTop atTop :=
    (tendsto_natCast_atTop_atTop.atTop_mul_const (by positivity)).atTop_add tendsto_const_nhds
  have h2 := h1.comp harg
  have hrat : Tendsto (fun m : ℕ => ((m : ℝ) * (dT + dU + 2) + 2) / (m : ℝ)) atTop
      (𝓝 ((dT + dU + 2 : ℝ))) := by
    have := (tendsto_const_nhds (x := (dT + dU + 2 : ℝ))).add
      ((tendsto_one_div_atTop_nhds_zero_nat).const_mul 2)
    rw [mul_zero, add_zero] at this
    exact this.congr' (eventually_atTop.mpr ⟨1, fun m hm => by
      have hm0 : (m : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.ne_of_gt hm)
      field_simp [hm0]⟩)
  have hlog1 : Tendsto (fun m : ℕ => Real.log ((m : ℝ) * (dT + dU + 2) + 2) / (m : ℝ)) atTop (𝓝 0) := by
    have := h2.mul hrat; rw [zero_mul] at this
    exact this.congr' (eventually_atTop.mpr ⟨1, fun m hm => by
      have hm0 : (m : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.ne_of_gt hm)
      have hpos : (m : ℝ) * (dT + dU + 2) + 2 ≠ 0 := by positivity
      simp only [Function.comp_apply]; field_simp [hm0, hpos]⟩)
  have hlog2 : Tendsto (fun m : ℕ => Real.log 2 / (m : ℝ)) atTop (𝓝 0) := by
    simpa [div_eq_mul_inv] using (tendsto_one_div_atTop_nhds_zero_nat).const_mul (Real.log 2)
  have hcomb := (hlog2.add (hlog1.const_mul 3)).const_mul D
  rw [mul_zero, add_zero, mul_zero] at hcomb
  exact hcomb.congr' (eventually_atTop.mpr ⟨1, fun m hm => by
    dsimp only
    have hpos : (0 : ℝ) < (m : ℝ) * (dT + dU + 2) + 2 := by positivity
    rw [Real.log_mul (by positivity) (ne_of_gt (pow_pos hpos 3)), Real.log_pow]
    push_cast; ring⟩)

private lemma tendsto_entropy_zero (A B D : ℝ) :
    Tendsto (fun η : ℝ => η * A + D * η * B + D * ((1 + η) * Real.log (1 + η) - η * Real.log η))
      (𝓝[>] 0) (𝓝 0) := by
  have h0_id : Tendsto (fun η : ℝ => η) (𝓝[>] 0) (𝓝 0) :=
    tendsto_nhdsWithin_of_tendsto_nhds (continuous_id.continuousAt (x := (0 : ℝ)))
  have h1 : Tendsto (fun η : ℝ => η * A) (𝓝[>] 0) (𝓝 0) := by simpa using h0_id.mul_const A
  have h2 : Tendsto (fun η : ℝ => D * η * B) (𝓝[>] 0) (𝓝 0) := by
    simpa using (h0_id.const_mul D).mul_const B
  have h3 : Tendsto (fun η : ℝ => (1 + η) * Real.log (1 + η)) (𝓝[>] 0) (𝓝 0) := by
    have hc : ContinuousAt (fun η : ℝ => (1 + η) * Real.log (1 + η)) 0 :=
      (continuous_const.add continuous_id).continuousAt.mul
        (Real.continuousAt_log (by norm_num : (1 + (0 : ℝ)) ≠ 0) |>.comp
          (continuous_const.add continuous_id).continuousAt)
    simpa using hc.tendsto.mono_left nhdsWithin_le_nhds
  have h4 : Tendsto (fun η : ℝ => η * Real.log η) (𝓝[>] 0) (𝓝 0) := by
    have hlogx : Tendsto (fun x : ℝ => -(Real.log x / x)) atTop (𝓝 0) := by
      simpa using (Real.tendsto_pow_log_div_mul_add_atTop 1 0 1 one_ne_zero).neg
    have hcomp := hlogx.comp tendsto_inv_nhdsGT_zero
    refine hcomp.congr' (eventually_nhdsWithin_of_forall fun η (_hη : (0 : ℝ) < η) => ?_)
    simp only [Function.comp_apply, Real.log_inv, div_inv_eq_mul, mul_comm]; ring
  have h5 := (h1.add h2).add ((h3.sub h4).const_mul D)
  simpa using h5

/-- Key multiplicativity step: at any differentiability point `b > 0` of `β ↦ pPoly H β n₁ T`,
`pPoly H b n₁ T + pPoly H b n₂ U ≤ pPoly H b _ (kronCoord T U)`. -/
private lemma pPoly_kron_ge_of_diff {n₁ n₂ : Fin d → ℕ}
    {T : (∀ s, Fin (n₁ s)) → Polynomial (E)}
    {U : (∀ s, Fin (n₂ s)) → Polynomial (E)}
    (hT : ∃ idx, T idx ≠ 0) (hU : ∃ idx, U idx ≠ 0)
    {b α : ℝ} (_hb : 0 < b)
    (hdiff : ∀ ε > 0, ∃ τ : ℝ, 0 < τ ∧ τ < b ∧
      pPoly H (b + τ) n₁ T ≤ pPoly H b n₁ T - α * τ + ε * τ ∧
      pPoly H (b - τ) n₁ T ≤ pPoly H b n₁ T + α * τ + ε * τ) :
    pPoly H b n₁ T + pPoly H b n₂ U ≤ pPoly H b (fun s => n₁ s * n₂ s) (kronCoord T U) := by
  let dT := degBound T
  let dU := degBound U
  let B (ℓ : Fin (dT + 1)) : (∀ s, Fin (n₁ s * n₂ s)) → Polynomial (E) :=
    kronCoord (fun idx => ∑ i ∈ Finset.range (dT + 1),
      Polynomial.C (((i.choose ℓ.1 : ℕ) : E) * (T idx).coeff i) * Polynomial.X ^ i) U
  have hTU : ∃ idx, kronCoord T U idx ≠ 0 := kronCoord_ne_zero hT hU
  let C_B : ℝ := max 1 (Finset.univ.sup' ⟨0, Finset.mem_univ 0⟩ fun ℓ : Fin (dT + 1) => normP H b _ (B ℓ))
  have hCB1 : 1 ≤ C_B := le_max_left _ _
  have hCB_le : ∀ ℓ : Fin (dT + 1), normP H b _ (B ℓ) ≤ C_B := fun ℓ =>
    le_trans (Finset.le_sup' (f := fun ℓ => normP H b _ (B ℓ)) (Finset.mem_univ ℓ)) (le_max_right _ _)
  have hmain_eta : ∀ η : ℝ, 0 < η → η < 1 / 4 → ∀ ε > 0,
      pPoly H b n₁ T + pPoly H b n₂ U ≤
        pPoly H b (fun s => n₁ s * n₂ s) (kronCoord T U) + ε +
        η * |pPoly H b (fun s => n₁ s * n₂ s) (kronCoord T U) + ε| +
        H.scale * η * Real.log C_B +
        H.scale * ((1 + η) * Real.log (1 + η) - η * Real.log η) := by
    intro η hη0 hη4 ε hε
    have hη1 : η < 1 := by linarith
    obtain ⟨τ, hτ0, _, hplus, hminus⟩ := hdiff (η / 24) (by linarith)
    let δ : ℝ := η * τ / 24
    have hδ0 : 0 < δ := by positivity
    have hevT : ∀ᶠ m : ℕ in atTop,
        |H.scale * Real.log (normP H b _ (kronPowCoord T m)) / (m : ℝ) - pPoly H b n₁ T| < δ / 4 := by
      obtain ⟨N, hN⟩ := Metric.tendsto_atTop.mp (tendsto_pPoly H b hT) (δ / 4) (by linarith)
      exact eventually_atTop.mpr ⟨N, fun m hm => by simpa [Real.dist_eq] using hN m hm⟩
    have hevTp : ∀ᶠ m : ℕ in atTop,
        H.scale * Real.log (normP H (b + τ) _ (kronPowCoord T m)) / (m : ℝ) <
          pPoly H (b + τ) n₁ T + δ :=
      (tendsto_pPoly H (b + τ) hT).eventually (gt_mem_nhds (by linarith))
    have hevTm : ∀ᶠ m : ℕ in atTop,
        H.scale * Real.log (normP H (b - τ) _ (kronPowCoord T m)) / (m : ℝ) <
          pPoly H (b - τ) n₁ T + δ :=
      (tendsto_pPoly H (b - τ) hT).eventually (gt_mem_nhds (by linarith))
    have hevTU : ∀ᶠ m₀ : ℕ in atTop,
        H.scale * Real.log (normP H b _ (kronPowCoord (kronCoord T U) m₀)) / (m₀ : ℝ) <
          pPoly H b _ (kronCoord T U) + ε :=
      (tendsto_pPoly H b hTU).eventually (gt_mem_nhds (by linarith))
    obtain ⟨M₀, hM₀⟩ := eventually_atTop.mp hevTU
    suffices hgamma : ∀ γ > 0,
        pPoly H b n₁ T + pPoly H b n₂ U ≤
          pPoly H b (fun s => n₁ s * n₂ s) (kronCoord T U) + ε +
          η * |pPoly H b (fun s => n₁ s * n₂ s) (kronCoord T U) + ε| +
          H.scale * η * Real.log C_B +
          H.scale * ((1 + η) * Real.log (1 + η) - η * Real.log η) + γ by
      by_contra hlt; push Not at hlt
      set diff := (pPoly H b n₁ T + pPoly H b n₂ U) -
        (pPoly H b (fun s => n₁ s * n₂ s) (kronCoord T U) + ε +
         η * |pPoly H b (fun s => n₁ s * n₂ s) (kronCoord T U) + ε| +
         H.scale * η * Real.log C_B +
         H.scale * ((1 + η) * Real.log (1 + η) - η * Real.log η))
      have := hgamma (diff / 2) (by dsimp only [diff]; linarith)
      dsimp only [diff] at this; linarith
    intro γ hγ
    have hlog_small : ∀ᶠ m : ℕ in atTop,
        H.scale * Real.log (2 * ((m : ℝ) * (dT + dU + 2) + 2) ^ 3) / (m : ℝ) < min (δ / 4) γ :=
      (tendsto_log_cubic_div H.scale dT dU).eventually (gt_mem_nhds (lt_min (by linarith) hγ))
    have hall : ∀ᶠ m : ℕ in atTop,
        |H.scale * Real.log (normP H b _ (kronPowCoord T m)) / (m : ℝ) - pPoly H b n₁ T| < δ / 4 ∧
        H.scale * Real.log (normP H (b + τ) _ (kronPowCoord T m)) / (m : ℝ) < pPoly H (b + τ) n₁ T + δ ∧
        H.scale * Real.log (normP H (b - τ) _ (kronPowCoord T m)) / (m : ℝ) < pPoly H (b - τ) n₁ T + δ ∧
        H.scale * Real.log (2 * ((m : ℝ) * (dT + dU + 2) + 2) ^ 3) / (m : ℝ) < min (δ / 4) γ ∧
        (1 : ℝ) ≤ η * (m : ℝ) / 6 ∧
        (M₀ + 1 : ℝ) ≤ (1 - η) * (m : ℝ) ∧
        1 ≤ m := by
      refine hevT.and (hevTp.and (hevTm.and (hlog_small.and ?_)))
      have h1 : ∀ᶠ m : ℕ in atTop, (1 : ℝ) ≤ η * (m : ℝ) / 6 := by
        obtain ⟨N, hN⟩ := exists_nat_gt (6 / η)
        refine eventually_atTop.mpr ⟨N, fun m hm => ?_⟩
        have hmN : 6 / η < (m : ℝ) := lt_of_lt_of_le hN (by exact_mod_cast hm)
        have : 6 < (m : ℝ) * η := (div_lt_iff₀ hη0).mp hmN
        linarith
      have h2 : ∀ᶠ m : ℕ in atTop, (M₀ + 1 : ℝ) ≤ (1 - η) * (m : ℝ) := by
        obtain ⟨N, hN⟩ := exists_nat_gt ((M₀ + 1 : ℝ) / (1 - η))
        refine eventually_atTop.mpr ⟨N, fun m hm => ?_⟩
        have hmN : (M₀ + 1 : ℝ) / (1 - η) < (m : ℝ) := lt_of_lt_of_le hN (by exact_mod_cast hm)
        have hpos : 0 < 1 - η := by linarith
        have : (M₀ + 1 : ℝ) < (m : ℝ) * (1 - η) := (div_lt_iff₀ hpos).mp hmN
        linarith
      exact h1.and (h2.and (eventually_atTop.mpr ⟨1, fun _ hm => hm⟩))
    obtain ⟨m, hm_T, hm_Tp, hm_Tm, hm_log, hm_eta, hm_M₀, hm1⟩ := hall.exists
    have hm_pos : (0 : ℝ) < m := Nat.cast_pos.mpr hm1
    have hlog_bnd : H.scale * Real.log (2 * ((m : ℝ) * (dT + dU + 2) + 2) ^ 3) / (m : ℝ) < δ / 4 :=
      lt_of_lt_of_le hm_log (min_le_left _ _)
    have hlog_bnd_γ : H.scale * Real.log (2 * ((m : ℝ) * (dT + dU + 2) + 2) ^ 3) / (m : ℝ) < γ :=
      lt_of_lt_of_le hm_log (min_le_right _ _)
    obtain ⟨k, μ, _, hμ_le, hcomb_sum⟩ := pPoly_kron_isolate_bound H hT hU hη0 hτ0 hplus hminus hm1
      hm_T hm_Tp hm_Tm hlog_bnd hm_eta
    let E_rhs : ℝ := Real.exp ((m : ℝ) * (pPoly H b _ (kronCoord T U) + ε +
        η * |pPoly H b _ (kronCoord T U) + ε| +
        H.scale * η * Real.log C_B +
        H.scale * ((1 + η) * Real.log (1 + η) - η * Real.log η)) / H.scale)
    have hsum_W : ∑ s : Fin μ, Real.exp (-b * (k : ℝ) / H.scale) *
        phiE H _ (fun idx => ∑ h ∈ Finset.range (k + 1), ((h.choose s.1 : ℕ) : E) *
          kronCoord (fun a => (kronPowCoord T m a).coeff h)
                    (fun c => (kronPowCoord U m c).coeff (k - h))
                    (fun s' => unrollKronEquiv (n₁ := n₁) (n₂ := n₂) m s' (idx s'))) ≤ (μ : ℝ) * E_rhs := by
      calc _ ≤ ∑ _s : Fin μ, E_rhs := Finset.sum_le_sum fun s _ =>
            pPoly_kron_W_bound H hT hU hη0 hη1 hCB1 hCB_le hM₀ hm_M₀
              (le_trans (by exact_mod_cast le_of_lt s.2) hμ_le)
        _ = (μ : ℝ) * E_rhs := by simp
    have hcomb : normP H b _ (kronPowCoord T m) * normP H b _ (kronPowCoord U m) ≤
        2 * ((m * dT + 1 : ℕ) : ℝ) * ((m * dU + 1 : ℕ) : ℝ) * (μ : ℝ) * E_rhs := by
      have hfac_nn : 0 ≤ 2 * ((m * dT + 1 : ℕ) : ℝ) * ((m * dU + 1 : ℕ) : ℝ) := by positivity
      calc _ ≤ 2 * ((m * dT + 1 : ℕ) : ℝ) * ((m * dU + 1 : ℕ) : ℝ) * _ := hcomb_sum
        _ ≤ 2 * ((m * dT + 1 : ℕ) : ℝ) * ((m * dU + 1 : ℕ) : ℝ) * ((μ : ℝ) * E_rhs) :=
            mul_le_mul_of_nonneg_left hsum_W hfac_nn
        _ = _ := by ring
    have hpoly_le : 2 * ((m * dT + 1 : ℕ) : ℝ) * ((m * dU + 1 : ℕ) : ℝ) * (μ : ℝ) ≤
        2 * ((m : ℝ) * (dT + dU + 2) + 2) ^ 3 := by
      have h1 : ((m * dT + 1 : ℕ) : ℝ) ≤ (m : ℝ) * (dT + dU + 2) + 2 := by
        push_cast
        have : (0 : ℝ) ≤ (m : ℝ) * ((dU : ℝ) + 2) := by positivity
        linarith
      have h2 : ((m * dU + 1 : ℕ) : ℝ) ≤ (m : ℝ) * (dT + dU + 2) + 2 := by
        push_cast
        have : (0 : ℝ) ≤ (m : ℝ) * ((dT : ℝ) + 2) := by positivity
        linarith
      have h3 : (μ : ℝ) ≤ (m : ℝ) * (dT + dU + 2) + 2 := by
        have h3a : η * (m : ℝ) ≤ (m : ℝ) := by nlinarith only [hη4, hm_pos]
        have h3b : (m : ℝ) ≤ (m : ℝ) * (dT + dU + 2) + 2 := by
          have : (0 : ℝ) ≤ (m : ℝ) * ((dT : ℝ) + (dU : ℝ) + 1) := by positivity
          linarith
        linarith
      have h12 : ((m * dT + 1 : ℕ) : ℝ) * ((m * dU + 1 : ℕ) : ℝ) ≤
          ((m : ℝ) * (dT + dU + 2) + 2) ^ 2 := by
        rw [sq]; exact mul_le_mul h1 h2 (by positivity) (by positivity)
      have h123 : ((m * dT + 1 : ℕ) : ℝ) * ((m * dU + 1 : ℕ) : ℝ) * (μ : ℝ) ≤
          ((m : ℝ) * (dT + dU + 2) + 2) ^ 3 := by
        rw [pow_succ]; exact mul_le_mul h12 h3 (by positivity) (by positivity)
      calc 2 * ((m * dT + 1 : ℕ) : ℝ) * ((m * dU + 1 : ℕ) : ℝ) * (μ : ℝ)
          = 2 * (((m * dT + 1 : ℕ) : ℝ) * ((m * dU + 1 : ℕ) : ℝ) * (μ : ℝ)) := by ring
        _ ≤ 2 * ((m : ℝ) * (dT + dU + 2) + 2) ^ 3 :=
            mul_le_mul_of_nonneg_left h123 (by norm_num)
    have hnorm_final : normP H b _ (kronPowCoord T m) * normP H b _ (kronPowCoord U m) ≤
        (2 * ((m : ℝ) * (dT + dU + 2) + 2) ^ 3) * E_rhs :=
      le_trans hcomb (mul_le_mul_of_nonneg_right hpoly_le (le_of_lt (Real.exp_pos _)))
    have hlog_final := Real.log_le_log
      (mul_pos (normP_kronPow_pos H b hT m) (normP_kronPow_pos H b hU m)) hnorm_final
    rw [Real.log_mul (ne_of_gt (normP_kronPow_pos H b hT m)) (ne_of_gt (normP_kronPow_pos H b hU m)),
      Real.log_mul (by positivity) (ne_of_gt (Real.exp_pos _)), Real.log_exp] at hlog_final
    have hmul_D := mul_le_mul_of_nonneg_left hlog_final (le_of_lt H.scale_pos)
    rw [mul_add, mul_add, mul_div_cancel₀ _ (ne_of_gt H.scale_pos)] at hmul_D
    have hdiv_m := div_le_div_of_nonneg_right hmul_D (le_of_lt hm_pos)
    rw [add_div, add_div, mul_div_cancel_left₀ _ (ne_of_gt hm_pos)] at hdiv_m
    have hpT_le : pPoly H b n₁ T ≤ H.scale * Real.log (normP H b _ (kronPowCoord T m)) / (m : ℝ) := by
      simp only [pPoly, dif_pos hT]
      exact (logNormP_subadditive H b hT).lim_le_div (logNormP_bddBelow H b hT) (Nat.ne_of_gt hm1)
    have hpU_le : pPoly H b n₂ U ≤ H.scale * Real.log (normP H b _ (kronPowCoord U m)) / (m : ℝ) := by
      simp only [pPoly, dif_pos hU]
      exact (logNormP_subadditive H b hU).lim_le_div (logNormP_bddBelow H b hU) (Nat.ne_of_gt hm1)
    linarith
  have hzero_ent := tendsto_entropy_zero |pPoly H b (fun s => n₁ s * n₂ s) (kronCoord T U)| (Real.log C_B) H.scale
  by_contra hlt; push Not at hlt
  set gap := (pPoly H b n₁ T + pPoly H b n₂ U) - pPoly H b (fun s => n₁ s * n₂ s) (kronCoord T U)
  have hgap : 0 < gap := by dsimp only [gap]; linarith
  have hev := (hzero_ent.eventually (gt_mem_nhds (show (0 : ℝ) < gap / 2 by linarith))).and
    (Ioo_mem_nhdsGT (show (0 : ℝ) < 1 / 4 by norm_num))
  obtain ⟨η, hη_small, hη0, hη4⟩ := hev.exists
  let ε := min (gap / 4) (gap / (4 * (1 + η)))
  have hε_pos : 0 < ε := lt_min (by linarith) (div_pos hgap (by linarith))
  have hmain := hmain_eta η hη0 hη4 ε hε_pos
  have habs_tri : |pPoly H b _ (kronCoord T U) + ε| ≤ |pPoly H b _ (kronCoord T U)| + ε := by
    calc |pPoly H b _ (kronCoord T U) + ε|
        ≤ |pPoly H b _ (kronCoord T U)| + |ε| := abs_add_le _ _
      _ = |pPoly H b _ (kronCoord T U)| + ε := by rw [abs_of_pos hε_pos]
  have hε_le : (1 + η) * ε ≤ gap / 4 := by
    have h1 : ε ≤ gap / (4 * (1 + η)) := min_le_right _ _
    have hpos : 0 < 1 + η := by linarith
    have h2 : (1 + η) * ε ≤ (1 + η) * (gap / (4 * (1 + η))) := mul_le_mul_of_nonneg_left h1 (le_of_lt hpos)
    have h3 : (1 + η) * (gap / (4 * (1 + η))) = gap / 4 := by field_simp [ne_of_gt hpos]
    linarith
  dsimp only [gap] at hη_small hε_le
  nlinarith only [hη0, hη_small, hmain, habs_tri, hε_le, hlt]

/-- Multiplicativity of `pPoly b` for ALL `b > 0`. -/
private lemma pPoly_kron_eq {b : ℝ} (hb : 0 < b) {n₁ n₂ : Fin d → ℕ}
    {T : (∀ s, Fin (n₁ s)) → Polynomial (E)}
    {U : (∀ s, Fin (n₂ s)) → Polynomial (E)}
    (hT : ∃ idx, T idx ≠ 0) (hU : ∃ idx, U idx ≠ 0) :
    pPoly H b (fun s => n₁ s * n₂ s) (kronCoord T U) = pPoly H b n₁ T + pPoly H b n₂ U := by
  have hTU := kronCoord_ne_zero hT hU
  apply le_antisymm
  · refine le_of_tendsto_of_tendsto (tendsto_pPoly H b hTU)
      ((tendsto_pPoly H b hT).add (tendsto_pPoly H b hU)) (eventually_atTop.mpr ⟨1, fun m hm => ?_⟩)
    dsimp only
    have hm_pos : (0 : ℝ) < m := Nat.cast_pos.mpr hm
    rw [← add_div, ← mul_add, ← Real.log_mul (ne_of_gt (normP_kronPow_pos H b hT m))
      (ne_of_gt (normP_kronPow_pos H b hU m))]
    refine div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left
      (Real.log_le_log (normP_kronPow_pos H b hTU m) ?_) (le_of_lt H.scale_pos)) (le_of_lt hm_pos)
    rw [normP_equiv H b (equivCoord_kronPow_kron T U m)]
    exact normP_kron H b _ _
  · by_contra hlt; push Not at hlt
    let f (x : ℝ) : ℝ := pPoly H x n₁ T + pPoly H x n₂ U - pPoly H x (fun s => n₁ s * n₂ s) (kronCoord T U)
    have hf_cont : Continuous f :=
      ((pPoly_continuous H hT).add (pPoly_continuous H hU)).sub (pPoly_continuous H hTU)
    have hf_pos : 0 < f b := by dsimp only [f]; linarith
    obtain ⟨δ, hδ, hball⟩ := Metric.continuousAt_iff.mp (hf_cont.continuousAt (x := b)) (f b) hf_pos
    let u := max (b / 2) (b - δ / 2)
    let v := b + δ / 2
    have hu_pos : 0 < u := lt_of_lt_of_le (by linarith) (le_max_left _ _)
    have huv : u < v := by dsimp only [u, v]; apply max_lt <;> linarith
    obtain ⟨b', hb'_mem, α, hdiff⟩ := exists_convex_diff_point (pPoly_convexOn H hT) hu_pos huv
    have hb'_pos : 0 < b' := lt_trans hu_pos hb'_mem.1
    have hge := pPoly_kron_ge_of_diff H hT hU hb'_pos hdiff
    have hdist : dist b' b < δ := by
      rw [Real.dist_eq, abs_lt]
      have h1 : b - δ / 2 ≤ u := le_max_right _ _
      have h2 : b' < b + δ / 2 := hb'_mem.2
      constructor <;> linarith [hb'_mem.1]
    have hfb' := hball hdist
    rw [Real.dist_eq, abs_lt] at hfb'
    dsimp only [f] at hfb'
    linarith


end PolyMultMain

end LaurentMult

end SimpleOmega94.LaurentPolyKron

section FinalSolution

open SimpleOmega94 SimpleOmega94.LaurentPolyKron

theorem solution :
    ∀ (E : Type) [Field E] {d : ℕ} (hd : 1 < d) (H_E : ScalePrice E d hd),
      let D : ℝ := H_E.scale
      let kronCoord {A : Type} [CommSemiring A] {k : ℕ} {n₁ n₂ : Fin k → ℕ}
          (c₁ : (∀ s, Fin (n₁ s)) → A) (c₂ : (∀ s, Fin (n₂ s)) → A) :
          (∀ s, Fin (n₁ s * n₂ s)) → A :=
        fun idx =>
          c₁ (fun s => (finProdFinEquiv.symm (idx s)).1) *
          c₂ (fun s => (finProdFinEquiv.symm (idx s)).2)
      let kronPowCoord {A : Type} [CommSemiring A] {k : ℕ} {dims : Fin k → ℕ}
          (c : (∀ s, Fin (dims s)) → A) : ∀ m : ℕ, (∀ s, Fin (dims s ^ m)) → A :=
        Nat.rec (motive := fun m => (∀ s, Fin (dims s ^ m)) → A)
          (fun _ => 1) (fun _ ih => kronCoord ih c)
      let phiE {n : Fin d → ℕ} (c : (∀ s, Fin (n s)) → E) : ℝ :=
        H_E.point (MME.TensorQ.toQ (coordTensor E n c))
      let degBound {n : Fin d → ℕ} (c : (∀ s, Fin (n s)) → Polynomial E) : ℕ :=
        Finset.univ.sup fun idx => (c idx).natDegree
      let normP (b : ℝ) {n : Fin d → ℕ} (c : (∀ s, Fin (n s)) → Polynomial E) : ℝ :=
        ∑ i ∈ Finset.range (degBound c + 1),
          Real.exp (-b * (i : ℝ) / D) * phiE (fun idx => (c idx).coeff i)
      ∃ pPoly : ℝ → ∀ (n : Fin d → ℕ), ((∀ s, Fin (n s)) → Polynomial E) → ℝ,
        (∀ (b : ℝ) (n : Fin d → ℕ) (c : (∀ s, Fin (n s)) → Polynomial E),
          (∃ idx, c idx ≠ 0) →
          Tendsto
            (fun m : ℕ =>
              (D * Real.log (normP b (kronPowCoord c m))) / (m : ℝ))
            atTop (𝓝 (pPoly b n c))) ∧
        (∀ (b : ℝ), 0 < b →
          ∀ (n₁ n₂ : Fin d → ℕ)
            (c₁ : (∀ s, Fin (n₁ s)) → Polynomial E)
            (c₂ : (∀ s, Fin (n₂ s)) → Polynomial E),
          (∃ idx, c₁ idx ≠ 0) → (∃ idx, c₂ idx ≠ 0) →
          pPoly b (fun s => n₁ s * n₂ s) (kronCoord c₁ c₂) =
            pPoly b n₁ c₁ + pPoly b n₂ c₂) ∧
        (∀ (b : ℝ), 0 < b →
          ∀ (n₁ n₂ : Fin d → ℕ)
            (c₁ : (∀ s, Fin (n₁ s)) → Polynomial E)
            (c₂ : (∀ s, Fin (n₂ s)) → Polynomial E),
          (∃ idx, c₁ idx ≠ 0) →
          (∃ M : ∀ s : Fin d, Fin (n₁ s) → Fin (n₂ s) → Polynomial E,
            ∀ idx₁, c₁ idx₁ = ∑ idx₂, c₂ idx₂ * ∏ s, M s (idx₁ s) (idx₂ s)) →
          pPoly b n₁ c₁ ≤ pPoly b n₂ c₂) := by
  intro E _ d hd H_E
  refine ⟨fun b n c => pPoly H_E b n c,
    fun b n c hc => tendsto_pPoly H_E b hc,
    fun b hb n₁ n₂ c₁ c₂ h₁ h₂ => pPoly_kron_eq H_E hb h₁ h₂,
    fun b hb n₁ n₂ c₁ c₂ h₁ hres => pPoly_mono H_E hb h₁ ?_⟩
  obtain ⟨M, hM⟩ := hres
  exact ⟨M, fun _ _ _ => trivial, hM⟩

end FinalSolution
