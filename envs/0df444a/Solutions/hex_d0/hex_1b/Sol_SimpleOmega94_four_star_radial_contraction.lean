-- Prove2me | solution 1 for SimpleOmega94.four_star_radial_contraction
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-12-14T16:18:38.070459+00:00
-- url     : https://prove2.me/submissions/ab837f67-acae-434f-b9d8-7a8d896d9d32

import Definitions.hex_68.hex_eb.Def_SimpleOmega94_SpectralSpace
import Theorems.hex_72.hex_84.Thm_SimpleOmega94_price_basics
import Mathlib.Analysis.Calculus.Deriv.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Data.Fin.VecNotation
import Mathlib.GroupTheory.Perm.Basic
import Mathlib.LinearAlgebra.Lagrange
import Mathlib.Algebra.MvPolynomial.Basic
import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Data.Nat.Factorial.Basic

set_option autoImplicit false

open Filter Topology BigOperators PiTensorProduct TensorProduct
open scoped Classical

noncomputable section

namespace SimpleOmega94.FourStarRadialContraction

/-! ## Section 0: Accessors for `price_basics`, `coordTensor` / `polyMulKObj` toolkit, and general `polyProfile` -/

private lemma pb_scale_nonneg {K : Type} [Field K] {d : ℕ} {hd : 1 < d} (P : Price K d hd) :
    0 ≤ P.scale := (SimpleOmega94.price_basics.1 K hd P).1

private lemma pb_eval_nonneg {K : Type} [Field K] {d : ℕ} {hd : 1 < d} (P : Price K d hd)
    {X : MME.TensorObj K d} (hX : X.t ≠ 0) : 0 ≤ P.eval X :=
  (SimpleOmega94.price_basics.1 K hd P).2.1 X hX

private lemma pb_eval_mono {K : Type} [Field K] {d : ℕ} {hd : 1 < d} (P : Price K d hd)
    {X Y : MME.TensorObj K d} (hXY : MME.TensorObj.Restrict X Y) (hX : X.t ≠ 0) :
    P.eval X ≤ P.eval Y :=
  (SimpleOmega94.price_basics.1 K hd P).2.2.1 X Y hXY hX

private lemma pb_eval_iso {K : Type} [Field K] {d : ℕ} {hd : 1 < d} (P : Price K d hd)
    {X Y : MME.TensorObj K d} (hXY : MME.TensorObj.Isomorphic X Y) (hX : X.t ≠ 0) (hY : Y.t ≠ 0) :
    P.eval X = P.eval Y :=
  le_antisymm (pb_eval_mono P hXY.1 hX) (pb_eval_mono P hXY.2 hY)

private lemma pb_eval_kron {K : Type} [Field K] {d : ℕ} {hd : 1 < d} (P : Price K d hd)
    {X Y : MME.TensorObj K d} (hX : X.t ≠ 0) (hY : Y.t ≠ 0) :
    P.eval (MME.TensorObj.kron X Y) = P.eval X + P.eval Y :=
  (SimpleOmega94.price_basics.1 K hd P).2.2.2.1 X Y hX hY

private lemma pb_eval_kronPow {K : Type} [Field K] {d : ℕ} {hd : 1 < d} (P : Price K d hd)
    {X : MME.TensorObj K d} (n : ℕ) (hX : X.t ≠ 0) :
    P.eval (kronPow X n) = (n : ℝ) * P.eval X :=
  (SimpleOmega94.price_basics.1 K hd P).2.2.2.2.1 X n hX

private lemma pb_eval_diag {K : Type} [Field K] {d : ℕ} {hd : 1 < d} (P : Price K d hd)
    {q : ℕ} (hq : 0 < q) :
    P.eval (MME.TensorObj.diagObj K d q) = P.scale * Real.log (q : ℝ) :=
  (SimpleOmega94.price_basics.1 K hd P).2.2.2.2.2.1 q hq

private lemma pb_eval_sum {K : Type} [Field K] {d : ℕ} {hd : 1 < d} (P : Price K d hd)
    (n : Fin d → ℕ) {m : ℕ} (hm : 0 < m)
    (f : Fin m → PiTensorProduct K (finSpace K n)) (B : ℝ)
    (hsum : (∑ j : Fin m, f j) ≠ 0)
    (hB : ∀ j : Fin m, f j ≠ 0 → P.eval (mkFinObj K n (f j)) ≤ B) :
    P.eval (mkFinObj K n (∑ j : Fin m, f j)) ≤ B + P.scale * Real.log (m : ℝ) :=
  (SimpleOmega94.price_basics.1 K hd P).2.2.2.2.2.2 n hm f B hsum hB

private lemma pb_dist_le_scale {K : Type} [Field K] {d : ℕ} {hd : 1 < d} (P : Price K d hd)
    (i j : Fin d) : P.dist i j ≤ P.scale :=
  (SimpleOmega94.price_basics.2.2.1 K hd P).2.2.2.2.1 i j

private lemma pb_eval_edge {K : Type} [Field K] {d : ℕ} {hd : 1 < d} (P : Price K d hd)
    (i j : Fin d) {q : ℕ} (hq : 0 < q) :
    P.eval (edgeObj K d i j q) = P.dist i j * Real.log (q : ℝ) :=
  (SimpleOmega94.price_basics.2.2.1 K hd P).2.2.2.2.2 i j q hq

private lemma pb_poly_degen {K : Type} [Field K] [Infinite K] {d : ℕ} {hd : 1 < d}
    (P : Price K d hd) (n : Fin d → ℕ) (c : (∀ s : Fin d, Fin (n s)) → Polynomial K)
    (X : MME.TensorObj K d) (hX : X.t ≠ 0)
    (h0 : (coordTensor K n (fun idx => (c idx).eval 0)).t ≠ 0)
    (hε : ∀ ε : K, ε ≠ 0 →
      MME.TensorObj.Restrict (coordTensor K n (fun idx => (c idx).eval ε)) X) :
    P.eval (coordTensor K n (fun idx => (c idx).eval 0)) ≤ P.eval X :=
  SimpleOmega94.price_basics.2.2.2.2.2.2.1 K hd P n c X hX h0 hε

/-! ### Coordinate tensor helpers -/

private lemma tprod_basis_coord_sum {K : Type} [Field K] {d : ℕ} {n : Fin d → ℕ}
    (c : (∀ s : Fin d, Fin (n s)) → K) (idx : ∀ s : Fin d, Fin (n s)) :
    (constantBaseRingEquiv (Fin d) K)
      (PiTensorProduct.map (fun s => LinearMap.proj (idx s))
        (∑ j : ∀ s : Fin d, Fin (n s),
          c j • tprod K (s := finSpace K n) (fun s => Pi.single (j s) (1 : K)))) = c idx := by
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

private lemma tprod_basis_coord {K : Type} [Field K] {d : ℕ} {n : Fin d → ℕ}
    (c : (∀ s : Fin d, Fin (n s)) → K) (idx : ∀ s : Fin d, Fin (n s)) :
    (constantBaseRingEquiv (Fin d) K)
      (PiTensorProduct.map (fun s => LinearMap.proj (idx s)) (coordTensor K n c).t) = c idx :=
  tprod_basis_coord_sum c idx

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
      apply PiTensorProduct.ext; apply MultilinearMap.ext; intro v
      simp only [LinearMap.compMultilinearMap_apply, LinearMap.coe_comp, Function.comp_apply,
        PiTensorProduct.map_tprod, AlgEquiv.toLinearMap_apply, constantBaseRingEquiv_tprod,
        Module.Basis.coord_apply, LinearMap.proj_apply]
      have hb := (Basis.piTensorProduct_repr_tprod_apply b v idx).symm
      simp [b, B, Pi.basisFun_repr]
    have := LinearMap.congr_fun key t
    simpa [Module.Basis.coord_apply] using this
  rw [← hcoord t₁, ← hcoord t₂, h idx]

private lemma mkFinObj_eq_of_t_eq {K : Type} [Field K] {d : ℕ} {n : Fin d → ℕ}
    {t₁ t₂ : PiTensorProduct K (finSpace K n)} (h : t₁ = t₂) :
    mkFinObj K n t₁ = mkFinObj K n t₂ := by rw [h]

private lemma iso_of_linearEquivs {K : Type} [Field K] {d : ℕ}
    {X Y : MME.TensorObj K d}
    (e : ∀ s : Fin d, letI := X.acg; letI := X.mod; letI := Y.acg; letI := Y.mod;
      X.V s ≃ₗ[K] Y.V s)
    (hfwd : letI := X.acg; letI := X.mod; letI := Y.acg; letI := Y.mod;
      PiTensorProduct.map (fun s => (e s).toLinearMap) X.t = Y.t) :
    MME.TensorObj.Isomorphic X Y := by
  let := X.acg; let := X.mod; let := Y.acg; let := Y.mod
  refine ⟨⟨fun s => (e s).symm.toLinearMap, ?_⟩, ⟨fun s => (e s).toLinearMap, hfwd⟩⟩
  rw [← hfwd, ← LinearMap.comp_apply, ← PiTensorProduct.map_comp]
  have hcomp : (fun s => (e s).symm.toLinearMap ∘ₗ (e s).toLinearMap) = fun _ => LinearMap.id := by
    funext s; ext x; exact (e s).left_inv x
  rw [hcomp, PiTensorProduct.map_id, LinearMap.id_apply]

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
      ∃ M : ∀ s : Fin d, Fin (n₁ s) → Fin (n₂ s) → K,
        ∀ idx₁ : ∀ s : Fin d, Fin (n₁ s),
          c₁ idx₁ = ∑ idx₂ : ∀ s : Fin d, Fin (n₂ s),
            c₂ idx₂ * ∏ s : Fin d, M s (idx₁ s) (idx₂ s) := by
  constructor
  · rintro ⟨g, hg⟩
    let g' : ∀ s : Fin d, finSpace K n₂ s →ₗ[K] finSpace K n₁ s := g
    refine ⟨fun s i j => g' s (Pi.single j (1 : K)) i, fun idx₁ => ?_⟩
    have hL := tprod_basis_coord c₁ idx₁
    rw [← hg] at hL
    have hL' : (constantBaseRingEquiv (Fin d) K)
        (PiTensorProduct.map (fun s => LinearMap.proj (idx₁ s))
          (PiTensorProduct.map g'
            (∑ idx₂ : ∀ s : Fin d, Fin (n₂ s),
              c₂ idx₂ • tprod K (s := finSpace K n₂) (fun s => Pi.single (idx₂ s) (1 : K))))) =
        c₁ idx₁ := hL
    rw [← hL', map_sum, map_sum, map_sum]
    refine Finset.sum_congr rfl fun idx₂ _ => ?_
    simp only [map_smul, PiTensorProduct.map_tprod, constantBaseRingEquiv_tprod,
      LinearMap.proj_apply, smul_eq_mul]
  · rintro ⟨M, hM⟩
    let g : ∀ s : Fin d, finSpace K n₂ s →ₗ[K] finSpace K n₁ s := fun s =>
      { toFun := fun v i => ∑ j : Fin (n₂ s), M s i j * v j
        map_add' := fun u v => by ext i; simp [mul_add, Finset.sum_add_distrib]
        map_smul' := fun a v => by
          ext i; simp [Finset.mul_sum]; refine Finset.sum_congr rfl fun j _ => by ring }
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

private lemma coordTensor_restrict_diag_scale {K : Type} [Field K] {d : ℕ} {n : Fin d → ℕ}
    (c₁ c₂ : (∀ s : Fin d, Fin (n s)) → K)
    (w : ∀ s : Fin d, Fin (n s) → K)
    (h : ∀ idx, c₁ idx = c₂ idx * ∏ s : Fin d, w s (idx s)) :
    MME.TensorObj.Restrict (coordTensor K n c₁) (coordTensor K n c₂) := by
  rw [coordTensor_restrict_iff]
  refine ⟨fun s i j => if i = j then w s i else 0, fun idx₁ => ?_⟩
  rw [Finset.sum_eq_single idx₁]
  · simp [h idx₁]
  · intro idx₂ _ hne
    have hex : ∃ s, idx₁ s ≠ idx₂ s := by
      by_contra hall; push Not at hall; exact hne (funext fun s => (hall s).symm)
    obtain ⟨s₀, hs₀⟩ := hex
    rw [Finset.prod_eq_zero (Finset.mem_univ s₀) (if_neg hs₀), mul_zero]
  · intro hmem; exact absurd (Finset.mem_univ _) hmem

private lemma coordTensor_iso_of_equiv {K : Type} [Field K] {d : ℕ} {n₁ n₂ : Fin d → ℕ}
    (e : ∀ s : Fin d, Fin (n₁ s) ≃ Fin (n₂ s))
    (c₁ : (∀ s : Fin d, Fin (n₁ s)) → K) (c₂ : (∀ s : Fin d, Fin (n₂ s)) → K)
    (h : ∀ idx₁, c₁ idx₁ = c₂ (fun s => e s (idx₁ s))) :
    MME.TensorObj.Isomorphic (coordTensor K n₁ c₁) (coordTensor K n₂ c₂) := by
  constructor
  · rw [coordTensor_restrict_iff]
    refine ⟨fun s i j => if e s i = j then 1 else 0, fun idx₁ => ?_⟩
    rw [Finset.sum_eq_single (fun s => e s (idx₁ s))]
    · simp [h idx₁]
    · intro idx₂ _ hne
      have hex : ∃ s, e s (idx₁ s) ≠ idx₂ s := by
        by_contra hall; push Not at hall; exact hne (funext fun s => (hall s).symm)
      obtain ⟨s₀, hs₀⟩ := hex
      rw [Finset.prod_eq_zero (Finset.mem_univ s₀) (if_neg hs₀), mul_zero]
    · intro hmem; exact absurd (Finset.mem_univ _) hmem
  · rw [coordTensor_restrict_iff]
    refine ⟨fun s j i => if (e s).symm j = i then 1 else 0, fun idx₂ => ?_⟩
    rw [Finset.sum_eq_single (fun s => (e s).symm (idx₂ s))]
    · simp [h, Equiv.apply_symm_apply]
    · intro idx₁ _ hne
      have hex : ∃ s, (e s).symm (idx₂ s) ≠ idx₁ s := by
        by_contra hall; push Not at hall; exact hne (funext fun s => (hall s).symm)
      obtain ⟨s₀, hs₀⟩ := hex
      rw [Finset.prod_eq_zero (Finset.mem_univ s₀) (if_neg hs₀), mul_zero]
    · intro hmem; exact absurd (Finset.mem_univ _) hmem

private lemma interchange_tprod_gen {K : Type} [Field K] {d : ℕ}
    {V W : Fin d → Type} [∀ i, AddCommGroup (V i)] [∀ i, Module K (V i)]
    [∀ i, AddCommGroup (W i)] [∀ i, Module K (W i)]
    (v : ∀ i, V i) (w : ∀ i, W i) :
    MME.interchange (tprod K v) (tprod K w) = tprod K (fun i => v i ⊗ₜ[K] w i) := by
  show (MME.interchange (tprod K v)) (tprod K w) = _
  unfold MME.interchange; rw [PiTensorProduct.lift.tprod]
  show (PiTensorProduct.lift (MME.interchangeInner v)) (tprod K w) = _
  rw [PiTensorProduct.lift.tprod]; rfl

private lemma coordTensor_kron_iso {K : Type} [Field K] {d : ℕ}
    {n₁ n₂ : Fin d → ℕ}
    (c₁ : (∀ s : Fin d, Fin (n₁ s)) → K) (c₂ : (∀ s : Fin d, Fin (n₂ s)) → K) :
    MME.TensorObj.Isomorphic
      (MME.TensorObj.kron (coordTensor K n₁ c₁) (coordTensor K n₂ c₂))
      (coordTensor K (fun s => n₁ s * n₂ s) fun idx =>
        c₁ (fun s => (finProdFinEquiv.symm (idx s)).1) *
        c₂ (fun s => (finProdFinEquiv.symm (idx s)).2)) := by
  let b₁ (s : Fin d) := Pi.basisFun K (Fin (n₁ s))
  let b₂ (s : Fin d) := Pi.basisFun K (Fin (n₂ s))
  let b₁₂ (s : Fin d) := Pi.basisFun K (Fin (n₁ s * n₂ s))
  let e_lin (s : Fin d) :
      ((Fin (n₁ s) → K) ⊗[K] (Fin (n₂ s) → K)) ≃ₗ[K] (Fin (n₁ s * n₂ s) → K) :=
    ((b₁ s).tensorProduct (b₂ s)).equiv (b₁₂ s) finProdFinEquiv
  have he_tmul : ∀ (s : Fin d) (i : Fin (n₁ s)) (j : Fin (n₂ s)),
      e_lin s ((Pi.single i (1 : K) : Fin (n₁ s) → K) ⊗ₜ[K]
        (Pi.single j (1 : K) : Fin (n₂ s) → K)) =
      Pi.single (finProdFinEquiv (i, j)) (1 : K) := by
    intro s i j
    have h1 : (Pi.single i (1 : K) : Fin (n₁ s) → K) = b₁ s i := by
      ext x; simp [b₁, Pi.basisFun_apply, Pi.single_apply]
    have h2 : (Pi.single j (1 : K) : Fin (n₂ s) → K) = b₂ s j := by
      ext x; simp [b₂, Pi.basisFun_apply, Pi.single_apply]
    have h3 : (Pi.single (finProdFinEquiv (i, j)) (1 : K) : Fin (n₁ s * n₂ s) → K) =
        b₁₂ s (finProdFinEquiv (i, j)) := by
      ext x; simp [b₁₂, Pi.basisFun_apply, Pi.single_apply]
    rw [h1, h2, h3, ← Module.Basis.tensorProduct_apply (b₁ s) (b₂ s) i j]
    exact Module.Basis.equiv_apply _ _ _ _
  let c₁₂ : (∀ s : Fin d, Fin (n₁ s * n₂ s)) → K := fun idx =>
    c₁ (fun s => (finProdFinEquiv.symm (idx s)).1) *
    c₂ (fun s => (finProdFinEquiv.symm (idx s)).2)
  have hfwd : PiTensorProduct.map (R := K)
      (s := fun s => (Fin (n₁ s) → K) ⊗[K] (Fin (n₂ s) → K))
      (t := finSpace K (fun s => n₁ s * n₂ s))
      (fun s => (e_lin s).toLinearMap)
      ((MME.TensorObj.kron (coordTensor K n₁ c₁) (coordTensor K n₂ c₂)).t :
        PiTensorProduct K (fun s => (Fin (n₁ s) → K) ⊗[K] (Fin (n₂ s) → K))) =
      ((coordTensor K (fun s => n₁ s * n₂ s) c₁₂).t :
        PiTensorProduct K (finSpace K (fun s => n₁ s * n₂ s))) := by
    change PiTensorProduct.map (R := K)
      (s := fun s => (Fin (n₁ s) → K) ⊗[K] (Fin (n₂ s) → K))
      (t := finSpace K (fun s => n₁ s * n₂ s))
      (fun s => (e_lin s).toLinearMap)
      (MME.interchange
        (∑ idx₁, c₁ idx₁ • tprod K (s := finSpace K n₁) (fun s => Pi.single (idx₁ s) (1 : K)))
        (∑ idx₂, c₂ idx₂ • tprod K (s := finSpace K n₂) (fun s => Pi.single (idx₂ s) (1 : K)))) =
      ∑ idx, c₁₂ idx • tprod K (s := finSpace K (fun s => n₁ s * n₂ s))
        (fun s => Pi.single (idx s) (1 : K))
    have hlin1 : MME.interchange
        (∑ idx₁ : ∀ s : Fin d, Fin (n₁ s),
          c₁ idx₁ • tprod K (s := finSpace K n₁) (fun s => Pi.single (idx₁ s) (1 : K))) =
        ∑ idx₁ : ∀ s : Fin d, Fin (n₁ s),
          c₁ idx₁ • MME.interchange (W := finSpace K n₂)
            (tprod K (s := finSpace K n₁) (fun s => Pi.single (idx₁ s) (1 : K))) := by
      rw [map_sum]; refine Finset.sum_congr rfl fun _ _ => map_smul ..
    rw [hlin1, LinearMap.sum_apply, map_sum]
    have hstep : ∀ idx₁ : ∀ s : Fin d, Fin (n₁ s),
        PiTensorProduct.map (R := K)
          (s := fun s => (Fin (n₁ s) → K) ⊗[K] (Fin (n₂ s) → K))
          (t := finSpace K (fun s => n₁ s * n₂ s))
          (fun s => (e_lin s).toLinearMap)
          (c₁ idx₁ • MME.interchange (W := finSpace K n₂)
            (tprod K (s := finSpace K n₁) (fun s => Pi.single (idx₁ s) (1 : K)))
            (∑ idx₂, c₂ idx₂ • tprod K (s := finSpace K n₂) (fun s => Pi.single (idx₂ s) (1 : K)))) =
        ∑ idx₂, (c₁ idx₁ * c₂ idx₂) •
          tprod K (s := finSpace K (fun s => n₁ s * n₂ s))
            (fun s => Pi.single (finProdFinEquiv (idx₁ s, idx₂ s)) (1 : K)) := by
      intro idx₁
      rw [map_smul, map_sum, map_sum, Finset.smul_sum]
      refine Finset.sum_congr rfl fun idx₂ _ => ?_
      rw [map_smul, map_smul, smul_smul, interchange_tprod_gen, PiTensorProduct.map_tprod]
      congr 2; funext s; exact he_tmul s (idx₁ s) (idx₂ s)
    simp_rw [LinearMap.smul_apply, hstep]
    let eAll : (∀ s : Fin d, Fin (n₁ s)) × (∀ s : Fin d, Fin (n₂ s)) ≃
        (∀ s : Fin d, Fin (n₁ s * n₂ s)) :=
      { toFun := fun p s => finProdFinEquiv (p.1 s, p.2 s)
        invFun := fun idx =>
          (fun s => (finProdFinEquiv.symm (idx s)).1, fun s => (finProdFinEquiv.symm (idx s)).2)
        left_inv := fun ⟨p1, p2⟩ => by ext s <;> simp
        right_inv := fun idx => by funext s; exact Equiv.apply_symm_apply finProdFinEquiv (idx s) }
    rw [← Fintype.sum_prod_type', ← Equiv.sum_comp eAll]
    refine Finset.sum_congr rfl fun ⟨idx₁, idx₂⟩ _ => ?_
    congr 1; dsimp only [eAll, c₁₂]; congr 1 <;> (congr 1; funext s; simp)
  exact iso_of_linearEquivs (X := MME.TensorObj.kron (coordTensor K n₁ c₁) (coordTensor K n₂ c₂))
    (Y := coordTensor K (fun s => n₁ s * n₂ s) c₁₂) e_lin hfwd

private def finFunEquiv (m r : ℕ) : (Fin r → Fin m) ≃ Fin (m ^ r) :=
  Fintype.equivFinOfCardEq (by simp)

private lemma coordTensor_kronPow_iso {K : Type} [Field K] {d : ℕ}
    (n : Fin d → ℕ) (c : (∀ s : Fin d, Fin (n s)) → K) (r : ℕ) :
    MME.TensorObj.Isomorphic (kronPow (coordTensor K n c) r)
      (coordTensor K (fun s => n s ^ r) fun idx =>
        ∏ t : Fin r, c (fun s => (finFunEquiv (n s) r).symm (idx s) t)) := by
  induction r with
  | zero =>
    let e0 (s : Fin d) : K ≃ₗ[K] (Fin (n s ^ 0) → K) :=
      { toFun := fun x _ => x
        invFun := fun v => v ⟨0, by simp⟩
        map_add' := fun _ _ => rfl
        map_smul' := fun _ _ => rfl
        left_inv := fun _ => rfl
        right_inv := fun v => by
          ext i; have hi : i = ⟨0, by simp⟩ := Fin.ext (by change i.1 = 0; have := i.2; simp at this; omega)
          rw [hi] }
    refine iso_of_linearEquivs (X := MME.TensorObj.oneObj)
      (Y := coordTensor K (fun s => n s ^ 0) (fun _ => (1 : K))) e0 ?_
    change PiTensorProduct.map (R := K) (s := fun _ : Fin d => K) (t := finSpace K (fun s => n s ^ 0))
      (fun s => (e0 s).toLinearMap) (tprod K (fun _ : Fin d => (1 : K))) =
      (coordTensor K (fun s => n s ^ 0) (fun _ => (1 : K))).t
    rw [PiTensorProduct.map_tprod]
    apply coordTensor_ext_t; intro idx
    rw [tprod_basis_coord, PiTensorProduct.map_tprod, constantBaseRingEquiv_tprod]
    exact Finset.prod_eq_one fun _ _ => rfl
  | succ r ih =>
    have hmul := MME.TensorQ.mul_respects_iso ih (MME.TensorObj.Isomorphic.refl (coordTensor K n c))
    refine hmul.trans ((coordTensor_kron_iso _ _).trans ?_)
    let snocEquiv (m : ℕ) : (Fin r → Fin m) × Fin m ≃ (Fin (r + 1) → Fin m) :=
      { toFun := fun p => Fin.snoc p.1 p.2
        invFun := fun f => (Fin.init f, f (Fin.last r))
        left_inv := fun ⟨f, x⟩ => Prod.ext (by simp) (by simp)
        right_inv := fun f => Fin.snoc_init_self f }
    let eS (s : Fin d) : Fin (n s ^ r * n s) ≃ Fin (n s ^ (r + 1)) :=
      (finProdFinEquiv.symm.trans
        (((finFunEquiv (n s) r).symm.prodCongr (Equiv.refl (Fin (n s)))).trans
          ((snocEquiv (n s)).trans (finFunEquiv (n s) (r + 1)))))
    refine coordTensor_iso_of_equiv eS _ _ fun idx => ?_
    rw [Fin.prod_univ_castSucc]
    congr 1
    · refine Finset.prod_congr rfl fun t _ => ?_
      congr 1; funext s
      have h1 : (finFunEquiv (n s) (r + 1)).symm (eS s (idx s)) =
          Fin.snoc ((finFunEquiv (n s) r).symm (finProdFinEquiv.symm (idx s)).1)
            (finProdFinEquiv.symm (idx s)).2 := by simp [eS, snocEquiv]
      rw [h1, Fin.snoc_castSucc]
    · congr 1; funext s
      have h1 : (finFunEquiv (n s) (r + 1)).symm (eS s (idx s)) =
          Fin.snoc ((finFunEquiv (n s) r).symm (finProdFinEquiv.symm (idx s)).1)
            (finProdFinEquiv.symm (idx s)).2 := by simp [eS, snocEquiv]
      rw [h1, Fin.snoc_last]

private lemma diagObj_eq_coordTensor {K : Type} [Field K] {d : ℕ} (hd : 0 < d) (q : ℕ) :
    MME.TensorObj.diagObj K d q =
      coordTensor K (fun _ : Fin d => q) (fun idx =>
        if ∀ s : Fin d, idx s = idx ⟨0, hd⟩ then 1 else 0) := by
  let c : (Fin d → Fin q) → K := fun idx => if ∀ s : Fin d, idx s = idx ⟨0, hd⟩ then 1 else 0
  have ht : (MME.TensorObj.diagObj K d q).t = (coordTensor K (fun _ : Fin d => q) c).t := by
    apply coordTensor_ext_t; intro idx
    rw [tprod_basis_coord]
    change (constantBaseRingEquiv (Fin d) K)
      (PiTensorProduct.map (fun s => LinearMap.proj (idx s))
        (∑ j : Fin q, tprod K (s := finSpace K (fun _ => q)) (fun _ => Pi.single j (1 : K)))) = c idx
    rw [map_sum, map_sum]; dsimp only [c]
    by_cases hall : ∀ s : Fin d, idx s = idx ⟨0, hd⟩
    · rw [if_pos hall, Finset.sum_eq_single (idx ⟨0, hd⟩)]
      · simp only [PiTensorProduct.map_tprod, constantBaseRingEquiv_tprod, LinearMap.proj_apply]
        exact Finset.prod_eq_one fun s _ => by rw [hall s, Pi.single_eq_same]
      · intro j _ hj
        simp only [PiTensorProduct.map_tprod, constantBaseRingEquiv_tprod, LinearMap.proj_apply]
        exact Finset.prod_eq_zero (Finset.mem_univ (⟨0, hd⟩ : Fin d))
          (by simp [Pi.single_eq_of_ne (Ne.symm hj)])
      · intro h; exact absurd (Finset.mem_univ _) h
    · rw [if_neg hall]
      refine Finset.sum_eq_zero fun j _ => ?_
      simp only [PiTensorProduct.map_tprod, constantBaseRingEquiv_tprod, LinearMap.proj_apply]
      have hex : ∃ s : Fin d, idx s ≠ j := by
        by_contra h; push Not at h
        exact hall fun s => (h s).trans (h ⟨0, hd⟩).symm
      obtain ⟨s₀, hs₀⟩ := hex
      exact Finset.prod_eq_zero (Finset.mem_univ s₀) (by simp [Pi.single_eq_of_ne hs₀])
  exact mkFinObj_eq_of_t_eq ht

private lemma diagObj_ne_zero {K : Type} [Field K] {d : ℕ} (hd : 0 < d) {q : ℕ} (hq : 0 < q) :
    (MME.TensorObj.diagObj K d q).t ≠ 0 := by
  rw [diagObj_eq_coordTensor hd q, coordTensor_t_ne_zero_iff]
  exact ⟨fun _ => ⟨0, hq⟩, by simp⟩

private lemma edgeObj_eq_coordTensor {K : Type} [Field K] {d : ℕ} {i j : Fin d} (hij : i ≠ j)
    (q : ℕ) :
    edgeObj K d i j q =
      coordTensor K (fun s => if s = i ∨ s = j then q else 1) (fun idx =>
        if (idx i).1 = (idx j).1 then 1 else 0) := by
  unfold edgeObj; rw [dif_neg hij]
  let dims : Fin d → ℕ := fun s => if s = i ∨ s = j then q else 1
  let c : (∀ s : Fin d, Fin (dims s)) → K := fun idx => if (idx i).1 = (idx j).1 then 1 else 0
  apply mkFinObj_eq_of_t_eq (n := dims)
  apply coordTensor_ext_t; intro idx
  rw [tprod_basis_coord_sum]
  change (constantBaseRingEquiv (Fin d) K)
    (PiTensorProduct.map (fun s => LinearMap.proj (idx s))
      (∑ k : Fin q, tprod K (s := finSpace K dims) fun s =>
        if hs : s = i ∨ s = j then
          Pi.single (⟨k.1, by simp only [dims, if_pos hs]; exact k.2⟩ : Fin (dims s)) (1 : K)
        else
          Pi.single (⟨0, by simp only [dims, if_neg hs]; omega⟩ : Fin (dims s)) (1 : K))) = c idx
  rw [map_sum, map_sum]; dsimp only [c]
  by_cases heq : (idx i).1 = (idx j).1
  · rw [if_pos heq]
    have hi_lt : (idx i).1 < q := by simpa using (idx i).2
    rw [Finset.sum_eq_single (⟨(idx i).1, hi_lt⟩ : Fin q)]
    · simp only [PiTensorProduct.map_tprod, constantBaseRingEquiv_tprod, LinearMap.proj_apply]
      refine Finset.prod_eq_one fun s _ => ?_
      by_cases hs : s = i ∨ s = j
      · rw [dif_pos hs]
        have hfin : (⟨(idx i).1, by simp only [dims, if_pos hs]; exact hi_lt⟩ : Fin (dims s)) = idx s := by
          apply Fin.ext
          rcases hs with rfl | rfl
          · rfl
          · exact heq
        rw [hfin, Pi.single_eq_same]
      · rw [dif_neg hs]
        have h0 : idx s = ⟨0, by simp only [if_neg hs]; omega⟩ := by
          apply Fin.ext; change (idx s).1 = 0; have h : (idx s).1 < 1 := by simpa [hs] using (idx s).2
          omega
        rw [h0, Pi.single_eq_same]
    · intro k _ hk
      simp only [PiTensorProduct.map_tprod, constantBaseRingEquiv_tprod, LinearMap.proj_apply]
      refine Finset.prod_eq_zero (Finset.mem_univ i) ?_
      rw [dif_pos (Or.inl rfl)]
      have hne : idx i ≠ ⟨k.1, by simp⟩ := fun h => hk (Fin.ext (congrArg Fin.val h).symm)
      simp [Pi.single_eq_of_ne hne]
    · intro h; exact absurd (Finset.mem_univ _) h
  · rw [if_neg heq]
    refine Finset.sum_eq_zero fun k _ => ?_
    simp only [PiTensorProduct.map_tprod, constantBaseRingEquiv_tprod, LinearMap.proj_apply]
    by_cases hki : (idx i).1 = k.1
    · refine Finset.prod_eq_zero (Finset.mem_univ j) ?_
      rw [dif_pos (Or.inr rfl)]
      have hne : idx j ≠ ⟨k.1, by simp⟩ := fun h => heq (hki.trans (congrArg Fin.val h).symm)
      simp [Pi.single_eq_of_ne hne]
    · refine Finset.prod_eq_zero (Finset.mem_univ i) ?_
      rw [dif_pos (Or.inl rfl)]
      have hne : idx i ≠ ⟨k.1, by simp⟩ := fun h => hki (congrArg Fin.val h)
      simp [Pi.single_eq_of_ne hne]

private lemma edgeObj_ne_zero {K : Type} [Field K] {d : ℕ} {i j : Fin d} (hij : i ≠ j)
    {q : ℕ} (hq : 0 < q) : (edgeObj K d i j q).t ≠ 0 := by
  rw [edgeObj_eq_coordTensor hij q, coordTensor_t_ne_zero_iff]
  exact ⟨fun s => ⟨0, by split_ifs <;> omega⟩, by simp⟩

private lemma polyMulKObj_eq_coordTensor {K : Type} [Field K] {k : ℕ} (hk : 2 ≤ k)
    (out : Fin k) (L : Fin k → ℕ) (_hL : ∀ j : Fin k, j ≠ out → 0 < L j) :
    polyMulKObj K out L =
      coordTensor K (fun s => if s = out then ∑ j ∈ Finset.univ.erase out, L j else L s)
        (fun idx => if (idx out).1 = ∑ j ∈ Finset.univ.erase out, (idx j).1 then 1 else 0) := by
  unfold polyMulKObj
  let outDim : ℕ := ∑ j ∈ Finset.univ.erase out, L j
  let dims : Fin k → ℕ := fun s => if s = out then outDim else L s
  let c : (∀ s : Fin k, Fin (dims s)) → K :=
    fun idx => if (idx out).1 = ∑ j ∈ Finset.univ.erase out, (idx j).1 then 1 else 0
  apply mkFinObj_eq_of_t_eq (n := dims)
  apply coordTensor_ext_t; intro idx
  rw [tprod_basis_coord_sum]
  change (constantBaseRingEquiv (Fin k) K)
    (PiTensorProduct.map (fun s => LinearMap.proj (idx s))
      (∑ degs : (j : { j : Fin k // j ≠ out }) → Fin (L j.1),
        tprod K (s := finSpace K dims) fun s =>
          if hs : s = out then
            if hlt : (∑ j : { j : Fin k // j ≠ out }, (degs j).1) < dims s then
              Pi.single (⟨∑ j : { j : Fin k // j ≠ out }, (degs j).1, hlt⟩ : Fin (dims s)) (1 : K)
            else 0
          else
            Pi.single (⟨(degs ⟨s, hs⟩).1, by simp only [dims, if_neg hs]; exact (degs ⟨s, hs⟩).2⟩ :
              Fin (dims s)) (1 : K))) = c idx
  rw [map_sum, map_sum]; dsimp only [c]
  let deg0 : (j : { j : Fin k // j ≠ out }) → Fin (L j.1) := fun j =>
    ⟨(idx j.1).1, by have h := (idx j.1).2; simp only [if_neg j.2] at h; exact h⟩
  have hsum_deg0 : (∑ j : { j : Fin k // j ≠ out }, (deg0 j).1) =
      ∑ j ∈ Finset.univ.erase out, (idx j).1 :=
    (Finset.sum_subtype (Finset.univ.erase out) (fun j => by simp) (fun j => (idx j).1)).symm
  have hsum_lt : (∑ j : { j : Fin k // j ≠ out }, (deg0 j).1) < dims out := by
    rw [hsum_deg0]; simp only [dims, ↓reduceIte, outDim]
    have hne : (Finset.univ.erase out).Nonempty := by
      have hcard : (Finset.univ.erase out).card = k - 1 := by simp
      exact Finset.card_pos.mp (by omega)
    exact Finset.sum_lt_sum_of_nonempty hne fun j hj => by
      have hne' : j ≠ out := Finset.ne_of_mem_erase hj
      have h := (idx j).2; simp only [if_neg hne'] at h; exact h
  rw [Finset.sum_eq_single deg0]
  · simp only [PiTensorProduct.map_tprod, constantBaseRingEquiv_tprod, LinearMap.proj_apply]
    rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ out)]
    have hrest : (∏ s ∈ Finset.univ.erase out,
        (if hs : s = out then
          if hlt : (∑ j : { j : Fin k // j ≠ out }, (deg0 j).1) < dims s then
            (Pi.single (⟨∑ j : { j : Fin k // j ≠ out }, (deg0 j).1, hlt⟩ : Fin (dims s)) (1 : K) :
              finSpace K dims s)
          else 0
        else
          Pi.single (⟨(deg0 ⟨s, hs⟩).1, by simp only [dims, if_neg hs]; exact (deg0 ⟨s, hs⟩).2⟩ :
            Fin (dims s)) (1 : K)) (idx s)) = 1 := by
      refine Finset.prod_eq_one fun s hs => ?_
      rw [dif_neg (Finset.ne_of_mem_erase hs)]; exact Pi.single_eq_same _ _
    rw [hrest, mul_one, dif_pos rfl, dif_pos hsum_lt, Pi.single_apply]
    by_cases hcond : (idx out).1 = ∑ j ∈ Finset.univ.erase out, (idx j).1
    · rw [if_pos hcond, if_pos (Fin.ext (by simpa [hsum_deg0] using hcond))]
    · rw [if_neg hcond, if_neg (fun h => hcond (by simpa [hsum_deg0] using congrArg Fin.val h))]
  · intro degs _ hne
    have hex : ∃ j : { j : Fin k // j ≠ out }, degs j ≠ deg0 j := by
      by_contra hall; push Not at hall; exact hne (funext hall)
    obtain ⟨⟨j₀, hj₀⟩, hjne⟩ := hex
    simp only [PiTensorProduct.map_tprod, constantBaseRingEquiv_tprod, LinearMap.proj_apply]
    refine Finset.prod_eq_zero (Finset.mem_univ j₀) ?_
    rw [dif_neg hj₀]
    have hne' : idx j₀ ≠ ⟨(degs ⟨j₀, hj₀⟩).1, by
        simp only [if_neg hj₀]; exact (degs ⟨j₀, hj₀⟩).2⟩ :=
      fun h => hjne (Fin.ext (congrArg Fin.val h).symm)
    simp [Pi.single_eq_of_ne hne']
  · intro h; exact absurd (Finset.mem_univ _) h

private lemma polyMulKObj_ne_zero {K : Type} [Field K] {k : ℕ} (hk : 2 ≤ k)
    (out : Fin k) (L : Fin k → ℕ) (hL : ∀ j : Fin k, j ≠ out → 0 < L j) :
    (polyMulKObj K out L).t ≠ 0 := by
  rw [polyMulKObj_eq_coordTensor hk out L hL, coordTensor_t_ne_zero_iff]
  have hout_pos : 0 < ∑ j ∈ Finset.univ.erase out, L j := by
    have hne : (Finset.univ.erase out).Nonempty := by
      have : (Finset.univ.erase out).card = k - 1 := by simp
      exact Finset.card_pos.mp (by omega)
    obtain ⟨j₀, hj₀⟩ := hne
    exact lt_of_lt_of_le (hL j₀ (Finset.ne_of_mem_erase hj₀))
      (Finset.single_le_sum (fun _ _ => Nat.zero_le _) hj₀)
  exact ⟨fun s => ⟨0, by by_cases hs : s = out <;> simp [hs, hout_pos, hL]⟩, by simp⟩

private lemma polyMulKObj_mono {K : Type} [Field K] {k : ℕ} (hk : 2 ≤ k)
    (out : Fin k) {L₁ L₂ : Fin k → ℕ}
    (hL₁ : ∀ j : Fin k, j ≠ out → 0 < L₁ j)
    (hle : ∀ j : Fin k, j ≠ out → L₁ j ≤ L₂ j) :
    MME.TensorObj.Restrict (polyMulKObj K out L₁) (polyMulKObj K out L₂) := by
  have hL₂ : ∀ j : Fin k, j ≠ out → 0 < L₂ j := fun j hj =>
    lt_of_lt_of_le (hL₁ j hj) (hle j hj)
  rw [polyMulKObj_eq_coordTensor hk out L₁ hL₁, polyMulKObj_eq_coordTensor hk out L₂ hL₂,
    coordTensor_restrict_iff]
  let d₁ (s : Fin k) : ℕ := if s = out then ∑ j ∈ Finset.univ.erase out, L₁ j else L₁ s
  let d₂ (s : Fin k) : ℕ := if s = out then ∑ j ∈ Finset.univ.erase out, L₂ j else L₂ s
  have hd_le : ∀ s : Fin k, d₁ s ≤ d₂ s := fun s => by
    dsimp only [d₁, d₂]; split_ifs with hs
    · exact Finset.sum_le_sum fun j hj => hle j (Finset.ne_of_mem_erase hj)
    · exact hle s hs
  refine ⟨fun s i j => if i.1 = j.1 then 1 else 0, fun idx₁ => ?_⟩
  let idx₂₀ : ∀ s : Fin k, Fin (d₂ s) := fun s => ⟨(idx₁ s).1, lt_of_lt_of_le (idx₁ s).2 (hd_le s)⟩
  rw [Finset.sum_eq_single idx₂₀]
  · simp [idx₂₀]
  · intro idx₂ _ hne
    have hex : ∃ s, (idx₁ s).1 ≠ (idx₂ s).1 := by
      by_contra hall; push Not at hall
      exact hne (funext fun s => Fin.ext (hall s).symm)
    obtain ⟨s₀, hs₀⟩ := hex
    rw [Finset.prod_eq_zero (Finset.mem_univ s₀) (if_neg hs₀), mul_zero]
  · intro h; exact absurd (Finset.mem_univ _) h

private lemma polyMulKObj_congr_iso {K : Type} [Field K] {k : ℕ} (hk : 2 ≤ k)
    (out : Fin k) {L₁ L₂ : Fin k → ℕ}
    (hL₁ : ∀ j : Fin k, j ≠ out → 0 < L₁ j)
    (heq : ∀ j : Fin k, j ≠ out → L₁ j = L₂ j) :
    MME.TensorObj.Isomorphic (polyMulKObj K out L₁) (polyMulKObj K out L₂) :=
  ⟨polyMulKObj_mono hk out hL₁ fun j hj => (heq j hj).le,
   polyMulKObj_mono hk out (fun j hj => by rw [← heq j hj]; exact hL₁ j hj) fun j hj => (heq j hj).ge⟩

private lemma relabelObj_diagObj_restrict {K : Type} [Field K] {d d' : ℕ}
    (f : Fin d' → Fin d) (q : ℕ) :
    MME.TensorObj.Restrict (relabelObj K f (MME.TensorObj.diagObj K d' q))
      (MME.TensorObj.diagObj K d q) := by
  let g (s : Fin d) : (Fin q → K) →ₗ[K]
      PiTensorProduct K (fun i : { a : Fin d' // f a = s } => Fin q → K) :=
    { toFun := fun v => ∑ j : Fin q, v j • tprod K (fun _ => (Pi.single j (1 : K) : Fin q → K))
      map_add' := fun u v => by
        simp_rw [Pi.add_apply, add_smul]; rw [Finset.sum_add_distrib]
      map_smul' := fun c v => by
        simp_rw [Pi.smul_apply, smul_eq_mul, mul_smul]; rw [← Finset.smul_sum]; rfl }
  refine ⟨g, ?_⟩
  let L := PiTensorProduct.lift (relabelMultilinear K f (MME.TensorObj.diagObj K d' q))
  change PiTensorProduct.map g
      (∑ j : Fin q, tprod K (s := fun _ : Fin d => Fin q → K) (fun _ => Pi.single j (1 : K))) =
    L (∑ j : Fin q, tprod K (s := (MME.TensorObj.diagObj K d' q).V) (fun _ => Pi.single j (1 : K)))
  rw [map_sum, map_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [PiTensorProduct.map_tprod]
  dsimp only [L]
  let v : ∀ i : Fin d', (MME.TensorObj.diagObj K d' q).V i := fun _ => Pi.single j (1 : K)
  have hlift : PiTensorProduct.lift (relabelMultilinear K f (MME.TensorObj.diagObj K d' q))
      (tprod K v) = relabelMultilinear K f (MME.TensorObj.diagObj K d' q) v :=
    PiTensorProduct.lift.tprod v
  erw [hlift]
  change tprod K (fun s : Fin d => g s (Pi.single j (1 : K))) =
    tprod K (fun s : Fin d => tprod K (fun _ : { a : Fin d' // f a = s } => (Pi.single j (1 : K) : Fin q → K)))
  congr 1; funext s
  change ∑ j' : Fin q, (Pi.single j (1 : K) : Fin q → K) j' •
      tprod K (fun _ : { a : Fin d' // f a = s } => (Pi.single j' (1 : K) : Fin q → K)) = _
  rw [Finset.sum_eq_single j]
  · simp
  · intro j' _ hj'; simp [Pi.single_eq_of_ne hj']
  · intro h; exact absurd (Finset.mem_univ _) h

private lemma relabelObj_id_iso {K : Type} [Field K] {d : ℕ} (X : MME.TensorObj K d) :
    MME.TensorObj.Isomorphic (relabelObj K id X) X := by
  let := X.acg; let := X.mod
  let e (s : Fin d) :
      PiTensorProduct K (fun i : { a : Fin d // a = s } => X.V i.1) ≃ₗ[K] X.V s :=
    have : Unique { a : Fin d // a = s } :=
      { default := ⟨s, rfl⟩, uniq := fun ⟨a, ha⟩ => Subtype.ext ha }
    PiTensorProduct.subsingletonEquiv (⟨s, rfl⟩ : { a : Fin d // a = s })
  refine iso_of_linearEquivs (X := relabelObj K id X) (Y := X) e ?_
  have key : PiTensorProduct.map (fun s => (e s).toLinearMap) ∘ₗ
      PiTensorProduct.lift (relabelMultilinear K id X) = LinearMap.id := by
    apply PiTensorProduct.ext; apply MultilinearMap.ext; intro v
    simp only [LinearMap.compMultilinearMap_apply, LinearMap.coe_comp, Function.comp_apply,
      PiTensorProduct.lift.tprod, LinearMap.id_apply]
    change PiTensorProduct.map (fun s => (e s).toLinearMap)
        (tprod K fun j : Fin d => tprod K (fun i : { a : Fin d // a = j } => v i.1)) =
      tprod K v
    rw [PiTensorProduct.map_tprod]
    congr 1; funext s
    let : Unique { a : Fin d // a = s } :=
      { default := ⟨s, rfl⟩, uniq := fun ⟨a, ha⟩ => Subtype.ext ha }
    exact PiTensorProduct.subsingletonEquiv_apply_tprod _ _
  exact LinearMap.congr_fun key X.t

/-! ### General `polyMulKObj` Lagrange upper bound, supermultiplicativity, and `polyProfile` -/

private lemma polyMulKObj_restrict_diag {K : Type} [Field K] [Infinite K]
    {k : ℕ} (hk : 2 ≤ k) (out : Fin k) (L : Fin k → ℕ)
    (hL : ∀ j : Fin k, j ≠ out → 0 < L j) :
    MME.TensorObj.Restrict (polyMulKObj K out L)
      (MME.TensorObj.diagObj K k (∑ j ∈ Finset.univ.erase out, L j)) := by
  set N : ℕ := ∑ j ∈ Finset.univ.erase out, L j
  rw [polyMulKObj_eq_coordTensor hk out L hL, diagObj_eq_coordTensor (by omega : 0 < k) N,
    coordTensor_restrict_iff]
  let emb : ℕ ↪ K := Infinite.natEmbedding K
  let α : Fin N → K := fun q => emb q.1
  have hα_inj : Set.InjOn α ↑(Finset.univ : Finset (Fin N)) := fun i _ j _ h =>
    Fin.ext (emb.injective h)
  let w : Fin N → Fin N → K := fun q ℓ => (Lagrange.basis Finset.univ α q).coeff ℓ.1
  have hlag : ∀ (deg : ℕ) (hdeg : deg < N) (ℓ : Fin N),
      ∑ q : Fin N, (α q) ^ deg * w q ℓ = if ℓ.1 = deg then 1 else 0 := by
    intro deg hdeg ℓ
    let P : Polynomial K := Polynomial.X ^ deg
    have hPdeg : P.degree < (Finset.univ : Finset (Fin N)).card := by
      rw [Finset.card_univ, Fintype.card_fin, Polynomial.degree_X_pow]; exact_mod_cast hdeg
    have hinterp : Lagrange.interpolate Finset.univ α (fun q => P.eval (α q)) = P :=
      (Lagrange.eq_interpolate hα_inj hPdeg).symm
    have hcoeff := congrArg (fun p : Polynomial K => p.coeff ℓ.1) hinterp
    simpa only [Lagrange.interpolate_apply, Polynomial.finsetSum_coeff, Polynomial.coeff_C_mul,
      P, Polynomial.eval_pow, Polynomial.eval_X, Polynomial.coeff_X_pow, w] using hcoeff
  let dims : Fin k → ℕ := fun s => if s = out then N else L s
  let M : ∀ s : Fin k, Fin (dims s) → Fin N → K := fun s i q =>
    if hs : s = out then
      w q (⟨i.1, by have := i.2; simpa [dims, hs] using this⟩ : Fin N)
    else (α q) ^ i.1
  refine ⟨M, fun idx => ?_⟩
  have hdeg_lt : ∑ j ∈ Finset.univ.erase out, (idx j).1 < N := by
    have hne : (Finset.univ.erase out).Nonempty := by
      have : (Finset.univ.erase out).card = k - 1 := by simp
      exact Finset.card_pos.mp (by omega)
    exact Finset.sum_lt_sum_of_nonempty hne fun j hj => by
      have h := (idx j).2; simpa [dims, Finset.ne_of_mem_erase hj] using h
  have hdiag_sum :
      (∑ idx₂ : Fin k → Fin N,
        (if ∀ s : Fin k, idx₂ s = idx₂ ⟨0, by omega⟩ then (1 : K) else 0) *
          ∏ s : Fin k, M s (idx s) (idx₂ s)) =
      ∑ q : Fin N, ∏ s : Fin k, M s (idx s) q := by
    have hfilt : (∑ idx₂ : Fin k → Fin N,
        (if ∀ s : Fin k, idx₂ s = idx₂ ⟨0, by omega⟩ then (1 : K) else 0) *
          ∏ s : Fin k, M s (idx s) (idx₂ s)) =
        ∑ idx₂ ∈ Finset.univ.filter (fun f : Fin k → Fin N => ∀ s, f s = f ⟨0, by omega⟩),
          ∏ s : Fin k, M s (idx s) (idx₂ s) := by
      rw [← Finset.sum_filter_add_sum_filter_not Finset.univ
        (fun f : Fin k → Fin N => ∀ s, f s = f ⟨0, by omega⟩)]
      have h0 : ∑ x ∈ Finset.univ.filter (fun f : Fin k → Fin N => ¬ ∀ s, f s = f ⟨0, by omega⟩),
          (if ∀ s : Fin k, x s = x ⟨0, by omega⟩ then (1 : K) else 0) *
            ∏ s : Fin k, M s (idx s) (x s) = 0 :=
        Finset.sum_eq_zero fun x hx => by simp [(Finset.mem_filter.mp hx).2]
      rw [h0, add_zero]
      exact Finset.sum_congr rfl fun x hx => by simp [(Finset.mem_filter.mp hx).2]
    rw [hfilt]
    symm
    refine Finset.sum_nbij (fun q _ => q) (fun _ _ => by simp)
      (fun _ _ _ _ h => congrFun h ⟨0, by omega⟩) (fun f hf => ?_) (fun _ _ => rfl)
    simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and] at hf
    exact ⟨f ⟨0, by omega⟩, Finset.mem_coe.mpr (Finset.mem_univ _), funext fun s => (hf s).symm⟩
  rw [hdiag_sum]
  let outFin : Fin N := ⟨(idx out).1, by have := (idx out).2; simpa [dims] using this⟩
  have hprod_eq : ∀ q : Fin N,
      (∏ s : Fin k, M s (idx s) q) =
      (α q) ^ (∑ j ∈ Finset.univ.erase out, (idx j).1) * w q outFin := by
    intro q
    rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ out)]
    have hout : M out (idx out) q = w q outFin := by simp [M, outFin]
    have hrest : (∏ s ∈ Finset.univ.erase out, M s (idx s) q) =
        (α q) ^ (∑ j ∈ Finset.univ.erase out, (idx j).1) := by
      rw [← Finset.prod_pow_eq_pow_sum]
      exact Finset.prod_congr rfl fun s hs => by simp [M, Finset.ne_of_mem_erase hs]
    rw [hout, hrest, mul_comm]
  simp_rw [hprod_eq]
  exact (hlag _ hdeg_lt outFin).symm

private lemma polyMulKObj_eval_le_scale_log_sum {K : Type} [Field K] [Infinite K]
    {k : ℕ} (hk : 1 < k) (P : Price K k hk) (out : Fin k) (L : Fin k → ℕ)
    (hL : ∀ j : Fin k, j ≠ out → 0 < L j) :
    P.eval (polyMulKObj K out L) ≤
      P.scale * Real.log ((∑ j ∈ Finset.univ.erase out, L j : ℕ) : ℝ) := by
  have hne : (Finset.univ.erase out).Nonempty := by
    have : (Finset.univ.erase out).card = k - 1 := by simp
    exact Finset.card_pos.mp (by omega)
  obtain ⟨j₀, hj₀⟩ := hne
  have hNpos : 0 < ∑ j ∈ Finset.univ.erase out, L j :=
    lt_of_lt_of_le (hL j₀ (Finset.ne_of_mem_erase hj₀))
      (Finset.single_le_sum (fun _ _ => Nat.zero_le _) hj₀)
  calc P.eval (polyMulKObj K out L)
      ≤ P.eval (MME.TensorObj.diagObj K k (∑ j ∈ Finset.univ.erase out, L j)) :=
        pb_eval_mono P (polyMulKObj_restrict_diag (by omega) out L hL)
          (polyMulKObj_ne_zero (by omega) out L hL)
    _ = P.scale * Real.log ((∑ j ∈ Finset.univ.erase out, L j : ℕ) : ℝ) :=
        pb_eval_diag P hNpos

private lemma max_zero_sum_ge {α : Type*} (A : Finset α) (x : α → ℤ)
    (hx : ∀ j ∈ A, x j ≠ 0) :
    max 0 (∑ j ∈ A, x j) ≤ ∑ j ∈ A, max 0 (x j) ∧
      (∑ j ∈ A, max 0 (x j) = max 0 (∑ j ∈ A, x j) ↔
        ∀ j₁ ∈ A, ∀ j₂ ∈ A, 0 < x j₁ ↔ 0 < x j₂) := by
  have hle : max 0 (∑ j ∈ A, x j) ≤ ∑ j ∈ A, max 0 (x j) :=
    max_le (Finset.sum_nonneg fun j _ => le_max_left 0 (x j))
      (Finset.sum_le_sum fun j _ => le_max_right 0 (x j))
  refine ⟨hle, ⟨?_, ?_⟩⟩
  · intro heq j₁ hj₁ j₂ hj₂
    suffices h1 : ∀ a ∈ A, ∀ b ∈ A, 0 < x a → 0 < x b by
      exact ⟨h1 j₁ hj₁ j₂ hj₂, h1 j₂ hj₂ j₁ hj₁⟩
    intro a ha b hb hxa
    by_contra hxb
    have hxb_neg : x b < 0 := lt_of_le_of_ne (not_lt.mp hxb) (hx b hb)
    by_cases hsum : 0 < ∑ j ∈ A, x j
    · rw [max_eq_right (le_of_lt hsum)] at heq
      have hdiff : ∑ j ∈ A, (max 0 (x j) - x j) = 0 := by
        rw [Finset.sum_sub_distrib, heq, sub_self]
      have hb0 := (Finset.sum_eq_zero_iff_of_nonneg (fun j _ => sub_nonneg.mpr (le_max_right 0 (x j)))).mp hdiff b hb
      have : max 0 (x b) = 0 := max_eq_left (le_of_lt hxb_neg)
      omega
    · rw [max_eq_left (not_lt.mp hsum)] at heq
      have ha0 := (Finset.sum_eq_zero_iff_of_nonneg (fun j _ => le_max_left 0 (x j))).mp heq a ha
      have : max 0 (x a) = x a := max_eq_right (le_of_lt hxa)
      omega
  · intro hsame
    rcases A.eq_empty_or_nonempty with rfl | ⟨j₀, hj₀⟩
    · simp
    · by_cases hpos : 0 < x j₀
      · have hall : ∀ j ∈ A, 0 < x j := fun j hj => (hsame j hj j₀ hj₀).mpr hpos
        rw [max_eq_right (Finset.sum_nonneg fun j hj => le_of_lt (hall j hj))]
        exact Finset.sum_congr rfl fun j hj => max_eq_right (le_of_lt (hall j hj))
      · have hall : ∀ j ∈ A, x j ≤ 0 := fun j hj =>
          not_lt.mp fun h => hpos ((hsame j hj j₀ hj₀).mp h)
        rw [max_eq_left (Finset.sum_nonpos hall)]
        exact Finset.sum_eq_zero fun j hj => max_eq_left (hall j hj)

private lemma polyMulKObj_supermul {K : Type} [Field K] [Infinite K]
    {k : ℕ} (hk : 1 < k) (P : Price K k hk) (out : Fin k)
    {q : ℕ} (hq : 1 ≤ q) (L : Fin k → ℕ) (hL : ∀ j : Fin k, j ≠ out → 1 ≤ L j) :
    P.scale * Real.log (q : ℝ) + P.eval (polyMulKObj K out L) ≤
      P.eval (polyMulKObj K out (fun j => q * L j)) := by
  let A : Finset (Fin k) := Finset.univ.erase out
  have hA_ne : A.Nonempty := by
    have : A.card = k - 1 := by simp [A]
    exact Finset.card_pos.mp (by omega)
  let S : ℕ := ∑ j ∈ A, L j
  have hqL : ∀ j : Fin k, j ≠ out → 0 < q * L j := fun j hj => Nat.mul_pos (by omega) (hL j hj)
  have hLpos : ∀ j : Fin k, j ≠ out → 0 < L j := fun j hj => hL j hj
  have hSpos : 0 < S := by
    obtain ⟨j₀, hj₀⟩ := hA_ne
    exact lt_of_lt_of_le (hL j₀ (Finset.ne_of_mem_erase hj₀))
      (Finset.single_le_sum (fun _ _ => Nat.zero_le _) hj₀)
  have hqS : ∑ j ∈ A, (q * L j) = q * S := by rw [← Finset.mul_sum]
  let posNat (z : ℤ) : ℕ := (max 0 z).toNat
  let dims : Fin k → ℕ := fun s => if s = out then ∑ j ∈ A, q * L j else q * L s
  let wIn (j : Fin k) (μ : ℕ) : ℕ :=
    ∑ p ∈ Finset.Ico 1 q, posNat (2 * (μ : ℤ) + 1 - 2 * ((p : ℤ) * (L j : ℤ)))
  let wOut (ℓ : ℕ) : ℕ :=
    ∑ p ∈ Finset.Ico 1 q, posNat (2 * (ℓ : ℤ) + (A.card : ℤ) - 2 * ((p : ℤ) * (S : ℤ)))
  have hsum_z_eq : ∀ (idx : ∀ s : Fin k, Fin (dims s)), (idx out).1 = ∑ j ∈ A, (idx j).1 →
      ∀ p : ℕ, (∑ j ∈ A, (2 * ((idx j).1 : ℤ) + 1 - 2 * ((p : ℤ) * (L j : ℤ)))) =
        2 * ((idx out).1 : ℤ) + (A.card : ℤ) - 2 * ((p : ℤ) * (S : ℤ)) := by
    intro idx heq p
    rw [heq, Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.mul_sum,
      Finset.sum_const, nsmul_eq_mul, mul_one, ← Finset.mul_sum, ← Finset.mul_sum]
    simp only [S, Nat.cast_sum]
  have hle_p : ∀ (idx : ∀ s : Fin k, Fin (dims s)), (idx out).1 = ∑ j ∈ A, (idx j).1 →
      ∀ p ∈ Finset.Ico 1 q,
        posNat (2 * ((idx out).1 : ℤ) + (A.card : ℤ) - 2 * ((p : ℤ) * (S : ℤ))) ≤
        ∑ j ∈ A, posNat (2 * ((idx j).1 : ℤ) + 1 - 2 * ((p : ℤ) * (L j : ℤ))) := by
    intro idx heq p _
    have hnz : ∀ j ∈ A, 2 * ((idx j).1 : ℤ) + 1 - 2 * ((p : ℤ) * (L j : ℤ)) ≠ 0 := fun _ _ => by omega
    have h1 := (max_zero_sum_ge A _ hnz).1
    rw [hsum_z_eq idx heq p] at h1
    have hcast : ((posNat (2 * ((idx out).1 : ℤ) + (A.card : ℤ) - 2 * ((p : ℤ) * (S : ℤ))) : ℤ)) ≤
        ∑ j ∈ A, (posNat (2 * ((idx j).1 : ℤ) + 1 - 2 * ((p : ℤ) * (L j : ℤ))) : ℤ) := by
      simp only [posNat, Int.toNat_of_nonneg (le_max_left 0 _)]; exact h1
    exact_mod_cast hcast
  have hexp_ge : ∀ idx : ∀ s : Fin k, Fin (dims s),
      (idx out).1 = ∑ j ∈ A, (idx j).1 →
      wOut (idx out).1 ≤ ∑ j ∈ A, wIn j (idx j).1 := by
    intro idx heq; simp only [wOut, wIn]; rw [Finset.sum_comm]
    exact Finset.sum_le_sum fun p hp => hle_p idx heq p hp
  have hexp_zero_iff : ∀ idx : ∀ s : Fin k, Fin (dims s),
      (idx out).1 = ∑ j ∈ A, (idx j).1 →
      ((∑ j ∈ A, wIn j (idx j).1) - wOut (idx out).1 = 0 ↔
        ∀ j₁ ∈ A, ∀ j₂ ∈ A, (idx j₁).1 / L j₁ = (idx j₂).1 / L j₂) := by
    intro idx heq
    have hge := hexp_ge idx heq
    rw [show (∑ j ∈ A, wIn j (idx j).1) - wOut (idx out).1 = 0 ↔
        ∑ j ∈ A, wIn j (idx j).1 = wOut (idx out).1 by omega]
    simp only [wIn, wOut]; rw [Finset.sum_comm]
    have hsum_eq : (∑ p ∈ Finset.Ico 1 q, ∑ j ∈ A,
          posNat (2 * ((idx j).1 : ℤ) + 1 - 2 * ((p : ℤ) * (L j : ℤ)))) =
        ∑ p ∈ Finset.Ico 1 q,
          posNat (2 * ((idx out).1 : ℤ) + (A.card : ℤ) - 2 * ((p : ℤ) * (S : ℤ))) ↔
        ∀ p ∈ Finset.Ico 1 q,
          (∑ j ∈ A, posNat (2 * ((idx j).1 : ℤ) + 1 - 2 * ((p : ℤ) * (L j : ℤ)))) =
          posNat (2 * ((idx out).1 : ℤ) + (A.card : ℤ) - 2 * ((p : ℤ) * (S : ℤ))) :=
      ⟨fun h p hp => ((Finset.sum_eq_sum_iff_of_le (hle_p idx heq)).mp h.symm p hp).symm,
       fun h => Finset.sum_congr rfl h⟩
    rw [hsum_eq]
    have hp_iff : ∀ p ∈ Finset.Ico 1 q,
        ((∑ j ∈ A, posNat (2 * ((idx j).1 : ℤ) + 1 - 2 * ((p : ℤ) * (L j : ℤ)))) =
          posNat (2 * ((idx out).1 : ℤ) + (A.card : ℤ) - 2 * ((p : ℤ) * (S : ℤ)))) ↔
        (∀ j₁ ∈ A, ∀ j₂ ∈ A, p ≤ (idx j₁).1 / L j₁ ↔ p ≤ (idx j₂).1 / L j₂) := by
      intro p _
      have hnz : ∀ j ∈ A, 2 * ((idx j).1 : ℤ) + 1 - 2 * ((p : ℤ) * (L j : ℤ)) ≠ 0 := fun _ _ => by omega
      have hnat_int :
          ((∑ j ∈ A, posNat (2 * ((idx j).1 : ℤ) + 1 - 2 * ((p : ℤ) * (L j : ℤ)))) =
            posNat (2 * ((idx out).1 : ℤ) + (A.card : ℤ) - 2 * ((p : ℤ) * (S : ℤ)))) ↔
          ((∑ j ∈ A, max 0 (2 * ((idx j).1 : ℤ) + 1 - 2 * ((p : ℤ) * (L j : ℤ)))) =
            max 0 (2 * ((idx out).1 : ℤ) + (A.card : ℤ) - 2 * ((p : ℤ) * (S : ℤ)))) := by
        have h1 : ((∑ j ∈ A, posNat (2 * ((idx j).1 : ℤ) + 1 - 2 * ((p : ℤ) * (L j : ℤ))) : ℕ) : ℤ) =
            ∑ j ∈ A, max 0 (2 * ((idx j).1 : ℤ) + 1 - 2 * ((p : ℤ) * (L j : ℤ))) := by
          push_cast; exact Finset.sum_congr rfl fun j _ => Int.toNat_of_nonneg (le_max_left 0 _)
        have h2 : ((posNat (2 * ((idx out).1 : ℤ) + (A.card : ℤ) - 2 * ((p : ℤ) * (S : ℤ))) : ℕ) : ℤ) =
            max 0 (2 * ((idx out).1 : ℤ) + (A.card : ℤ) - 2 * ((p : ℤ) * (S : ℤ))) :=
          Int.toNat_of_nonneg (le_max_left 0 _)
        rw [← h1, ← h2]; exact Nat.cast_inj.symm
      rw [hnat_int, ← hsum_z_eq idx heq p, (max_zero_sum_ge A _ hnz).2]
      have hpos_div : ∀ j ∈ A,
          0 < 2 * ((idx j).1 : ℤ) + 1 - 2 * ((p : ℤ) * (L j : ℤ)) ↔ p ≤ (idx j).1 / L j := by
        intro j hj
        rw [Nat.le_div_iff_mul_le (hL j (Finset.ne_of_mem_erase hj))]
        constructor <;> intro h
        · exact_mod_cast (show (p : ℤ) * (L j : ℤ) ≤ ((idx j).1 : ℤ) by omega)
        · have : (p : ℤ) * (L j : ℤ) ≤ ((idx j).1 : ℤ) := by exact_mod_cast h
          omega
      exact ⟨fun hall j₁ hj₁ j₂ hj₂ => by rw [← hpos_div j₁ hj₁, ← hpos_div j₂ hj₂]; exact hall j₁ hj₁ j₂ hj₂,
        fun hall j₁ hj₁ j₂ hj₂ => by rw [hpos_div j₁ hj₁, hpos_div j₂ hj₂]; exact hall j₁ hj₁ j₂ hj₂⟩
    have hdiv_lt : ∀ j ∈ A, (idx j).1 / L j < q := fun j hj => by
      have hlt := (idx j).2; simp only [dims, if_neg (Finset.ne_of_mem_erase hj)] at hlt
      exact Nat.div_lt_of_lt_mul (lt_of_lt_of_eq hlt (mul_comm q (L j)))
    constructor
    · intro hall j₁ hj₁ j₂ hj₂
      by_contra hne
      rcases lt_or_gt_of_ne hne with hlt | hgt
      · have hp : (idx j₂).1 / L j₂ ∈ Finset.Ico 1 q :=
          Finset.mem_Ico.mpr ⟨Nat.succ_le_of_lt ((Nat.zero_le _).trans_lt hlt), hdiv_lt j₂ hj₂⟩
        have h := ((hp_iff _ hp).mp (hall _ hp) j₁ hj₁ j₂ hj₂).mpr (le_refl _); omega
      · have hp : (idx j₁).1 / L j₁ ∈ Finset.Ico 1 q :=
          Finset.mem_Ico.mpr ⟨Nat.succ_le_of_lt ((Nat.zero_le _).trans_lt hgt), hdiv_lt j₁ hj₁⟩
        have h := ((hp_iff _ hp).mp (hall _ hp) j₁ hj₁ j₂ hj₂).mp (le_refl _); omega
    · intro heq' p hp
      exact (hp_iff p hp).mpr fun j₁ hj₁ j₂ hj₂ => by rw [heq' j₁ hj₁ j₂ hj₂]
  let cPoly : (∀ s : Fin k, Fin (dims s)) → Polynomial K := fun idx =>
    if (idx out).1 = ∑ j ∈ A, (idx j).1 then
      Polynomial.X ^ ((∑ j ∈ A, wIn j (idx j).1) - wOut (idx out).1)
    else 0
  have hdegen : ∀ ε : K, ε ≠ 0 →
      MME.TensorObj.Restrict (coordTensor K dims (fun idx => (cPoly idx).eval ε))
        (polyMulKObj K out (fun j => q * L j)) := by
    intro ε hε
    rw [polyMulKObj_eq_coordTensor (by omega) out (fun j => q * L j) hqL]
    refine coordTensor_restrict_diag_scale _ _
      (fun s i => if s = out then (ε⁻¹) ^ (wOut i.1) else ε ^ (wIn s i.1)) fun idx => ?_
    by_cases hcond : (idx out).1 = ∑ j ∈ A, (idx j).1
    · change (cPoly idx).eval ε =
          (if (idx out).1 = ∑ j ∈ A, (idx j).1 then (1 : K) else 0) *
            ∏ s : Fin k, if s = out then (ε⁻¹) ^ (wOut (idx s).1) else ε ^ (wIn s (idx s).1)
      simp only [cPoly, if_pos hcond, Polynomial.eval_pow, Polynomial.eval_X, one_mul]
      rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ out)]
      have hrest_w : (∏ s ∈ A, if s = out then (ε⁻¹) ^ (wOut (idx s).1) else ε ^ (wIn s (idx s).1)) =
          ε ^ (∑ j ∈ A, wIn j (idx j).1) := by
        rw [← Finset.prod_pow_eq_pow_sum]
        exact Finset.prod_congr rfl fun s hs => if_neg (Finset.ne_of_mem_erase hs)
      rw [if_pos rfl, hrest_w]
      have hge := hexp_ge idx hcond
      have hadd : ∑ j ∈ A, wIn j (idx j).1 =
          ((∑ j ∈ A, wIn j (idx j).1) - wOut (idx out).1) + wOut (idx out).1 := by omega
      calc ε ^ ((∑ j ∈ A, wIn j (idx j).1) - wOut (idx out).1)
          = ε ^ ((∑ j ∈ A, wIn j (idx j).1) - wOut (idx out).1) *
              ((ε⁻¹ * ε) ^ (wOut (idx out).1)) := by rw [inv_mul_cancel₀ hε, one_pow, mul_one]
        _ = (ε⁻¹) ^ (wOut (idx out).1) *
              (ε ^ ((∑ j ∈ A, wIn j (idx j).1) - wOut (idx out).1) * ε ^ (wOut (idx out).1)) := by
            rw [mul_pow]; ring
        _ = (ε⁻¹) ^ (wOut (idx out).1) * ε ^ (∑ j ∈ A, wIn j (idx j).1) := by
            rw [← pow_add, ← hadd]
    · change (cPoly idx).eval ε = (if (idx out).1 = ∑ j ∈ A, (idx j).1 then (1 : K) else 0) * _
      simp [cPoly, hcond]
  let c0 : (∀ s : Fin k, Fin (dims s)) → K := fun idx => (cPoly idx).eval 0
  have hc0_eq : ∀ idx : ∀ s : Fin k, Fin (dims s),
      c0 idx = if (idx out).1 = ∑ j ∈ A, (idx j).1 ∧
          ∀ j₁ ∈ A, ∀ j₂ ∈ A, (idx j₁).1 / L j₁ = (idx j₂).1 / L j₂ then 1 else 0 := by
    intro idx; dsimp only [c0, cPoly]
    by_cases hcond : (idx out).1 = ∑ j ∈ A, (idx j).1
    · simp only [if_pos hcond, Polynomial.eval_pow, Polynomial.eval_X, zero_pow_eq]
      exact if_congr ((hexp_zero_iff idx hcond).trans (by simp [hcond])) rfl rfl
    · simp [hcond]
  let baseDims : Fin k → ℕ := fun s => if s = out then S else L s
  let baseC : (∀ s : Fin k, Fin (baseDims s)) → K :=
    fun idx => if (idx out).1 = ∑ j ∈ A, (idx j).1 then 1 else 0
  let kronTarget := coordTensor K (fun s => q * baseDims s) fun idx =>
    (if ∀ s : Fin k, (finProdFinEquiv.symm (idx s)).1 =
        (finProdFinEquiv.symm (idx ⟨0, by omega⟩)).1 then (1 : K) else 0) *
    baseC (fun s => (finProdFinEquiv.symm (idx s)).2)
  have hkron_iso : MME.TensorObj.Isomorphic
      (MME.TensorObj.kron (MME.TensorObj.diagObj K k q) (polyMulKObj K out L)) kronTarget := by
    rw [diagObj_eq_coordTensor (by omega : 0 < k) q, polyMulKObj_eq_coordTensor (by omega) out L hLpos]
    exact coordTensor_kron_iso _ _
  have hkron_restrict : MME.TensorObj.Restrict kronTarget (coordTensor K dims c0) := by
    rw [coordTensor_restrict_iff]
    have hmul_dims : ∀ s : Fin k, q * baseDims s = dims s := fun s => by
      dsimp only [baseDims, dims]
      split_ifs with hs
      · exact hqS.symm
      · rfl
    refine ⟨fun s i j =>
      if (finProdFinEquiv.symm i).1.1 * baseDims s + (finProdFinEquiv.symm i).2.1 = j.1 then 1 else 0,
      fun idx₁ => ?_⟩
    let b₀ : Fin k → Fin q := fun s => (finProdFinEquiv.symm (idx₁ s)).1
    let r₀ : ∀ s : Fin k, Fin (baseDims s) := fun s => (finProdFinEquiv.symm (idx₁ s)).2
    have hlt_j : ∀ s : Fin k, (b₀ s).1 * baseDims s + (r₀ s).1 < dims s := fun s => by
      rw [← hmul_dims s]; have := (b₀ s).2; have := (r₀ s).2; nlinarith
    let idx₂₀ : ∀ s : Fin k, Fin (dims s) := fun s => ⟨(b₀ s).1 * baseDims s + (r₀ s).1, hlt_j s⟩
    rw [Finset.sum_eq_single idx₂₀]
    · rw [Finset.prod_eq_one (fun s _ => if_pos rfl), mul_one, hc0_eq]
      have hdiv_r0 : ∀ j ∈ A, (idx₂₀ j).1 / L j = (b₀ j).1 := fun j hj => by
        have hne : j ≠ out := Finset.ne_of_mem_erase hj
        have hbd : baseDims j = L j := if_neg hne
        have hr_lt : (r₀ j).1 < L j := by rw [← hbd]; exact (r₀ j).2
        have hmul_eq : (b₀ j).1 * baseDims j + (r₀ j).1 = (b₀ j).1 * L j + (r₀ j).1 := by congr 2
        change ((b₀ j).1 * baseDims j + (r₀ j).1) / L j = (b₀ j).1
        rw [hmul_eq, mul_comm, Nat.mul_add_div (hL j hne), Nat.div_eq_of_lt hr_lt, add_zero]
      change (if ∀ s : Fin k, b₀ s = b₀ ⟨0, by omega⟩ then (1 : K) else 0) * baseC r₀ = _
      by_cases hall : ∀ s : Fin k, b₀ s = b₀ ⟨0, by omega⟩
      · have hall_A : ∀ j₁ ∈ A, ∀ j₂ ∈ A, (idx₂₀ j₁).1 / L j₁ = (idx₂₀ j₂).1 / L j₂ :=
          fun j₁ hj₁ j₂ hj₂ => by rw [hdiv_r0 j₁ hj₁, hdiv_r0 j₂ hj₂, hall j₁, hall j₂]
        have hsum_eq : (idx₂₀ out).1 = ∑ j ∈ A, (idx₂₀ j).1 ↔
            (r₀ out).1 = ∑ j ∈ A, (r₀ j).1 := by
          have hout_val : (idx₂₀ out).1 = (b₀ ⟨0, by omega⟩).1 * S + (r₀ out).1 := by
            change (b₀ out).1 * baseDims out + (r₀ out).1 = _; rw [hall out]; simp [baseDims]
          have hsum_val : (∑ j ∈ A, (idx₂₀ j).1) = (b₀ ⟨0, by omega⟩).1 * S + ∑ j ∈ A, (r₀ j).1 := by
            have h1 : (∑ j ∈ A, (idx₂₀ j).1) = ∑ j ∈ A, ((b₀ ⟨0, by omega⟩).1 * L j + (r₀ j).1) :=
              Finset.sum_congr rfl fun j hj => by
                change (b₀ j).1 * baseDims j + (r₀ j).1 = _
                rw [hall j]; simp [baseDims, Finset.ne_of_mem_erase hj]
            rw [h1, Finset.sum_add_distrib, ← Finset.mul_sum]
          rw [hout_val, hsum_val]; omega
        rw [if_pos hall, one_mul]; dsimp only [baseC]
        exact if_congr ⟨fun h => ⟨hsum_eq.mpr h, hall_A⟩, fun h => hsum_eq.mp h.1⟩ rfl rfl
      · rw [if_neg hall, zero_mul]; symm; apply if_neg; rintro ⟨hsum_eq, hall_A⟩; apply hall
        obtain ⟨j₀, hj₀⟩ := hA_ne
        have hall_b_A : ∀ j ∈ A, (b₀ j).1 = (b₀ j₀).1 := fun j hj => by
          rw [← hdiv_r0 j hj, ← hdiv_r0 j₀ hj₀]; exact hall_A j hj j₀ hj₀
        have hout_b : (b₀ out).1 = (b₀ j₀).1 := by
          have hout_val : (idx₂₀ out).1 = (b₀ out).1 * S + (r₀ out).1 := by simp [idx₂₀, baseDims]
          have hsum_val : (∑ j ∈ A, (idx₂₀ j).1) = (b₀ j₀).1 * S + ∑ j ∈ A, (r₀ j).1 := by
            have h1 : (∑ j ∈ A, (idx₂₀ j).1) = ∑ j ∈ A, ((b₀ j₀).1 * L j + (r₀ j).1) :=
              Finset.sum_congr rfl fun j hj => by
                change (b₀ j).1 * baseDims j + (r₀ j).1 = _
                rw [hall_b_A j hj]; simp [baseDims, Finset.ne_of_mem_erase hj]
            rw [h1, Finset.sum_add_distrib, ← Finset.mul_sum]
          have hr_out_lt : (r₀ out).1 < S := by
            have := (r₀ out).2; simp only [baseDims, ↓reduceIte] at this; exact this
          have hsum_r_lt : ∑ j ∈ A, (r₀ j).1 < S :=
            Finset.sum_lt_sum_of_nonempty ⟨j₀, hj₀⟩ fun j hj => by
              have := (r₀ j).2; simp only [baseDims, if_neg (Finset.ne_of_mem_erase hj)] at this; exact this
          have heq_div : ((b₀ out).1 * S + (r₀ out).1) / S =
              ((b₀ j₀).1 * S + ∑ j ∈ A, (r₀ j).1) / S := by rw [← hout_val, ← hsum_val, hsum_eq]
          rw [mul_comm (b₀ out).1 S, Nat.mul_add_div hSpos, Nat.div_eq_of_lt hr_out_lt, add_zero,
            mul_comm (b₀ j₀).1 S, Nat.mul_add_div hSpos, Nat.div_eq_of_lt hsum_r_lt, add_zero] at heq_div
          exact heq_div
        have hall_eq_j0 : ∀ s : Fin k, b₀ s = b₀ j₀ := fun s => Fin.ext <| by
          by_cases hs : s = out
          · subst hs; exact hout_b
          · exact hall_b_A s (Finset.mem_erase.mpr ⟨hs, Finset.mem_univ s⟩)
        intro s; rw [hall_eq_j0 s, hall_eq_j0 ⟨0, by omega⟩]
    · intro idx₂ _ hne
      have hex : ∃ s, (idx₂₀ s).1 ≠ (idx₂ s).1 := by
        by_contra hall; push Not at hall; exact hne (funext fun s => Fin.ext (hall s).symm)
      obtain ⟨s₀, hs₀⟩ := hex
      rw [Finset.prod_eq_zero (Finset.mem_univ s₀) (if_neg hs₀), mul_zero]
    · intro h; exact absurd (Finset.mem_univ _) h
  have hkron_ne : (MME.TensorObj.kron (MME.TensorObj.diagObj K k q) (polyMulKObj K out L)).t ≠ 0 := by
    intro h0
    have hkt_ne : kronTarget.t ≠ 0 := by
      rw [coordTensor_t_ne_zero_iff]
      refine ⟨fun s => ⟨0, Nat.mul_pos (by omega)
        (by dsimp only [baseDims]; split_ifs with hs; exact hSpos; exact hL s hs)⟩, ?_⟩
      have h0_pair : ∀ s : Fin k, finProdFinEquiv.symm (⟨0, Nat.mul_pos (by omega)
          (by dsimp only [baseDims]; split_ifs with hs; exact hSpos; exact hL s hs)⟩ :
          Fin (q * baseDims s)) = (⟨0, by omega⟩, ⟨0, by dsimp only [baseDims]; split_ifs with hs; exact hSpos; exact hL s hs⟩) := by
        intro s; rw [Equiv.symm_apply_eq]; apply Fin.ext; change (0 : ℕ) + baseDims s * 0 = 0; omega
      simp [h0_pair, baseC]
    obtain ⟨f, hf⟩ := hkron_iso.2; rw [h0, map_zero] at hf; exact hkt_ne hf.symm
  have hc0_ne : (coordTensor K dims c0).t ≠ 0 := by
    rw [coordTensor_t_ne_zero_iff]
    let idx0 : ∀ s : Fin k, Fin (dims s) := fun s => ⟨0, by
      dsimp only [dims]
      by_cases hs : s = out
      · rw [if_pos hs, hqS]; exact Nat.mul_pos (by omega) hSpos
      · rw [if_neg hs]; exact hqL s hs⟩
    refine ⟨idx0, ?_⟩
    rw [hc0_eq idx0]; simp [idx0]
  have hstep1 := pb_eval_mono P (hkron_iso.1.trans hkron_restrict) hkron_ne
  have hstep2 := pb_poly_degen P dims cPoly (polyMulKObj K out (fun j => q * L j))
    (polyMulKObj_ne_zero (by omega) out (fun j => q * L j) hqL) hc0_ne hdegen
  have heval_kron : P.eval (MME.TensorObj.kron (MME.TensorObj.diagObj K k q) (polyMulKObj K out L)) =
      P.scale * Real.log (q : ℝ) + P.eval (polyMulKObj K out L) := by
    rw [pb_eval_kron P (diagObj_ne_zero (by omega : 0 < k) (by omega))
        (polyMulKObj_ne_zero (by omega) out L hLpos),
      pb_eval_diag P (by omega)]
  linarith

/-! ### General `polyProfile` for any `k ≥ 2`, `P : Price K k hk`, `out : Fin k` -/

private def polyProfile {K : Type} [Field K] {k : ℕ} {hk : 1 < k}
    (P : Price K k hk) (out : Fin k) (t : Fin k → ℝ) : ℝ :=
  sSup { r : ℝ | ∃ N : ℕ, 0 < N ∧ (∀ j : Fin k, j ≠ out → 1 ≤ ⌊(N : ℝ) * t j⌋₊) ∧
    r = P.eval (polyMulKObj K out (fun j => ⌊(N : ℝ) * t j⌋₊)) - P.scale * Real.log (N : ℝ) }

private lemma polyProfile_set_nonempty {K : Type} [Field K] {k : ℕ} {hk : 1 < k}
    (P : Price K k hk) (out : Fin k) {t : Fin k → ℝ} (ht : ∀ j, j ≠ out → 0 < t j) :
    { r : ℝ | ∃ N : ℕ, 0 < N ∧ (∀ j : Fin k, j ≠ out → 1 ≤ ⌊(N : ℝ) * t j⌋₊) ∧
      r = P.eval (polyMulKObj K out (fun j => ⌊(N : ℝ) * t j⌋₊)) - P.scale * Real.log (N : ℝ) }.Nonempty := by
  let A := Finset.univ.erase out
  have hA_ne : A.Nonempty := by
    have : A.card = k - 1 := by simp [A]
    exact Finset.card_pos.mp (by omega)
  let M : ℕ := max 1 (A.sup fun j => ⌈(t j)⁻¹⌉₊)
  refine ⟨_, M, by omega, fun j hj => ?_, rfl⟩
  have hjA : j ∈ A := Finset.mem_erase.mpr ⟨hj, Finset.mem_univ j⟩
  have hle : ⌈(t j)⁻¹⌉₊ ≤ M := le_trans (Finset.le_sup (f := fun j => ⌈(t j)⁻¹⌉₊) hjA) (le_max_right 1 _)
  have h1 : (t j)⁻¹ ≤ (M : ℝ) := (Nat.le_ceil _).trans (by exact_mod_cast hle)
  have h2 : (1 : ℝ) ≤ (M : ℝ) * t j := by
    have := mul_le_mul_of_nonneg_right h1 (le_of_lt (ht j hj))
    rwa [inv_mul_cancel₀ (ne_of_gt (ht j hj))] at this
  exact Nat.one_le_iff_ne_zero.mpr (ne_of_gt (Nat.floor_pos.mpr h2))

private lemma polyProfile_set_bddAbove {K : Type} [Field K] [Infinite K] {k : ℕ} {hk : 1 < k}
    (P : Price K k hk) (out : Fin k) {t : Fin k → ℝ} (ht : ∀ j, j ≠ out → 0 < t j) :
    BddAbove { r : ℝ | ∃ N : ℕ, 0 < N ∧ (∀ j : Fin k, j ≠ out → 1 ≤ ⌊(N : ℝ) * t j⌋₊) ∧
      r = P.eval (polyMulKObj K out (fun j => ⌊(N : ℝ) * t j⌋₊)) - P.scale * Real.log (N : ℝ) } := by
  let A := Finset.univ.erase out
  have hA_ne : A.Nonempty := by
    have : A.card = k - 1 := by simp [A]
    exact Finset.card_pos.mp (by omega)
  have hSpos : 0 < ∑ j ∈ A, t j := Finset.sum_pos (fun j hj => ht j (Finset.ne_of_mem_erase hj)) hA_ne
  refine ⟨P.scale * Real.log (∑ j ∈ A, t j), ?_⟩
  rintro r ⟨N, hNpos, hfloor, rfl⟩
  have hN_r : (0 : ℝ) < (N : ℝ) := by exact_mod_cast hNpos
  have hle := polyMulKObj_eval_le_scale_log_sum hk P out (fun j => ⌊(N : ℝ) * t j⌋₊) hfloor
  have hsum_le : ((∑ j ∈ A, ⌊(N : ℝ) * t j⌋₊ : ℕ) : ℝ) ≤ (N : ℝ) * ∑ j ∈ A, t j := by
    push_cast; rw [Finset.mul_sum]
    exact Finset.sum_le_sum fun j hj =>
      Nat.floor_le (mul_nonneg hN_r.le (ht j (Finset.ne_of_mem_erase hj)).le)
  have hsum_pos : (0 : ℝ) < ((∑ j ∈ A, ⌊(N : ℝ) * t j⌋₊ : ℕ) : ℝ) := by
    exact_mod_cast Finset.sum_pos (fun j hj => hfloor j (Finset.ne_of_mem_erase hj)) hA_ne
  have hlog : Real.log ((∑ j ∈ A, ⌊(N : ℝ) * t j⌋₊ : ℕ) : ℝ) ≤
      Real.log (N : ℝ) + Real.log (∑ j ∈ A, t j) := by
    rw [← Real.log_mul hN_r.ne' hSpos.ne']
    exact Real.log_le_log hsum_pos hsum_le
  have hsc := pb_scale_nonneg P
  nlinarith

private lemma polyProfile_tendsto {K : Type} [Field K] [Infinite K] {k : ℕ} {hk : 1 < k}
    (P : Price K k hk) (out : Fin k) {t : Fin k → ℝ} (ht : ∀ j, j ≠ out → 0 < t j) :
    Tendsto (fun N : ℕ =>
      P.eval (polyMulKObj K out (fun j => max 1 ⌊(N : ℝ) * t j⌋₊)) - P.scale * Real.log (N : ℝ))
      atTop (𝓝 (polyProfile P out t)) := by
  let A := Finset.univ.erase out
  let S_set := { r : ℝ | ∃ N : ℕ, 0 < N ∧ (∀ j : Fin k, j ≠ out → 1 ≤ ⌊(N : ℝ) * t j⌋₊) ∧
    r = P.eval (polyMulKObj K out (fun j => ⌊(N : ℝ) * t j⌋₊)) - P.scale * Real.log (N : ℝ) }
  have hne := polyProfile_set_nonempty P out ht
  have hbdd := polyProfile_set_bddAbove P out ht
  rw [Metric.tendsto_atTop]
  intro ε hε
  obtain ⟨r₀, ⟨M, hMpos, hMfloor, rfl⟩, hr₀⟩ := exists_lt_of_lt_csSup hne (sub_lt_self (sSup S_set) (half_pos hε))
  have hM_r : (0 : ℝ) < (M : ℝ) := by exact_mod_cast hMpos
  have hlog_tend : Tendsto (fun N : ℕ => P.scale * Real.log (((N / M) * M : ℕ) / (N : ℝ))) atTop (𝓝 0) := by
    have hq_tend : Tendsto (fun N : ℕ => (((N / M) * M : ℕ) : ℝ) / (N : ℝ)) atTop (𝓝 1) := by
      refine tendsto_of_tendsto_of_tendsto_of_le_of_le'
        (g := fun N : ℕ => 1 - (M : ℝ) / (N : ℝ)) (h := fun _ => (1 : ℝ)) ?_ tendsto_const_nhds ?_ ?_
      · simpa using (tendsto_const_nhds (x := (1 : ℝ))).sub
          ((tendsto_const_nhds (x := (M : ℝ))).div_atTop tendsto_natCast_atTop_atTop)
      · filter_upwards [eventually_ge_atTop M] with N hNM
        have hNpos : (0 : ℝ) < (N : ℝ) := lt_of_lt_of_le hM_r (by exact_mod_cast hNM)
        have hrem : N % M < M := Nat.mod_lt N hMpos
        have hdiv : (N / M) * M + N % M = N := by rw [mul_comm]; exact Nat.div_add_mod N M
        have h1 : (N : ℝ) - (M : ℝ) ≤ (((N / M) * M : ℕ) : ℝ) := by
          have : N ≤ (N / M) * M + M := by omega
          have : (N : ℝ) ≤ (((N / M) * M : ℕ) : ℝ) + (M : ℝ) := by exact_mod_cast this
          linarith
        rw [le_div_iff₀ hNpos, sub_mul, one_mul, div_mul_cancel₀ _ hNpos.ne']; linarith
      · filter_upwards [eventually_ge_atTop M] with N hNM
        have hNpos : (0 : ℝ) < (N : ℝ) := lt_of_lt_of_le hM_r (by exact_mod_cast hNM)
        rw [div_le_one hNpos]
        exact_mod_cast Nat.div_mul_le_self N M
    have hlog1 := (Real.continuousAt_log one_ne_zero).tendsto.comp hq_tend
    rw [Real.log_one] at hlog1
    simpa using hlog1.const_mul P.scale
  obtain ⟨N₁, hN₁⟩ := (Metric.tendsto_atTop.mp hlog_tend) (ε / 2) (half_pos hε)
  refine ⟨max M N₁, fun N hN => ?_⟩
  have hNM : M ≤ N := le_trans (le_max_left _ _) hN
  have hNN₁ : N₁ ≤ N := le_trans (le_max_right _ _) hN
  have hNpos : 0 < N := lt_of_lt_of_le hMpos hNM
  have hNfloor : ∀ j : Fin k, j ≠ out → 1 ≤ ⌊(N : ℝ) * t j⌋₊ := fun j hj =>
    le_trans (hMfloor j hj) (Nat.floor_mono (mul_le_mul_of_nonneg_right (by exact_mod_cast hNM) (ht j hj).le))
  have hcongr : P.eval (polyMulKObj K out (fun j => max 1 ⌊(N : ℝ) * t j⌋₊)) =
      P.eval (polyMulKObj K out (fun j => ⌊(N : ℝ) * t j⌋₊)) :=
    pb_eval_iso P (polyMulKObj_congr_iso (by omega) out (fun j hj => by omega)
      (fun j hj => max_eq_right (hNfloor j hj)))
      (polyMulKObj_ne_zero (by omega) out _ fun j _ => by omega)
      (polyMulKObj_ne_zero (by omega) out _ hNfloor)
  have hup : P.eval (polyMulKObj K out (fun j => max 1 ⌊(N : ℝ) * t j⌋₊)) - P.scale * Real.log (N : ℝ) ≤
      polyProfile P out t := by
    rw [hcongr]
    exact le_csSup hbdd ⟨N, hNpos, hNfloor, rfl⟩
  let q := N / M
  have hqpos : 1 ≤ q := Nat.div_pos hNM hMpos
  have hqM_le : q * M ≤ N := Nat.div_mul_le_self N M
  have hmul_floor : ∀ j : Fin k, j ≠ out → q * ⌊(M : ℝ) * t j⌋₊ ≤ ⌊(N : ℝ) * t j⌋₊ := fun j hj => by
    have h1 : (q : ℝ) * (⌊(M : ℝ) * t j⌋₊ : ℝ) ≤ (q : ℝ) * ((M : ℝ) * t j) :=
      mul_le_mul_of_nonneg_left (Nat.floor_le (mul_nonneg hM_r.le (ht j hj).le)) (Nat.cast_nonneg q)
    have h2 : (q : ℝ) * ((M : ℝ) * t j) ≤ (N : ℝ) * t j := by
      rw [← mul_assoc]
      exact mul_le_mul_of_nonneg_right (by exact_mod_cast hqM_le) (ht j hj).le
    exact Nat.le_floor (by push_cast; exact h1.trans h2)
  have hmono := pb_eval_mono P (polyMulKObj_mono (by omega) out
      (fun j hj => Nat.mul_pos (by omega) (hMfloor j hj)) hmul_floor)
    (polyMulKObj_ne_zero (by omega) out _ fun j hj => Nat.mul_pos (by omega) (hMfloor j hj))
  have hsup := polyMulKObj_supermul hk P out hqpos (fun j => ⌊(M : ℝ) * t j⌋₊) hMfloor
  have hlog_split : P.scale * Real.log (q : ℝ) + P.scale * Real.log (M : ℝ) - P.scale * Real.log (N : ℝ) =
      P.scale * Real.log (((q * M : ℕ) : ℝ) / (N : ℝ)) := by
    have hq_r : (0 : ℝ) < (q : ℝ) := by exact_mod_cast hqpos
    have hN_r : (0 : ℝ) < (N : ℝ) := by exact_mod_cast hNpos
    have hqM_r : (0 : ℝ) < ((q * M : ℕ) : ℝ) := by push_cast; exact mul_pos hq_r hM_r
    rw [Real.log_div hqM_r.ne' hN_r.ne', Nat.cast_mul, Real.log_mul hq_r.ne' hM_r.ne']; ring
  have hlow_err := hN₁ N hNN₁
  rw [Real.dist_eq, sub_zero] at hlow_err
  have hlow_err' : -(ε / 2) < P.scale * Real.log (((q * M : ℕ) : ℝ) / (N : ℝ)) := by
    have := (abs_lt.mp hlow_err).1; exact this
  rw [Real.dist_eq, abs_lt]
  constructor
  · change -(ε) < P.eval (polyMulKObj K out (fun j => max 1 ⌊(N : ℝ) * t j⌋₊)) -
      P.scale * Real.log (N : ℝ) - polyProfile P out t
    rw [hcongr]
    change -(ε) < _ - sSup S_set
    linarith
  · linarith

private lemma polyProfile_le_scale_log_sum {K : Type} [Field K] [Infinite K] {k : ℕ} {hk : 1 < k}
    (P : Price K k hk) (out : Fin k) {t : Fin k → ℝ} (ht : ∀ j, j ≠ out → 0 < t j) :
    polyProfile P out t ≤ P.scale * Real.log (∑ j ∈ Finset.univ.erase out, t j) := by
  refine csSup_le (polyProfile_set_nonempty P out ht) ?_
  rintro r ⟨N, hNpos, hfloor, rfl⟩
  let A := Finset.univ.erase out
  have hA_ne : A.Nonempty := by
    have : A.card = k - 1 := by simp [A]
    exact Finset.card_pos.mp (by omega)
  have hN_r : (0 : ℝ) < (N : ℝ) := by exact_mod_cast hNpos
  have hSpos : 0 < ∑ j ∈ A, t j := Finset.sum_pos (fun j hj => ht j (Finset.ne_of_mem_erase hj)) hA_ne
  have hle := polyMulKObj_eval_le_scale_log_sum hk P out (fun j => ⌊(N : ℝ) * t j⌋₊) hfloor
  have hsum_le : ((∑ j ∈ A, ⌊(N : ℝ) * t j⌋₊ : ℕ) : ℝ) ≤ (N : ℝ) * ∑ j ∈ A, t j := by
    push_cast; rw [Finset.mul_sum]
    exact Finset.sum_le_sum fun j hj => Nat.floor_le (mul_nonneg hN_r.le (ht j (Finset.ne_of_mem_erase hj)).le)
  have hsum_pos : (0 : ℝ) < ((∑ j ∈ A, ⌊(N : ℝ) * t j⌋₊ : ℕ) : ℝ) := by
    exact_mod_cast Finset.sum_pos (fun j hj => hfloor j (Finset.ne_of_mem_erase hj)) hA_ne
  have hlog : Real.log ((∑ j ∈ A, ⌊(N : ℝ) * t j⌋₊ : ℕ) : ℝ) ≤
      Real.log (N : ℝ) + Real.log (∑ j ∈ A, t j) := by
    rw [← Real.log_mul hN_r.ne' hSpos.ne']; exact Real.log_le_log hsum_pos hsum_le
  have hsc := pb_scale_nonneg P
  nlinarith

private lemma eval_polyMulKObj_le_polyProfile {K : Type} [Field K] [Infinite K] {k : ℕ} {hk : 1 < k}
    (P : Price K k hk) (out : Fin k) (L : Fin k → ℕ) (hL : ∀ j : Fin k, j ≠ out → 1 ≤ L j) :
    P.eval (polyMulKObj K out L) ≤ polyProfile P out (fun j => (L j : ℝ)) := by
  have ht : ∀ j, j ≠ out → 0 < (L j : ℝ) := fun j hj => by exact_mod_cast hL j hj
  have hbdd := polyProfile_set_bddAbove P out ht
  have hmem : P.eval (polyMulKObj K out L) ∈
      { r : ℝ | ∃ N : ℕ, 0 < N ∧ (∀ j : Fin k, j ≠ out → 1 ≤ ⌊(N : ℝ) * (L j : ℝ)⌋₊) ∧
        r = P.eval (polyMulKObj K out (fun j => ⌊(N : ℝ) * (L j : ℝ)⌋₊)) - P.scale * Real.log (N : ℝ) } := by
    refine ⟨1, Nat.one_pos, fun j hj => ?_, ?_⟩
    · simp [hL j hj]
    · simp only [Nat.cast_one, one_mul, Nat.floor_natCast, Real.log_one, mul_zero, sub_zero]
  exact le_csSup hbdd hmem

private lemma polyProfile_mono {K : Type} [Field K] [Infinite K] {k : ℕ} {hk : 1 < k}
    (P : Price K k hk) (out : Fin k) {t t' : Fin k → ℝ}
    (ht : ∀ j, j ≠ out → 0 < t j) (hle : ∀ j, j ≠ out → t j ≤ t' j) :
    polyProfile P out t ≤ polyProfile P out t' := by
  have ht' : ∀ j, j ≠ out → 0 < t' j := fun j hj => lt_of_lt_of_le (ht j hj) (hle j hj)
  refine le_of_tendsto_of_tendsto (polyProfile_tendsto P out ht) (polyProfile_tendsto P out ht') ?_
  filter_upwards with N
  have h1 := pb_eval_mono P (polyMulKObj_mono (by omega) out (fun j _ => by omega)
      (fun j hj => max_le_max_left 1 (Nat.floor_mono (mul_le_mul_of_nonneg_left (hle j hj) (Nat.cast_nonneg N)))))
    (polyMulKObj_ne_zero (by omega) out _ fun j _ => by omega)
  linarith

private lemma polyProfile_congr {K : Type} [Field K] [Infinite K] {k : ℕ} {hk : 1 < k}
    (P : Price K k hk) (out : Fin k) {t t' : Fin k → ℝ}
    (ht : ∀ j, j ≠ out → 0 < t j) (heq : ∀ j, j ≠ out → t j = t' j) :
    polyProfile P out t = polyProfile P out t' :=
  le_antisymm (polyProfile_mono P out ht fun j hj => (heq j hj).le)
    (polyProfile_mono P out (fun j hj => by rw [← heq j hj]; exact ht j hj) fun j hj => (heq j hj).ge)

private lemma polyProfile_scale {K : Type} [Field K] [Infinite K] {k : ℕ} {hk : 1 < k}
    (P : Price K k hk) (out : Fin k) {t : Fin k → ℝ} (ht : ∀ j, j ≠ out → 0 < t j)
    {c : ℝ} (hc : 0 < c) :
    polyProfile P out (fun j => c * t j) = polyProfile P out t + P.scale * Real.log c := by
  have hct : ∀ j, j ≠ out → 0 < c * t j := fun j hj => mul_pos hc (ht j hj)
  have hlim_c := polyProfile_tendsto P out hct
  have hlim_t := polyProfile_tendsto P out ht
  have hM_top : Tendsto (fun N : ℕ => ⌊(N : ℝ) * c⌋₊) atTop atTop :=
    tendsto_nat_floor_atTop.comp (tendsto_natCast_atTop_atTop.atTop_mul_const hc)
  have hM1_top : Tendsto (fun N : ℕ => ⌊(N : ℝ) * c⌋₊ + 1) atTop atTop :=
    (tendsto_add_atTop_nat 1).comp hM_top
  have hrat_lo : Tendsto (fun N : ℕ => (⌊(N : ℝ) * c⌋₊ : ℝ) / (N : ℝ)) atTop (𝓝 c) := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le'
      (g := fun N : ℕ => c - 1 / (N : ℝ)) (h := fun _ => c) ?_ tendsto_const_nhds ?_ ?_
    · simpa using tendsto_const_nhds.sub (tendsto_one_div_atTop_nhds_zero_nat (𝕜 := ℝ))
    · filter_upwards [eventually_gt_atTop 0] with N hN
      have hN_r : (0 : ℝ) < (N : ℝ) := by exact_mod_cast hN
      rw [le_div_iff₀ hN_r, sub_mul, one_div_mul_cancel hN_r.ne']
      linarith [Nat.lt_floor_add_one ((N : ℝ) * c)]
    · filter_upwards [eventually_gt_atTop 0] with N hN
      have hN_r : (0 : ℝ) < (N : ℝ) := by exact_mod_cast hN
      rw [div_le_iff₀ hN_r, mul_comm]
      exact Nat.floor_le (by positivity)
  have hrat_hi : Tendsto (fun N : ℕ => ((⌊(N : ℝ) * c⌋₊ + 1 : ℕ) : ℝ) / (N : ℝ)) atTop (𝓝 c) := by
    have h1 : (fun N : ℕ => ((⌊(N : ℝ) * c⌋₊ + 1 : ℕ) : ℝ) / (N : ℝ)) =
        fun N : ℕ => (⌊(N : ℝ) * c⌋₊ : ℝ) / (N : ℝ) + 1 / (N : ℝ) := by
      funext N; push_cast; rw [add_div]
    rw [h1]
    simpa using hrat_lo.add (tendsto_one_div_atTop_nhds_zero_nat (𝕜 := ℝ))
  have hlo : Tendsto (fun N : ℕ =>
      (P.eval (polyMulKObj K out (fun j => max 1 ⌊(⌊(N : ℝ) * c⌋₊ : ℝ) * t j⌋₊)) -
        P.scale * Real.log (⌊(N : ℝ) * c⌋₊ : ℝ)) +
      P.scale * Real.log ((⌊(N : ℝ) * c⌋₊ : ℝ) / (N : ℝ)))
      atTop (𝓝 (polyProfile P out t + P.scale * Real.log c)) :=
    (hlim_t.comp hM_top).add (((Real.continuousAt_log hc.ne').tendsto.comp hrat_lo).const_mul P.scale)
  have hhi : Tendsto (fun N : ℕ =>
      (P.eval (polyMulKObj K out (fun j => max 1 ⌊((⌊(N : ℝ) * c⌋₊ + 1 : ℕ) : ℝ) * t j⌋₊)) -
        P.scale * Real.log ((⌊(N : ℝ) * c⌋₊ + 1 : ℕ) : ℝ)) +
      P.scale * Real.log (((⌊(N : ℝ) * c⌋₊ + 1 : ℕ) : ℝ) / (N : ℝ)))
      atTop (𝓝 (polyProfile P out t + P.scale * Real.log c)) :=
    (hlim_t.comp hM1_top).add (((Real.continuousAt_log hc.ne').tendsto.comp hrat_hi).const_mul P.scale)
  refine le_antisymm ?_ ?_
  · refine le_of_tendsto_of_tendsto hlim_c hhi ?_
    filter_upwards [eventually_gt_atTop 0] with N hN
    have hN_r : (0 : ℝ) < (N : ℝ) := by exact_mod_cast hN
    have hM1_r : (0 : ℝ) < ((⌊(N : ℝ) * c⌋₊ + 1 : ℕ) : ℝ) := by positivity
    have hle1 : ∀ j, j ≠ out → max 1 ⌊(N : ℝ) * (c * t j)⌋₊ ≤ max 1 ⌊((⌊(N : ℝ) * c⌋₊ + 1 : ℕ) : ℝ) * t j⌋₊ := fun j hj => by
      refine max_le_max_left 1 (Nat.floor_mono ?_)
      rw [← mul_assoc]
      refine mul_le_mul_of_nonneg_right ?_ (ht j hj).le
      push_cast; exact (Nat.lt_floor_add_one _).le
    have hm := pb_eval_mono P (polyMulKObj_mono (by omega) out (fun j _ => by omega) hle1)
      (polyMulKObj_ne_zero (by omega) out _ fun j _ => by omega)
    rw [Real.log_div hM1_r.ne' hN_r.ne']; linarith
  · refine le_of_tendsto_of_tendsto hlo hlim_c ?_
    filter_upwards [hM_top.eventually (eventually_gt_atTop 0), eventually_gt_atTop 0] with N hMpos hN
    have hN_r : (0 : ℝ) < (N : ℝ) := by exact_mod_cast hN
    have hM_r : (0 : ℝ) < (⌊(N : ℝ) * c⌋₊ : ℝ) := by exact_mod_cast hMpos
    have hle1 : ∀ j, j ≠ out → max 1 ⌊(⌊(N : ℝ) * c⌋₊ : ℝ) * t j⌋₊ ≤ max 1 ⌊(N : ℝ) * (c * t j)⌋₊ := fun j hj => by
      refine max_le_max_left 1 (Nat.floor_mono ?_)
      rw [← mul_assoc]
      exact mul_le_mul_of_nonneg_right (Nat.floor_le (mul_nonneg hN_r.le hc.le)) (ht j hj).le
    have hm := pb_eval_mono P (polyMulKObj_mono (by omega) out (fun j _ => by omega) hle1)
      (polyMulKObj_ne_zero (by omega) out _ fun j _ => by omega)
    rw [Real.log_div hM_r.ne' hN_r.ne']; linarith

/-! ## Section 1: `StarCtx`, `D_k` (`k ∈ {3, 4}`) geometry, convexity, monotonicity, Lipschitz, continuity -/

private structure StarCtx where
  F : Type
  [field : Field F]
  [inf : Infinite F]
  X : SpectralSpace F
  hCoupled : ∀ {d m : ℕ} (hd : 1 < d) (_ : 1 < m) (x : Fin d → X.carrier)
      (a b z : Fin m → Fin d) (t : Fin m → ℝ),
    (∀ r, 0 ≤ t r ∧ t r ≤ 1) →
    (∀ r, dist (x (a r)) (x (z r)) = t r * dist (x (a r)) (x (b r)) ∧
          dist (x (z r)) (x (b r)) = (1 - t r) * dist (x (a r)) (x (b r))) →
    ∀ (μ : (Fin m → Bool) → ℝ),
      (∀ v, 0 ≤ μ v) → (∑ v, μ v = 1) →
      (∀ r, (∑ v ∈ Finset.univ.filter (fun v : Fin m → Bool => v r = true), μ v) = t r) →
      ∀ (T : MME.TensorObj F m), T.t ≠ 0 →
        (X.price hd x).eval (relabelObj F z T) ≤
          ∑ v : Fin m → Bool, μ v *
            (X.price hd x).eval (relabelObj F (fun r => if v r then b r else a r) T)
  O : X.carrier
  ray : Fin 4 → ℝ → X.carrier
  hray0 : ∀ i : Fin 4, ray i 0 = O
  hdistO : ∀ (i : Fin 4) (r : ℝ), 0 ≤ r → dist O (ray i r) = r
  hdist_ne : ∀ (i j : Fin 4) (a b : ℝ), i ≠ j → 0 ≤ a → 0 ≤ b →
    dist (ray i a) (ray j b) = a + b
  hdist_eq : ∀ (i : Fin 4) (a b : ℝ), 0 ≤ a → 0 ≤ b →
    dist (ray i a) (ray i b) = |a - b|
  hHomog : ∀ {d : ℕ} (hd : 1 < d) (idx : Fin d → Fin 4) (r : Fin d → ℝ),
    (∀ s, 0 ≤ r s) → ∀ lam : ℝ, 0 < lam → ∀ T : MME.TensorObj F d, T.t ≠ 0 →
      (X.price hd (fun s => ray (idx s) (lam * r s))).eval T =
        lam * (X.price hd (fun s => ray (idx s) (r s))).eval T
  hSymm : ∀ {d : ℕ} (hd : 1 < d) (σ : Equiv.Perm (Fin 4))
    (idx : Fin d → Fin 4) (r : Fin d → ℝ),
    (∀ s, 0 ≤ r s) → ∀ T : MME.TensorObj F d, T.t ≠ 0 →
      (X.price hd (fun s => ray (σ (idx s)) (r s))).eval T =
        (X.price hd (fun s => ray (idx s) (r s))).eval T

attribute [instance] StarCtx.field StarCtx.inf

private def starPrice4 (ctx : StarCtx) (a : Fin 4 → ℝ) : Price ctx.F 4 (by omega) :=
  ctx.X.price (by omega : 1 < 4) (fun i => ctx.ray i (a i))

private def starPrice3 (ctx : StarCtx) (a : Fin 3 → ℝ) : Price ctx.F 3 (by omega) :=
  ctx.X.price (by omega : 1 < 3) (fun i => ctx.ray i.castSucc (a i))

private def D4 (ctx : StarCtx) (a : Fin 4 → ℝ) : ℝ := (starPrice4 ctx a).scale
private def D3 (ctx : StarCtx) (a : Fin 3 → ℝ) : ℝ := (starPrice3 ctx a).scale

private lemma price_scale_le_of_comp {K : Type} [Field K] (X : SpectralSpace K)
    {d d' : ℕ} (hd : 1 < d) (hd' : 1 < d') (f : Fin d' → Fin d) (x : Fin d → X.carrier) :
    (X.price hd' (x ∘ f)).scale ≤ (X.price hd x).scale := by
  have hne : (MME.TensorObj.diagObj K d' 2).t ≠ 0 := diagObj_ne_zero (by omega) (by omega)
  have h1 : (X.price hd' (x ∘ f)).eval (MME.TensorObj.diagObj K d' 2) =
      (X.price hd x).eval (relabelObj K f (MME.TensorObj.diagObj K d' 2)) :=
    X.price_relabel hd' hd f x _ hne
  have hrel_ne : (relabelObj K f (MME.TensorObj.diagObj K d' 2)).t ≠ 0 := by
    intro h0
    let ev0 (s : Fin d) : PiTensorProduct K (fun i : { a : Fin d' // f a = s } => Fin 2 → K) →ₗ[K] K :=
      PiTensorProduct.lift
        { toFun := fun v => ∏ i : { a : Fin d' // f a = s }, v i 0
          map_update_add' := fun v i₀ x y => by
            rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ i₀),
              ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ i₀),
              ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ i₀)]
            simp only [Function.update_self, Pi.add_apply]
            have hrest : ∀ z : Fin 2 → K,
                (∏ i ∈ Finset.univ.erase i₀, Function.update v i₀ z i 0) =
                ∏ i ∈ Finset.univ.erase i₀, v i 0 := fun z =>
              Finset.prod_congr rfl fun i hi => by
                rw [Function.update_of_ne (Finset.ne_of_mem_erase hi)]
            rw [hrest (x + y), hrest x, hrest y, add_mul]
          map_update_smul' := fun v i₀ c x => by
            rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ i₀),
              ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ i₀)]
            simp only [Function.update_self, Pi.smul_apply, smul_eq_mul]
            have hrest : ∀ z : Fin 2 → K,
                (∏ i ∈ Finset.univ.erase i₀, Function.update v i₀ z i 0) =
                ∏ i ∈ Finset.univ.erase i₀, v i 0 := fun z =>
              Finset.prod_congr rfl fun i hi => by
                rw [Function.update_of_ne (Finset.ne_of_mem_erase hi)]
            rw [hrest (c • x), hrest x, mul_assoc] }
    have hval0 : (constantBaseRingEquiv (Fin d) K)
        (PiTensorProduct.map ev0 (relabelObj K f (MME.TensorObj.diagObj K d' 2)).t) = 0 := by
      have h1' : (relabelObj K f (MME.TensorObj.diagObj K d' 2)).t =
          (0 : PiTensorProduct K (fun s : Fin d =>
            PiTensorProduct K (fun _ : { a : Fin d' // f a = s } => Fin 2 → K))) := h0
      rw [h1', map_zero, map_zero]
    have hcalc : (constantBaseRingEquiv (Fin d) K)
        (PiTensorProduct.map ev0 (relabelObj K f (MME.TensorObj.diagObj K d' 2)).t) = 1 := by
      let L := PiTensorProduct.lift (relabelMultilinear K f (MME.TensorObj.diagObj K d' 2))
      have hsum_L : L (MME.TensorObj.diagObj K d' 2).t =
          ∑ j : Fin 2, L (tprod K (s := (MME.TensorObj.diagObj K d' 2).V)
            (fun _ : Fin d' => (Pi.single j (1 : K) : Fin 2 → K))) := by
        show L (∑ j : Fin 2, tprod K (s := (MME.TensorObj.diagObj K d' 2).V)
            (fun _ : Fin d' => (Pi.single j (1 : K) : Fin 2 → K))) = _
        exact map_sum L _ _
      change (constantBaseRingEquiv (Fin d) K)
        (PiTensorProduct.map ev0 (L (MME.TensorObj.diagObj K d' 2).t)) = 1
      rw [hsum_L]
      have hmap_sum : PiTensorProduct.map ev0
          (∑ j : Fin 2, L (tprod K (s := (MME.TensorObj.diagObj K d' 2).V)
            (fun _ : Fin d' => (Pi.single j (1 : K) : Fin 2 → K)))) =
          ∑ j : Fin 2, PiTensorProduct.map ev0
            (L (tprod K (s := (MME.TensorObj.diagObj K d' 2).V)
              (fun _ : Fin d' => (Pi.single j (1 : K) : Fin 2 → K)))) :=
        map_sum (PiTensorProduct.map ev0) _ _
      erw [hmap_sum]
      rw [map_sum, Fin.sum_univ_two]
      have hterm0 : (constantBaseRingEquiv (Fin d) K) (PiTensorProduct.map ev0
          (L (tprod K (s := (MME.TensorObj.diagObj K d' 2).V)
            (fun _ : Fin d' => (Pi.single 0 (1 : K) : Fin 2 → K))))) = 1 := by
        dsimp only [L]
        let v0 : ∀ i : Fin d', (MME.TensorObj.diagObj K d' 2).V i := fun _ => Pi.single 0 (1 : K)
        have hl0 : PiTensorProduct.lift (relabelMultilinear K f (MME.TensorObj.diagObj K d' 2))
            (tprod K v0) = relabelMultilinear K f (MME.TensorObj.diagObj K d' 2) v0 :=
          PiTensorProduct.lift.tprod v0
        erw [hl0]
        change (constantBaseRingEquiv (Fin d) K) (PiTensorProduct.map ev0
          (tprod K fun s : Fin d => tprod K (fun _ : { a : Fin d' // f a = s } =>
            (Pi.single 0 (1 : K) : Fin 2 → K)))) = 1
        rw [PiTensorProduct.map_tprod, constantBaseRingEquiv_tprod]
        refine Finset.prod_eq_one fun s _ => ?_
        dsimp only [ev0]; rw [PiTensorProduct.lift.tprod]
        change (∏ _i : { a : Fin d' // f a = s }, (Pi.single 0 (1 : K) : Fin 2 → K) 0) = 1
        exact Finset.prod_eq_one fun _ _ => Pi.single_eq_same (M := fun _ : Fin 2 => K) 0 (1 : K)
      have hterm1 : (constantBaseRingEquiv (Fin d) K) (PiTensorProduct.map ev0
          (L (tprod K (s := (MME.TensorObj.diagObj K d' 2).V)
            (fun _ : Fin d' => (Pi.single 1 (1 : K) : Fin 2 → K))))) = 0 := by
        dsimp only [L]
        let v1 : ∀ i : Fin d', (MME.TensorObj.diagObj K d' 2).V i := fun _ => Pi.single 1 (1 : K)
        have hl1 : PiTensorProduct.lift (relabelMultilinear K f (MME.TensorObj.diagObj K d' 2))
            (tprod K v1) = relabelMultilinear K f (MME.TensorObj.diagObj K d' 2) v1 :=
          PiTensorProduct.lift.tprod v1
        erw [hl1]
        change (constantBaseRingEquiv (Fin d) K) (PiTensorProduct.map ev0
          (tprod K fun s : Fin d => tprod K (fun _ : { a : Fin d' // f a = s } =>
            (Pi.single 1 (1 : K) : Fin 2 → K)))) = 0
        rw [PiTensorProduct.map_tprod, constantBaseRingEquiv_tprod]
        let a0 : Fin d' := ⟨0, by omega⟩
        refine Finset.prod_eq_zero (Finset.mem_univ (f a0)) ?_
        dsimp only [ev0]; rw [PiTensorProduct.lift.tprod]
        exact Finset.prod_eq_zero (Finset.mem_univ (⟨a0, rfl⟩ : { a : Fin d' // f a = f a0 }))
          (Pi.single_eq_of_ne (M := fun _ : Fin 2 => K) (by decide : (0 : Fin 2) ≠ 1) (1 : K))
      rw [hterm0, hterm1, add_zero]
    rw [hcalc] at hval0; exact one_ne_zero hval0
  have hle := pb_eval_mono (X.price hd x) (relabelObj_diagObj_restrict f 2) hrel_ne
  rw [← h1, pb_eval_diag _ (by omega), pb_eval_diag _ (by omega)] at hle
  exact le_of_mul_le_mul_right hle (Real.log_pos (by norm_num))

private lemma scale_two_points {K : Type} [Field K] (X : SpectralSpace K) (u v : X.carrier) :
    (X.price (by omega : 1 < 2) ![u, v]).scale = dist u v := by
  have heq : (X.price (by omega : 1 < 2) ![u, v]).eval (MME.TensorObj.diagObj K 2 2) =
      (X.price (by omega : 1 < 2) ![u, v]).eval (edgeObj K 2 0 1 2) := by
    have hiso : MME.TensorObj.Isomorphic (MME.TensorObj.diagObj K 2 2) (edgeObj K 2 0 1 2) := by
      rw [diagObj_eq_coordTensor (by omega : 0 < 2) 2, edgeObj_eq_coordTensor (by decide : (0 : Fin 2) ≠ 1) 2]
      have hdims : ∀ s : Fin 2, (2 : ℕ) = (if s = 0 ∨ s = 1 then 2 else 1) := fun s => by fin_cases s <;> rfl
      refine coordTensor_iso_of_equiv (fun s => finCongr (hdims s)) _ _ fun idx => ?_
      refine if_congr ⟨fun h => ?_, fun h s => ?_⟩ rfl rfl
      · have h1 := h 1; exact (congrArg Fin.val h1).symm
      · fin_cases s
        · rfl
        · exact Fin.ext h.symm
    exact pb_eval_iso _ hiso (diagObj_ne_zero (by omega) (by omega))
      (edgeObj_ne_zero (by decide) (by omega))
  rw [pb_eval_diag _ (by omega), pb_eval_edge _ 0 1 (by omega), X.price_edge] at heq
  exact mul_right_cancel₀ (ne_of_gt (Real.log_pos (by norm_num))) heq

private lemma price_scale_homog (ctx : StarCtx) {d : ℕ} (hd : 1 < d)
    (idx : Fin d → Fin 4) (r : Fin d → ℝ) (hr : ∀ s, 0 ≤ r s) {lam : ℝ} (hlam : 0 < lam) :
    (ctx.X.price hd (fun s => ctx.ray (idx s) (lam * r s))).scale =
      lam * (ctx.X.price hd (fun s => ctx.ray (idx s) (r s))).scale := by
  have h := ctx.hHomog hd idx r hr lam hlam (MME.TensorObj.diagObj ctx.F d 2)
    (diagObj_ne_zero (by omega) (by omega))
  rw [pb_eval_diag _ (by omega), pb_eval_diag _ (by omega)] at h
  have hlog : Real.log ((2 : ℕ) : ℝ) ≠ 0 := ne_of_gt (Real.log_pos (by norm_num))
  exact mul_right_cancel₀ hlog (by linarith)

private lemma price_scale_symm (ctx : StarCtx) {d : ℕ} (hd : 1 < d)
    (σ : Equiv.Perm (Fin 4)) (idx : Fin d → Fin 4) (r : Fin d → ℝ) (hr : ∀ s, 0 ≤ r s) :
    (ctx.X.price hd (fun s => ctx.ray (σ (idx s)) (r s))).scale =
      (ctx.X.price hd (fun s => ctx.ray (idx s) (r s))).scale := by
  have h := ctx.hSymm hd σ idx r hr (MME.TensorObj.diagObj ctx.F d 2)
    (diagObj_ne_zero (by omega) (by omega))
  rw [pb_eval_diag _ (by omega), pb_eval_diag _ (by omega)] at h
  exact mul_right_cancel₀ (ne_of_gt (Real.log_pos (by norm_num))) h

private lemma scale_add_origin (ctx : StarCtx) {k : ℕ} (hk : 1 < k)
    (idx : Fin k → Fin 4) (r : Fin k → ℝ) (hr : ∀ s, 0 ≤ r s)
    (i₀ i₁ : Fin k) (hi : idx i₀ ≠ idx i₁) (hr₀ : 0 < r i₀) (hr₁ : 0 < r i₁) :
    (ctx.X.price (by omega : 1 < k + 1) (Fin.snoc (fun s => ctx.ray (idx s) (r s)) ctx.O)).scale =
      (ctx.X.price hk (fun s => ctx.ray (idx s) (r s))).scale := by
  let x : Fin (k + 1) → ctx.X.carrier := Fin.snoc (fun s => ctx.ray (idx s) (r s)) ctx.O
  refine le_antisymm ?_ ?_
  · let a_map : Fin (k + 1) → Fin (k + 1) := fun s => if s = Fin.last k then i₀.castSucc else s
    let b_map : Fin (k + 1) → Fin (k + 1) := fun s => if s = Fin.last k then i₁.castSucc else s
    let θ : ℝ := r i₀ / (r i₀ + r i₁)
    have hθ0 : 0 ≤ θ := by positivity
    have hθ1 : θ ≤ 1 := by rw [div_le_one (by linarith)]; linarith
    let t_map : Fin (k + 1) → ℝ := fun s => if s = Fin.last k then θ else 0
    let v0 : Fin (k + 1) → Bool := fun _ => false
    let v1 : Fin (k + 1) → Bool := fun s => decide (s = Fin.last k)
    have hv_ne : v0 ≠ v1 := fun h => by
      have := congrFun h (Fin.last k); simp [v0, v1] at this
    let μ : (Fin (k + 1) → Bool) → ℝ := fun v => if v = v0 then 1 - θ else if v = v1 then θ else 0
    have hμ_nn : ∀ v, 0 ≤ μ v := fun v => by dsimp only [μ]; split_ifs <;> linarith
    have hμ_sum : ∑ v : Fin (k + 1) → Bool, μ v = 1 := by
      rw [Finset.sum_eq_add v0 v1 hv_ne (fun v _ h => by simp [μ, h.1, h.2])
        (fun h => absurd (Finset.mem_univ _) h) (fun h => absurd (Finset.mem_univ _) h)]
      simp [μ, hv_ne.symm]
    have hμ_marg : ∀ s : Fin (k + 1),
        (∑ v ∈ Finset.univ.filter (fun v : Fin (k + 1) → Bool => v s = true), μ v) = t_map s := by
      intro s; dsimp only [t_map]
      by_cases hs : s = Fin.last k
      · rw [if_pos hs]
        rw [Finset.sum_eq_single v1]
        · simp [μ, hv_ne.symm]
        · intro v hv hne
          have hvs : v s = true := (Finset.mem_filter.mp hv).2
          have hv0 : v ≠ v0 := fun h => by subst h; simp [v0] at hvs
          simp [μ, hv0, hne]
        · intro h; exfalso; apply h; simp [v1, hs]
      · rw [if_neg hs]
        refine Finset.sum_eq_zero fun v hv => ?_
        have hvs : v s = true := (Finset.mem_filter.mp hv).2
        have hv0 : v ≠ v0 := fun h => by subst h; simp [v0] at hvs
        have hv1 : v ≠ v1 := fun h => by subst h; simp [v1, hs] at hvs
        simp [μ, hv0, hv1]
    have hdist : ∀ s : Fin (k + 1),
        dist (x (a_map s)) (x s) = t_map s * dist (x (a_map s)) (x (b_map s)) ∧
        dist (x s) (x (b_map s)) = (1 - t_map s) * dist (x (a_map s)) (x (b_map s)) := by
      intro s; dsimp only [a_map, b_map, t_map]
      by_cases hs : s = Fin.last k
      · subst hs; simp only [↓reduceIte, x, Fin.snoc_last, Fin.snoc_castSucc]
        rw [dist_comm (ctx.ray (idx i₀) (r i₀)) ctx.O, ctx.hdistO _ _ (hr i₀),
          ctx.hdistO _ _ (hr i₁), ctx.hdist_ne _ _ _ _ hi (hr i₀) (hr i₁)]
        have hden : r i₀ + r i₁ ≠ 0 := by linarith
        constructor
        · dsimp only [θ]; field_simp [hden]
        · dsimp only [θ]; field_simp [hden]; ring
      · simp [hs]
    have hC := ctx.hCoupled (by omega : 1 < k + 1) (by omega : 1 < k + 1) x a_map b_map id t_map
      (fun s => by
        dsimp only [t_map]
        by_cases hs : s = Fin.last k
        · rw [if_pos hs]; exact ⟨hθ0, hθ1⟩
        · rw [if_neg hs]; exact ⟨le_refl 0, zero_le_one⟩) hdist μ hμ_nn hμ_sum hμ_marg
      (MME.TensorObj.diagObj ctx.F (k + 1) 2) (diagObj_ne_zero (by omega) (by omega))
    have hLHS : (ctx.X.price (by omega : 1 < k + 1) x).eval
        (relabelObj ctx.F id (MME.TensorObj.diagObj ctx.F (k + 1) 2)) =
        (ctx.X.price (by omega : 1 < k + 1) x).scale * Real.log 2 := by
      have hiso := relabelObj_id_iso (MME.TensorObj.diagObj ctx.F (k + 1) 2)
      have hne : (relabelObj ctx.F id (MME.TensorObj.diagObj ctx.F (k + 1) 2)).t ≠ 0 := by
        intro h0; obtain ⟨f, hf⟩ := hiso.2; rw [h0, map_zero] at hf
        exact diagObj_ne_zero (by omega) (by omega) hf.symm
      rw [pb_eval_iso _ hiso hne (diagObj_ne_zero (by omega) (by omega)), pb_eval_diag _ (by omega)]
      simp only [Nat.cast_ofNat]
    have hbound_v : ∀ v : Fin (k + 1) → Bool, v = v0 ∨ v = v1 →
        (ctx.X.price (by omega : 1 < k + 1) x).eval
          (relabelObj ctx.F (fun s => if v s then b_map s else a_map s)
            (MME.TensorObj.diagObj ctx.F (k + 1) 2)) ≤
          (ctx.X.price hk (fun s => ctx.ray (idx s) (r s))).scale * Real.log 2 := by
      intro v hv
      let g : Fin (k + 1) → Fin k := fun s =>
        if hs : s = Fin.last k then (if v s then i₁ else i₀) else s.castPred hs
      have hcomp : (fun s => if v s then b_map s else a_map s) = Fin.castSucc ∘ g := by
        funext s; dsimp only [g, Function.comp_apply, a_map, b_map]
        by_cases hs : s = Fin.last k
        · rw [dif_pos hs, if_pos hs, if_pos hs]; split_ifs <;> rfl
        · rw [dif_neg hs, if_neg hs, if_neg hs, Fin.castSucc_castPred]; split_ifs <;> rfl
      rw [hcomp, ← ctx.X.price_relabel (by omega : 1 < k + 1) (by omega : 1 < k + 1) (Fin.castSucc ∘ g) x _
          (diagObj_ne_zero (by omega) (by omega)), pb_eval_diag _ (by omega)]
      have hxcomp : x ∘ (Fin.castSucc ∘ g) = (fun s => ctx.ray (idx s) (r s)) ∘ g := by
        funext s; simp [x]
      rw [hxcomp]
      exact mul_le_mul_of_nonneg_right (price_scale_le_of_comp ctx.X hk (by omega) g _)
        (Real.log_pos (by norm_num)).le
    have hRHS : (∑ v : Fin (k + 1) → Bool, μ v *
        (ctx.X.price (by omega : 1 < k + 1) x).eval
          (relabelObj ctx.F (fun s => if v s then b_map s else a_map s)
            (MME.TensorObj.diagObj ctx.F (k + 1) 2))) ≤
        (ctx.X.price hk (fun s => ctx.ray (idx s) (r s))).scale * Real.log 2 := by
      calc _ ≤ ∑ v : Fin (k + 1) → Bool, μ v *
              ((ctx.X.price hk (fun s => ctx.ray (idx s) (r s))).scale * Real.log 2) := by
            refine Finset.sum_le_sum fun v _ => ?_
            by_cases hv : v = v0 ∨ v = v1
            · exact mul_le_mul_of_nonneg_left (hbound_v v hv) (hμ_nn v)
            · push Not at hv; simp [μ, hv.1, hv.2]
        _ = (∑ v, μ v) * ((ctx.X.price hk (fun s => ctx.ray (idx s) (r s))).scale * Real.log 2) := by
            rw [← Finset.sum_mul]
        _ = (ctx.X.price hk (fun s => ctx.ray (idx s) (r s))).scale * Real.log 2 := by
            rw [hμ_sum, one_mul]
    rw [hLHS] at hC
    exact le_of_mul_le_mul_right (hC.trans hRHS) (Real.log_pos (by norm_num))
  · have hx : (fun s => ctx.ray (idx s) (r s)) = x ∘ Fin.castSucc := by funext s; simp [x]
    change (ctx.X.price hk (fun s => ctx.ray (idx s) (r s))).scale ≤ (ctx.X.price (by omega : 1 < k + 1) x).scale
    rw [hx]
    exact price_scale_le_of_comp ctx.X (by omega) hk Fin.castSucc x


private lemma ray_scale_convex (ctx : StarCtx) {k : ℕ} (hk : 1 < k) (idx : Fin k → Fin 4)
    (a b : Fin k → ℝ) (ha : ∀ i, 0 ≤ a i) (hb : ∀ i, 0 ≤ b i) {lam : ℝ} (h0 : 0 ≤ lam) (h1 : lam ≤ 1) :
    (ctx.X.price hk (fun i => ctx.ray (idx i) ((1 - lam) * a i + lam * b i))).scale ≤
      (1 - lam) * (ctx.X.price hk (fun i => ctx.ray (idx i) (a i))).scale +
        lam * (ctx.X.price hk (fun i => ctx.ray (idx i) (b i))).scale := by
  let x : Fin (k + k + k) → ctx.X.carrier := fun s =>
    if h1s : s.1 < k then ctx.ray (idx ⟨s.1, h1s⟩) (a ⟨s.1, h1s⟩)
    else if h2s : s.1 < k + k then ctx.ray (idx ⟨s.1 - k, by omega⟩) (b ⟨s.1 - k, by omega⟩)
    else ctx.ray (idx ⟨s.1 - (k + k), by omega⟩) ((1 - lam) * a ⟨s.1 - (k + k), by omega⟩ + lam * b ⟨s.1 - (k + k), by omega⟩)
  let fa : Fin k → Fin (k + k + k) := fun i => ⟨i.1, by omega⟩
  let fb : Fin k → Fin (k + k + k) := fun i => ⟨k + i.1, by omega⟩
  let fz : Fin k → Fin (k + k + k) := fun i => ⟨k + k + i.1, by omega⟩
  have hxa : ∀ i, x (fa i) = ctx.ray (idx i) (a i) := fun i => by
    dsimp only [x, fa]; rw [dif_pos i.2]
  have hxb : ∀ i, x (fb i) = ctx.ray (idx i) (b i) := fun i => by
    dsimp only [x, fb]; rw [dif_neg (by omega), dif_pos (by omega)]
    have hsub : k + i.1 - k = i.1 := by omega
    simp only [hsub]
  have hxz : ∀ i, x (fz i) = ctx.ray (idx i) ((1 - lam) * a i + lam * b i) := fun i => by
    dsimp only [x, fz]; rw [dif_neg (by omega), dif_neg (by omega)]
    have hsub : k + k + i.1 - (k + k) = i.1 := by omega
    simp only [hsub]
  let v0 : Fin k → Bool := fun _ => false
  let v1 : Fin k → Bool := fun _ => true
  have hv_ne : v0 ≠ v1 := fun h => by
    have := congrFun h ⟨0, by omega⟩; simp [v0, v1] at this
  let μ : (Fin k → Bool) → ℝ := fun v => if v = v0 then 1 - lam else if v = v1 then lam else 0
  have hμ_nn : ∀ v, 0 ≤ μ v := fun v => by dsimp only [μ]; split_ifs <;> linarith
  have hμ_sum : ∑ v : Fin k → Bool, μ v = 1 := by
    rw [Finset.sum_eq_add v0 v1 hv_ne (fun v _ h => by simp [μ, h.1, h.2])
      (fun h => absurd (Finset.mem_univ _) h) (fun h => absurd (Finset.mem_univ _) h)]
    simp [μ, hv_ne.symm]
  have hμ_marg : ∀ r : Fin k,
      (∑ v ∈ Finset.univ.filter (fun v : Fin k → Bool => v r = true), μ v) = lam := by
    intro r
    rw [Finset.sum_eq_single v1]
    · simp [μ, hv_ne.symm]
    · intro v hv hne
      have hvr : v r = true := (Finset.mem_filter.mp hv).2
      have hv0 : v ≠ v0 := fun h => by subst h; simp [v0] at hvr
      simp [μ, hv0, hne]
    · intro h; exfalso; apply h; simp [v1]
  have hdist : ∀ r : Fin k,
      dist (x (fa r)) (x (fz r)) = lam * dist (x (fa r)) (x (fb r)) ∧
      dist (x (fz r)) (x (fb r)) = (1 - lam) * dist (x (fa r)) (x (fb r)) := by
    intro r
    have hcomb_nn : 0 ≤ (1 - lam) * a r + lam * b r := by nlinarith [ha r, hb r]
    rw [hxa r, hxb r, hxz r]
    have hd1 := ctx.hdist_eq (idx r) (a r) ((1 - lam) * a r + lam * b r) (ha r) hcomb_nn
    have hd2 := ctx.hdist_eq (idx r) ((1 - lam) * a r + lam * b r) (b r) hcomb_nn (hb r)
    have hd3 := ctx.hdist_eq (idx r) (a r) (b r) (ha r) (hb r)
    rw [hd1, hd2, hd3]
    constructor
    · rw [show a r - ((1 - lam) * a r + lam * b r) = lam * (a r - b r) by ring, abs_mul, abs_of_nonneg h0]
    · rw [show (1 - lam) * a r + lam * b r - b r = (1 - lam) * (a r - b r) by ring, abs_mul,
        abs_of_nonneg (by linarith)]
  have hC := ctx.hCoupled (by omega : 1 < k + k + k) hk x fa fb fz (fun _ => lam)
    (fun _ => ⟨h0, h1⟩) hdist μ hμ_nn hμ_sum hμ_marg
    (MME.TensorObj.diagObj ctx.F k 2) (diagObj_ne_zero (by omega) (by omega))
  rw [← ctx.X.price_relabel hk (by omega) fz x _ (diagObj_ne_zero (by omega) (by omega)),
    pb_eval_diag _ (by omega)] at hC
  have hxz' : x ∘ fz = fun i => ctx.ray (idx i) ((1 - lam) * a i + lam * b i) := funext hxz
  rw [hxz'] at hC
  have hRHS : (∑ v : Fin k → Bool, μ v *
      (ctx.X.price (by omega : 1 < k + k + k) x).eval
        (relabelObj ctx.F (fun r => if v r then fb r else fa r) (MME.TensorObj.diagObj ctx.F k 2))) =
      ((1 - lam) * (ctx.X.price hk (fun i => ctx.ray (idx i) (a i))).scale +
        lam * (ctx.X.price hk (fun i => ctx.ray (idx i) (b i))).scale) * Real.log ((2 : ℕ) : ℝ) := by
    rw [Finset.sum_eq_add v0 v1 hv_ne (fun v _ h => by simp [μ, h.1, h.2])
      (fun h => absurd (Finset.mem_univ _) h) (fun h => absurd (Finset.mem_univ _) h)]
    simp only [μ, ↓reduceIte, hv_ne.symm, v0, v1, Bool.false_eq_true]
    rw [← ctx.X.price_relabel hk (by omega) fa x _ (diagObj_ne_zero (by omega) (by omega)),
      ← ctx.X.price_relabel hk (by omega) fb x _ (diagObj_ne_zero (by omega) (by omega)),
      pb_eval_diag _ (by omega), pb_eval_diag _ (by omega)]
    have hxa' : x ∘ fa = fun i => ctx.ray (idx i) (a i) := funext hxa
    have hxb' : x ∘ fb = fun i => ctx.ray (idx i) (b i) := funext hxb
    rw [hxa', hxb']; ring
  rw [hRHS] at hC
  exact le_of_mul_le_mul_right hC (Real.log_pos (by norm_num))


private lemma ray_scale_subadd (ctx : StarCtx) {k : ℕ} (hk : 1 < k) (idx : Fin k → Fin 4)
    (a b : Fin k → ℝ) (ha : ∀ i, 0 ≤ a i) (hb : ∀ i, 0 ≤ b i) :
    (ctx.X.price hk (fun i => ctx.ray (idx i) (a i + b i))).scale ≤
      (ctx.X.price hk (fun i => ctx.ray (idx i) (a i))).scale +
        (ctx.X.price hk (fun i => ctx.ray (idx i) (b i))).scale := by
  have hc := ray_scale_convex ctx hk idx a b ha hb (lam := 1 / 2) (by norm_num) (by norm_num)
  have hh := price_scale_homog ctx hk idx (fun i => (1 - 1 / 2) * a i + (1 / 2) * b i)
    (fun i => by linarith [ha i, hb i]) (lam := 2) (by norm_num)
  have heq : ∀ s, (2 : ℝ) * ((1 - 1 / 2) * a s + (1 / 2) * b s) = a s + b s := fun s => by ring
  simp_rw [heq] at hh; linarith

private lemma ray_scale_single_le (ctx : StarCtx) {k : ℕ} (hk : 1 < k) (idx : Fin k → Fin 4)
    (i₀ : Fin k) {c : ℝ} (hc : 0 ≤ c) :
    (ctx.X.price hk (fun i => ctx.ray (idx i) (if i = i₀ then c else 0))).scale ≤ c := by
  let f : Fin k → Fin 2 := fun i => if i = i₀ then 1 else 0
  have hcomp : (fun i => ctx.ray (idx i) (if i = i₀ then c else 0)) =
      (![ctx.O, ctx.ray (idx i₀) c] : Fin 2 → ctx.X.carrier) ∘ f := by
    funext i; dsimp only [f, Function.comp_apply]
    split_ifs with h
    · subst h; simp
    · simp [ctx.hray0]
  rw [hcomp]
  calc (ctx.X.price hk (![ctx.O, ctx.ray (idx i₀) c] ∘ f)).scale
      ≤ (ctx.X.price (by omega : 1 < 2) ![ctx.O, ctx.ray (idx i₀) c]).scale :=
        price_scale_le_of_comp ctx.X (by omega) hk f _
    _ = dist ctx.O (ctx.ray (idx i₀) c) := scale_two_points ctx.X _ _
    _ = c := ctx.hdistO _ _ hc

private lemma ray_scale_lip_coord (ctx : StarCtx) {k : ℕ} (hk : 1 < k) (idx : Fin k → Fin 4)
    (a : Fin k → ℝ) (ha : ∀ i, 0 ≤ a i) (i₀ : Fin k) {c : ℝ} (hc : 0 ≤ c) :
    (ctx.X.price hk (fun i => ctx.ray (idx i) (a i + if i = i₀ then c else 0))).scale ≤
      (ctx.X.price hk (fun i => ctx.ray (idx i) (a i))).scale + c := by
  calc _ ≤ (ctx.X.price hk (fun i => ctx.ray (idx i) (a i))).scale +
          (ctx.X.price hk (fun i => ctx.ray (idx i) (if i = i₀ then c else 0))).scale :=
        ray_scale_subadd ctx hk idx a (fun i => if i = i₀ then c else 0) ha (fun i => by split_ifs <;> linarith)
    _ ≤ (ctx.X.price hk (fun i => ctx.ray (idx i) (a i))).scale + c := by
        linarith [ray_scale_single_le ctx hk idx i₀ hc]

private lemma ray_scale_mono_coord (ctx : StarCtx) {k : ℕ} (hk : 2 < k) (idx : Fin k → Fin 4)
    (hidx : Function.Injective idx) (a : Fin k → ℝ) (ha : ∀ i, 0 < a i)
    (i₀ : Fin k) {b₀ : ℝ} (hab : a i₀ ≤ b₀) :
    (ctx.X.price (by omega : 1 < k) (fun i => ctx.ray (idx i) (a i))).scale ≤
      (ctx.X.price (by omega : 1 < k) (fun i => ctx.ray (idx i) (Function.update a i₀ b₀ i))).scale := by
  have hb0_pos : 0 < b₀ := lt_of_lt_of_le (ha i₀) hab
  -- First show replacing `i₀` by `0` (`O`) is `≤` replacing `i₀` by `b₀`.
  have hzero_le : (ctx.X.price (by omega : 1 < k)
      (fun i => ctx.ray (idx i) (Function.update a i₀ 0 i))).scale ≤
      (ctx.X.price (by omega : 1 < k)
      (fun i => ctx.ray (idx i) (Function.update a i₀ b₀ i))).scale := by
    have hcard : 2 ≤ (Finset.univ.erase i₀).card := by simp; omega
    obtain ⟨j₁, hj₁, j₂, hj₂, hjne⟩ := Finset.one_lt_card.mp (by omega : 1 < (Finset.univ.erase i₀).card)
    have hj₁_ne : j₁ ≠ i₀ := Finset.ne_of_mem_erase hj₁
    have hj₂_ne : j₂ ≠ i₀ := Finset.ne_of_mem_erase hj₂
    have haddO := scale_add_origin ctx (by omega : 1 < k) idx (Function.update a i₀ b₀)
      (fun i => by by_cases h : i = i₀; · subst h; simp [hb0_pos.le]
                   · rw [Function.update_of_ne h]; exact (ha i).le)
      j₁ j₂ (fun h => hjne (hidx h))
      (by simp [hj₁_ne, ha j₁]) (by simp [hj₂_ne, ha j₂])
    let f : Fin k → Fin (k + 1) := fun i => if i = i₀ then Fin.last k else i.castSucc
    have hcomp : (fun i => ctx.ray (idx i) (Function.update a i₀ 0 i)) =
        (Fin.snoc (fun s => ctx.ray (idx s) (Function.update a i₀ b₀ s)) ctx.O) ∘ f := by
      funext i; dsimp only [f, Function.comp_apply]
      by_cases h : i = i₀
      · subst h; simp [ctx.hray0]
      · simp [h]
    rw [hcomp, ← haddO]
    exact price_scale_le_of_comp ctx.X (by omega) (by omega) f _
  -- Now `a i₀ = (1 - t) * 0 + t * b₀` with `t = a i₀ / b₀ ∈ [0, 1]`.
  let t : ℝ := a i₀ / b₀
  have ht0 : 0 ≤ t := div_nonneg (ha i₀).le hb0_pos.le
  have ht1 : t ≤ 1 := (div_le_one hb0_pos).mpr hab
  have hconv := ray_scale_convex ctx (by omega : 1 < k) idx
    (Function.update a i₀ 0) (Function.update a i₀ b₀)
    (fun i => by by_cases h : i = i₀; · subst h; simp
                 · rw [Function.update_of_ne h]; exact (ha i).le)
    (fun i => by by_cases h : i = i₀; · subst h; simp [hb0_pos.le]
                 · rw [Function.update_of_ne h]; exact (ha i).le)
    ht0 ht1
  have hcomb : ∀ i, (1 - t) * Function.update a i₀ 0 i + t * Function.update a i₀ b₀ i = a i := by
    intro i
    by_cases h : i = i₀
    · subst h; simp [t, div_mul_cancel₀ _ hb0_pos.ne']
    · simp [h]; ring
  simp_rw [hcomb] at hconv
  nlinarith

private lemma ray_scale_mono (ctx : StarCtx) {k : ℕ} (hk : 2 < k) (idx : Fin k → Fin 4)
    (hidx : Function.Injective idx) {a b : Fin k → ℝ} (ha : ∀ i, 0 < a i) (hab : ∀ i, a i ≤ b i) :
    (ctx.X.price (by omega : 1 < k) (fun i => ctx.ray (idx i) (a i))).scale ≤
      (ctx.X.price (by omega : 1 < k) (fun i => ctx.ray (idx i) (b i))).scale := by
  -- Induct on prefix `m : ℕ` (`m ≤ k`) replacing first `m` coords of `a` by `b`.
  suffices h : ∀ m : ℕ, m ≤ k →
      (ctx.X.price (by omega : 1 < k) (fun i => ctx.ray (idx i) (a i))).scale ≤
      (ctx.X.price (by omega : 1 < k) (fun i => ctx.ray (idx i) (if i.1 < m then b i else a i))).scale by
    have := h k (le_refl k)
    simpa [Fin.is_lt] using this
  intro m hm
  induction m with
  | zero => simp
  | succ m ih =>
    have hprev := ih (by omega)
    let u : Fin k → ℝ := fun i => if i.1 < m then b i else a i
    have hu : ∀ i, 0 < u i := fun i => by
      dsimp only [u]; split_ifs; exact lt_of_lt_of_le (ha i) (hab i); exact ha i
    let i₀ : Fin k := ⟨m, hm⟩
    have hstep := ray_scale_mono_coord ctx hk idx hidx u hu i₀ (b₀ := b i₀)
      (by dsimp only [u, i₀]; rw [if_neg (Nat.lt_irrefl m)]; exact hab ⟨m, hm⟩)
    have hupd : Function.update u i₀ (b i₀) = fun i => if i.1 < m + 1 then b i else a i := by
      funext i; dsimp only [u, i₀]
      by_cases h : i = ⟨m, hm⟩
      · subst h; simp
      · rw [Function.update_of_ne h]
        have hne : i.1 ≠ m := fun heq => h (Fin.ext heq)
        by_cases hlt : i.1 < m
        · rw [if_pos hlt, if_pos (by omega)]
        · rw [if_neg hlt, if_neg (by omega)]
    rw [hupd] at hstep
    exact hprev.trans hstep


private lemma ray_scale_sub_le (ctx : StarCtx) {k : ℕ} (hk : 2 < k) (idx : Fin k → Fin 4)
    (hidx : Function.Injective idx) {a b : Fin k → ℝ} (ha : ∀ i, 0 < a i) (hb : ∀ i, 0 < b i) :
    |(ctx.X.price (by omega : 1 < k) (fun i => ctx.ray (idx i) (b i))).scale -
     (ctx.X.price (by omega : 1 < k) (fun i => ctx.ray (idx i) (a i))).scale| ≤
      ∑ i : Fin k, |b i - a i| := by
  have h1 : ∀ (u v : Fin k → ℝ), (∀ i, 0 < u i) → (∀ i, 0 < v i) →
      (ctx.X.price (by omega : 1 < k) (fun i => ctx.ray (idx i) (v i))).scale -
      (ctx.X.price (by omega : 1 < k) (fun i => ctx.ray (idx i) (u i))).scale ≤
      ∑ i : Fin k, |v i - u i| := by
    intro u v hu hv
    have hv_le : ∀ i, v i ≤ u i + |v i - u i| := fun i => by linarith [le_abs_self (v i - u i)]
    have hm := ray_scale_mono ctx hk idx hidx hv hv_le
    have hsub := ray_scale_subadd ctx (by omega : 1 < k) idx u (fun i => |v i - u i|)
      (fun i => (hu i).le) (fun i => abs_nonneg _)
    -- Bound scale of `|v i - u i|` by sum of single coords
    have hsum_single : ∀ (w : Fin k → ℝ), (∀ i, 0 ≤ w i) →
        (ctx.X.price (by omega : 1 < k) (fun i => ctx.ray (idx i) (w i))).scale ≤ ∑ i : Fin k, w i := by
      intro w hw
      suffices h : ∀ m : ℕ, m ≤ k →
          (ctx.X.price (by omega : 1 < k) (fun i => ctx.ray (idx i) (if i.1 < m then w i else 0))).scale ≤
          ∑ i : Fin k, if i.1 < m then w i else 0 by
        simpa [Fin.is_lt] using h k (le_refl k)
      intro m hm'
      induction m with
      | zero =>
        have h0 : (fun i : Fin k => ctx.ray (idx i) (if i.1 < 0 then w i else 0)) =
            (fun i => ctx.ray (idx i) (if i = ⟨0, by omega⟩ then (0 : ℝ) else 0)) := by
          funext i; simp
        rw [h0]
        simpa using ray_scale_single_le ctx (by omega : 1 < k) idx ⟨0, by omega⟩ (le_refl 0)
      | succ m ih =>
        let i₀ : Fin k := ⟨m, hm'⟩
        have hadd : ∀ i : Fin k, (if i.1 < m + 1 then w i else 0) =
            (if i.1 < m then w i else 0) + (if i = i₀ then w i₀ else 0) := by
          intro i; dsimp only [i₀]
          by_cases h1' : i.1 < m
          · have hne : i ≠ ⟨m, hm'⟩ := fun h => by subst h; dsimp only [Fin.val_mk] at h1'; omega
            simp [h1', show i.1 < m + 1 by omega, hne]
          · by_cases h2' : i = ⟨m, hm'⟩
            · subst h2'; simp
            · have hnot : ¬ i.1 < m + 1 := by
                intro hlt; apply h2'; apply Fin.ext; change i.1 = m; omega
              simp [h1', h2', hnot]
        simp_rw [hadd]
        have hlip := ray_scale_lip_coord ctx (by omega : 1 < k) idx
          (fun i => if i.1 < m then w i else 0) (fun i => by split_ifs; exact hw i; exact le_refl 0)
          i₀ (hw i₀)
        have hsum_eq : (∑ i : Fin k, ((if i.1 < m then w i else 0) + if i = i₀ then w i₀ else 0)) =
            (∑ i : Fin k, if i.1 < m then w i else 0) + w i₀ := by
          rw [Finset.sum_add_distrib, Finset.sum_ite_eq' Finset.univ i₀ (fun _ => w i₀),
            if_pos (Finset.mem_univ _)]
        rw [hsum_eq]; linarith [ih (by omega)]
    linarith [hsum_single (fun i => |v i - u i|) (fun i => abs_nonneg _)]
  rw [abs_le]
  constructor
  · have := h1 b a hb ha
    have hsym : (∑ i : Fin k, |a i - b i|) = ∑ i : Fin k, |b i - a i| :=
      Finset.sum_congr rfl fun i _ => abs_sub_comm (a i) (b i)
    linarith
  · exact h1 a b ha hb


private lemma relabelObj_coordTensor_perm_iso {K : Type} [Field K] {d : ℕ}
    (σ : Equiv.Perm (Fin d)) (n : Fin d → ℕ) (c : (∀ s : Fin d, Fin (n s)) → K) :
    MME.TensorObj.Isomorphic
      (relabelObj K σ (coordTensor K n c))
      (coordTensor K (n ∘ σ.symm) (fun idx => c (fun s => finCongr (by simp) (idx (σ s))))) := by
  let e (t : Fin d) :
      PiTensorProduct K (fun i : { a : Fin d // σ a = t } => Fin (n i.1) → K) ≃ₗ[K]
        (Fin (n (σ.symm t)) → K) :=
    have : Unique { a : Fin d // σ a = t } :=
      { default := ⟨σ.symm t, σ.apply_symm_apply t⟩
        uniq := fun ⟨a, ha⟩ => Subtype.ext (by dsimp only; rw [← σ.symm_apply_apply a, ha]) }
    PiTensorProduct.subsingletonEquiv (⟨σ.symm t, σ.apply_symm_apply t⟩ : { a : Fin d // σ a = t })
  refine iso_of_linearEquivs (X := relabelObj K σ (coordTensor K n c))
    (Y := coordTensor K (n ∘ σ.symm) (fun idx => c (fun s => finCongr (by simp) (idx (σ s))))) e ?_
  let L := PiTensorProduct.lift (relabelMultilinear K σ (coordTensor K n c))
  have hcomp : ∀ v : ∀ s : Fin d, (coordTensor K n c).V s,
      PiTensorProduct.map (fun t => (e t).toLinearMap) (L (tprod K v)) =
      tprod K (s := finSpace K (n ∘ σ.symm)) (fun t => v (σ.symm t)) := by
    intro v
    have hl : L (tprod K v) = relabelMultilinear K σ (coordTensor K n c) v := PiTensorProduct.lift.tprod v
    erw [hl]
    change PiTensorProduct.map (fun t => (e t).toLinearMap)
        (tprod K fun t : Fin d => tprod K (fun i : { a : Fin d // σ a = t } => v i.1)) = _
    rw [PiTensorProduct.map_tprod]
    congr 1; funext t
    let : Unique { a : Fin d // σ a = t } :=
      { default := ⟨σ.symm t, σ.apply_symm_apply t⟩
        uniq := fun ⟨a, ha⟩ => Subtype.ext (by dsimp only; rw [← σ.symm_apply_apply a, ha]) }
    exact PiTensorProduct.subsingletonEquiv_apply_tprod _ _
  have hsumL : L (coordTensor K n c).t =
      ∑ j : ∀ s : Fin d, Fin (n s), c j • L (tprod K (s := (coordTensor K n c).V)
        (fun s => (Pi.single (j s) (1 : K) : Fin (n s) → K))) := by
    show L (∑ j : ∀ s : Fin d, Fin (n s), c j • tprod K (s := (coordTensor K n c).V)
        (fun s => (Pi.single (j s) (1 : K) : Fin (n s) → K))) = _
    rw [map_sum]; exact Finset.sum_congr rfl fun j _ => map_smul L _ _
  change PiTensorProduct.map (fun t => (e t).toLinearMap) (L (coordTensor K n c).t) =
    ∑ idx : ∀ t : Fin d, Fin (n (σ.symm t)),
      c (fun s => finCongr (by simp) (idx (σ s))) •
        tprod K (s := finSpace K (n ∘ σ.symm)) (fun t => Pi.single (idx t) (1 : K))
  erw [hsumL, map_sum]
  have hsum2 : (∑ j : ∀ s : Fin d, Fin (n s),
      PiTensorProduct.map (fun t => (e t).toLinearMap) (c j • L (tprod K (s := (coordTensor K n c).V)
        (fun s => (Pi.single (j s) (1 : K) : Fin (n s) → K))))) =
      ∑ j : ∀ s : Fin d, Fin (n s),
        c j • tprod K (s := finSpace K (n ∘ σ.symm))
          (fun t => (Pi.single (j (σ.symm t)) (1 : K) : Fin (n (σ.symm t)) → K)) := by
    refine Finset.sum_congr rfl fun j _ => ?_
    erw [map_smul]; congr 1; exact hcomp _
  rw [hsum2]
  let eqIdx : (∀ s : Fin d, Fin (n s)) ≃ (∀ t : Fin d, Fin (n (σ.symm t))) :=
    { toFun := fun j t => j (σ.symm t)
      invFun := fun idx s => finCongr (by simp) (idx (σ s))
      left_inv := fun j => funext fun s => Fin.ext (by
        dsimp only [finCongr_apply, Fin.val_cast]
        exact congrArg (fun u => (j u).1) (σ.symm_apply_apply s))
      right_inv := fun idx => funext fun t => Fin.ext (by
        dsimp only [finCongr_apply, Fin.val_cast]
        exact congrArg (fun u => (idx u).1) (σ.apply_symm_apply t)) }
  rw [← Equiv.sum_comp eqIdx.symm]
  refine Finset.sum_congr rfl fun idx _ => ?_
  dsimp only [eqIdx]
  congr 1
  congr 1; funext t
  congr 1
  exact Fin.ext (by
    change (idx (σ (σ.symm t))).1 = (idx t).1
    exact congrArg (fun u => (idx u).1) (σ.apply_symm_apply t))


private lemma log_linear_max {B c t : ℝ} (hB : 0 < B) (hc : 0 < c) (ht : 0 < t) :
    B * Real.log t - c * t ≤ B * Real.log (B / c) - B := by
  have h1 : Real.log (t / (B / c)) ≤ t / (B / c) - 1 :=
    Real.log_le_sub_one_of_pos (div_pos ht (div_pos hB hc))
  have h2 : Real.log (t / (B / c)) = Real.log t - Real.log (B / c) :=
    Real.log_div ht.ne' (div_pos hB hc).ne'
  rw [h2] at h1
  have h3 := mul_le_mul_of_nonneg_left h1 hB.le
  have h4 : B * (t / (B / c) - 1) = c * t - B := by field_simp [hB.ne', hc.ne']
  linarith

/-! ## Section 3: Lemma 4.4(1) — `ftypeTensor`, `Q_A`, `M_m^{hom}`, Freudenthal & Grid cuts, radial contraction -/

private lemma kron_restrict_mono {K : Type} [Field K] {d : ℕ}
    {X X' Y Y' : MME.TensorObj K d}
    (hX : MME.TensorObj.Restrict X X') (hY : MME.TensorObj.Restrict Y Y') :
    MME.TensorObj.Restrict (MME.TensorObj.kron X Y) (MME.TensorObj.kron X' Y') := by
  let := X.acg; let := X.mod; let := X'.acg; let := X'.mod
  let := Y.acg; let := Y.mod; let := Y'.acg; let := Y'.mod
  obtain ⟨f, hf⟩ := hX
  obtain ⟨g, hg⟩ := hY
  refine ⟨fun i => TensorProduct.map (f i) (g i), ?_⟩
  have hkey : ∀ (tx : PiTensorProduct K X'.V) (ty : PiTensorProduct K Y'.V),
      PiTensorProduct.map (fun i => TensorProduct.map (f i) (g i)) (MME.interchange tx ty) =
        MME.interchange (PiTensorProduct.map f tx) (PiTensorProduct.map g ty) := by
    intro tx ty
    induction tx using PiTensorProduct.induction_on with
    | smul_tprod r v =>
      induction ty using PiTensorProduct.induction_on with
      | smul_tprod s w =>
        simp only [map_smul, LinearMap.smul_apply, interchange_tprod_gen, PiTensorProduct.map_tprod]
        simp_rw [TensorProduct.map_tmul]
      | add y1 y2 ih1 ih2 =>
        simp only [map_add, ih1, ih2]
    | add x1 x2 ih1 ih2 =>
      simp only [map_add, LinearMap.add_apply, ih1, ih2]
  change PiTensorProduct.map (fun i => TensorProduct.map (f i) (g i)) (MME.interchange X'.t Y'.t) =
    MME.interchange X.t Y.t
  rw [hkey, hf, hg]

private lemma kron_iso_congr {K : Type} [Field K] {d : ℕ}
    {X X' Y Y' : MME.TensorObj K d}
    (hX : MME.TensorObj.Isomorphic X X') (hY : MME.TensorObj.Isomorphic Y Y') :
    MME.TensorObj.Isomorphic (MME.TensorObj.kron X Y) (MME.TensorObj.kron X' Y') :=
  ⟨kron_restrict_mono hX.1 hY.1, kron_restrict_mono hX.2 hY.2⟩

private lemma oneObj_iso_diagObj1 {K : Type} [Field K] {d : ℕ} (_hd : 0 < d) :
    MME.TensorObj.Isomorphic (MME.TensorObj.oneObj (K := K) (d := d))
      (MME.TensorObj.diagObj K d 1) := by
  let e (_ : Fin d) : K ≃ₗ[K] (Fin 1 → K) :=
    { toFun := fun a _ => a
      invFun := fun v => v 0
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl
      left_inv := fun _ => rfl
      right_inv := fun v => funext fun i => by rw [Fin.eq_zero i] }
  refine iso_of_linearEquivs (X := MME.TensorObj.oneObj) (Y := MME.TensorObj.diagObj K d 1) e ?_
  change PiTensorProduct.map (fun s => (e s).toLinearMap) (tprod K fun _ : Fin d => (1 : K)) =
    ∑ j : Fin 1, tprod K (s := fun _ : Fin d => Fin 1 → K) (fun _ => Pi.single j (1 : K))
  rw [PiTensorProduct.map_tprod, Finset.univ_unique, Finset.sum_singleton]
  congr 1; funext s; ext i; rw [Fin.eq_zero i]; simp [e]

private def ftypeTensor (K : Type) [Field K] {d : ℕ}
    (I : Fin d → Type) [∀ s, Fintype (I s)] [∀ s, DecidableEq (I s)]
    (c : (∀ s : Fin d, I s) → K) : MME.TensorObj K d :=
  coordTensor K (fun s => Fintype.card (I s))
    (fun idx => c (fun s => (Fintype.equivFin (I s)).symm (idx s)))

private lemma ftypeTensor_ne_zero_iff {K : Type} [Field K] {d : ℕ}
    (I : Fin d → Type) [∀ s, Fintype (I s)] [∀ s, DecidableEq (I s)]
    (c : (∀ s : Fin d, I s) → K) :
    (ftypeTensor K I c).t ≠ 0 ↔ ∃ x : ∀ s : Fin d, I s, c x ≠ 0 := by
  unfold ftypeTensor
  rw [coordTensor_t_ne_zero_iff]
  constructor
  · rintro ⟨idx, h⟩; exact ⟨fun s => (Fintype.equivFin (I s)).symm (idx s), h⟩
  · rintro ⟨x, h⟩; refine ⟨fun s => Fintype.equivFin (I s) (x s), ?_⟩
    simpa [Equiv.symm_apply_apply] using h

private lemma ftypeTensor_restrict_iff {K : Type} [Field K] {d : ℕ}
    {I₁ I₂ : Fin d → Type} [∀ s, Fintype (I₁ s)] [∀ s, DecidableEq (I₁ s)]
    [∀ s, Fintype (I₂ s)] [∀ s, DecidableEq (I₂ s)]
    (c₁ : (∀ s : Fin d, I₁ s) → K) (c₂ : (∀ s : Fin d, I₂ s) → K) :
    MME.TensorObj.Restrict (ftypeTensor K I₁ c₁) (ftypeTensor K I₂ c₂) ↔
      ∃ M : ∀ s : Fin d, I₁ s → I₂ s → K,
        ∀ x₁ : ∀ s : Fin d, I₁ s,
          c₁ x₁ = ∑ x₂ : ∀ s : Fin d, I₂ s, c₂ x₂ * ∏ s : Fin d, M s (x₁ s) (x₂ s) := by
  unfold ftypeTensor
  rw [coordTensor_restrict_iff]
  let eq1 : (∀ s : Fin d, Fin (Fintype.card (I₁ s))) ≃ (∀ s : Fin d, I₁ s) :=
    Equiv.piCongrRight fun s => (Fintype.equivFin (I₁ s)).symm
  let eq2 : (∀ s : Fin d, Fin (Fintype.card (I₂ s))) ≃ (∀ s : Fin d, I₂ s) :=
    Equiv.piCongrRight fun s => (Fintype.equivFin (I₂ s)).symm
  constructor
  · rintro ⟨M, hM⟩
    refine ⟨fun s a b => M s (Fintype.equivFin (I₁ s) a) (Fintype.equivFin (I₂ s) b), fun x₁ => ?_⟩
    have h := hM (eq1.symm x₁)
    rw [← Equiv.sum_comp eq2.symm] at h
    simpa [eq1, eq2, Equiv.piCongrRight_apply] using h
  · rintro ⟨M, hM⟩
    refine ⟨fun s i j => M s ((Fintype.equivFin (I₁ s)).symm i) ((Fintype.equivFin (I₂ s)).symm j), fun idx₁ => ?_⟩
    have h := hM (eq1 idx₁)
    rw [← Equiv.sum_comp eq2] at h
    exact h

private lemma ftypeTensor_iso_of_equiv {K : Type} [Field K] {d : ℕ}
    {I₁ I₂ : Fin d → Type} [∀ s, Fintype (I₁ s)] [∀ s, DecidableEq (I₁ s)]
    [∀ s, Fintype (I₂ s)] [∀ s, DecidableEq (I₂ s)]
    (e : ∀ s : Fin d, I₁ s ≃ I₂ s)
    (c₁ : (∀ s : Fin d, I₁ s) → K) (c₂ : (∀ s : Fin d, I₂ s) → K)
    (h : ∀ x₁, c₁ x₁ = c₂ (fun s => e s (x₁ s))) :
    MME.TensorObj.Isomorphic (ftypeTensor K I₁ c₁) (ftypeTensor K I₂ c₂) := by
  constructor
  · rw [ftypeTensor_restrict_iff]
    refine ⟨fun s a b => if e s a = b then 1 else 0, fun x₁ => ?_⟩
    rw [Finset.sum_eq_single (fun s => e s (x₁ s))]
    · simp [h x₁]
    · intro x₂ _ hne
      have hex : ∃ s, e s (x₁ s) ≠ x₂ s := by
        by_contra hall; push Not at hall; exact hne (funext fun s => (hall s).symm)
      obtain ⟨s₀, hs₀⟩ := hex
      rw [Finset.prod_eq_zero (Finset.mem_univ s₀) (if_neg hs₀), mul_zero]
    · intro hmem; exact absurd (Finset.mem_univ _) hmem
  · rw [ftypeTensor_restrict_iff]
    refine ⟨fun s b a => if (e s).symm b = a then 1 else 0, fun x₂ => ?_⟩
    rw [Finset.sum_eq_single (fun s => (e s).symm (x₂ s))]
    · simp [h, Equiv.apply_symm_apply]
    · intro x₁ _ hne
      have hex : ∃ s, (e s).symm (x₂ s) ≠ x₁ s := by
        by_contra hall; push Not at hall; exact hne (funext fun s => (hall s).symm)
      obtain ⟨s₀, hs₀⟩ := hex
      rw [Finset.prod_eq_zero (Finset.mem_univ s₀) (if_neg hs₀), mul_zero]
    · intro hmem; exact absurd (Finset.mem_univ _) hmem

private lemma ftypeTensor_kron_iso {K : Type} [Field K] {d : ℕ}
    {I₁ I₂ : Fin d → Type} [∀ s, Fintype (I₁ s)] [∀ s, DecidableEq (I₁ s)]
    [∀ s, Fintype (I₂ s)] [∀ s, DecidableEq (I₂ s)]
    (c₁ : (∀ s : Fin d, I₁ s) → K) (c₂ : (∀ s : Fin d, I₂ s) → K) :
    MME.TensorObj.Isomorphic
      (MME.TensorObj.kron (ftypeTensor K I₁ c₁) (ftypeTensor K I₂ c₂))
      (ftypeTensor K (fun s => I₁ s × I₂ s) (fun x => c₁ (fun s => (x s).1) * c₂ (fun s => (x s).2))) := by
  unfold ftypeTensor
  refine (coordTensor_kron_iso _ _).trans ?_
  let e (s : Fin d) : Fin (Fintype.card (I₁ s) * Fintype.card (I₂ s)) ≃ Fin (Fintype.card (I₁ s × I₂ s)) :=
    (finProdFinEquiv.symm.trans ((Fintype.equivFin (I₁ s)).symm.prodCongr (Fintype.equivFin (I₂ s)).symm)).trans
      (Fintype.equivFin (I₁ s × I₂ s))
  refine coordTensor_iso_of_equiv e _ _ fun idx => ?_
  simp [e]

private lemma ftypeTensor_kronPow_iso {K : Type} [Field K] {d : ℕ} (hd : 0 < d)
    {I : Fin d → Type} [∀ s, Fintype (I s)] [∀ s, DecidableEq (I s)]
    (c : (∀ s : Fin d, I s) → K) (q : ℕ) :
    MME.TensorObj.Isomorphic
      (kronPow (ftypeTensor K I c) q)
      (ftypeTensor K (fun s => Fin q → I s) (fun x => ∏ a : Fin q, c (fun s => x s a))) := by
  induction q with
  | zero =>
    refine (oneObj_iso_diagObj1 hd).trans ?_
    rw [diagObj_eq_coordTensor hd 1]
    have hdiag : MME.TensorObj.Isomorphic
        (coordTensor K (fun _ : Fin d => 1) (fun idx => if ∀ s : Fin d, idx s = idx ⟨0, hd⟩ then (1 : K) else 0))
        (ftypeTensor K (fun _ : Fin d => Fin 1) (fun _ => (1 : K))) := by
      unfold ftypeTensor
      refine coordTensor_iso_of_equiv (fun s => Fintype.equivFin (Fin 1)) _ _ fun idx => ?_
      rw [if_pos fun s => Fin.ext (by omega)]
    refine hdiag.trans ?_
    let e (s : Fin d) : Fin 1 ≃ (Fin 0 → I s) :=
      { toFun := fun _ a => Fin.elim0 a
        invFun := fun _ => 0
        left_inv := fun i => by rw [Fin.eq_zero i]
        right_inv := fun f => funext fun a => Fin.elim0 a }
    exact ftypeTensor_iso_of_equiv e _ _ fun _ => by simp
  | succ q ih =>
    change MME.TensorObj.Isomorphic (MME.TensorObj.kron (kronPow (ftypeTensor K I c) q) (ftypeTensor K I c)) _
    refine (kron_iso_congr ih (MME.TensorObj.Isomorphic.refl _)).trans ?_
    refine (ftypeTensor_kron_iso _ _).trans ?_
    let e (s : Fin d) : (Fin q → I s) × I s ≃ (Fin (q + 1) → I s) :=
      { toFun := fun p => Fin.snoc p.1 p.2
        invFun := fun f => (Fin.init f, f (Fin.last q))
        left_inv := fun ⟨g, x⟩ => Prod.ext (by ext a; simp [Fin.init]) (by simp)
        right_inv := fun f => Fin.snoc_init_self f }
    refine ftypeTensor_iso_of_equiv e _ _ fun x => ?_
    rw [Fin.prod_univ_castSucc]
    congr 1
    · refine Finset.prod_congr rfl fun a _ => ?_
      congr 1; funext s; simp [e]
    · congr 1; funext s; simp [e]

private lemma ftypeTensor_poly_degen {K : Type} [Field K] [Infinite K] {d : ℕ} {hd : 1 < d}
    (P : Price K d hd)
    {I : Fin d → Type} [∀ s, Fintype (I s)] [∀ s, DecidableEq (I s)]
    (c : (∀ s : Fin d, I s) → Polynomial K) (X : MME.TensorObj K d) (hX : X.t ≠ 0)
    (h0 : ∃ x : ∀ s : Fin d, I s, (c x).eval 0 ≠ 0)
    (hε : ∀ ε : K, ε ≠ 0 →
      MME.TensorObj.Restrict (ftypeTensor K I (fun x => (c x).eval ε)) X) :
    P.eval (ftypeTensor K I (fun x => (c x).eval 0)) ≤ P.eval X := by
  unfold ftypeTensor at hε ⊢
  refine pb_poly_degen P (fun s => Fintype.card (I s))
    (fun idx => c (fun s => (Fintype.equivFin (I s)).symm (idx s))) X hX ?_ hε
  rw [coordTensor_t_ne_zero_iff]
  obtain ⟨x, hx⟩ := h0
  exact ⟨fun s => Fintype.equivFin (I s) (x s), by simpa [Equiv.symm_apply_apply] using hx⟩

private lemma diagObj_iso_ftypeTensor {K : Type} [Field K] {d : ℕ} (hd : 0 < d) (q : ℕ) :
    MME.TensorObj.Isomorphic (MME.TensorObj.diagObj K d q)
      (ftypeTensor K (fun _ : Fin d => Fin q)
        (fun x => if ∀ s : Fin d, x s = x ⟨0, hd⟩ then 1 else 0)) := by
  rw [diagObj_eq_coordTensor hd q]
  unfold ftypeTensor
  refine coordTensor_iso_of_equiv (fun _ => Fintype.equivFin (Fin q)) _ _ fun idx => ?_
  simp only [Equiv.symm_apply_apply]

private lemma polyMulKObj_last_iso_ftypeTensor {K : Type} [Field K] {n : ℕ} (hn : 0 < n)
    (L : Fin n → ℕ) (hL : ∀ i : Fin n, 0 < L i) :
    let Lext : Fin (n + 1) → ℕ := fun s => if h : s.1 < n then L ⟨s.1, h⟩ else 1
    let Ldim : Fin (n + 1) → ℕ := fun s => if h : s.1 < n then L ⟨s.1, h⟩ else ∑ i : Fin n, L i
    MME.TensorObj.Isomorphic (polyMulKObj K (Fin.last n) Lext)
      (ftypeTensor K (fun s => Fin (Ldim s))
        (fun x => if (x (Fin.last n)).1 = ∑ i : Fin n, (x i.castSucc).1 then 1 else 0)) := by
  intro Lext Ldim
  have hLext : ∀ j : Fin (n + 1), j ≠ Fin.last n → 0 < Lext j := fun j hj => by
    have hlt : j.1 < n := lt_of_le_of_ne (Nat.le_of_lt_succ j.2) (fun h => hj (Fin.ext h))
    simp only [Lext, dif_pos hlt]; exact hL ⟨j.1, hlt⟩
  rw [polyMulKObj_eq_coordTensor (by omega) (Fin.last n) Lext hLext]
  unfold ftypeTensor
  have hsumL : ∑ j ∈ Finset.univ.erase (Fin.last n), Lext j = ∑ i : Fin n, L i := by
    refine Finset.sum_bij (fun j hj => (⟨j.1, lt_of_le_of_ne (Nat.le_of_lt_succ j.2)
      (fun h => (Finset.mem_erase.mp hj).1 (Fin.ext h))⟩ : Fin n)) (fun _ _ => Finset.mem_univ _)
      (fun a _ b _ h => Fin.ext (congrArg (Fin.val : Fin n → ℕ) h))
      (fun i _ => ⟨i.castSucc, Finset.mem_erase.mpr ⟨Fin.castSucc_ne_last i, Finset.mem_univ _⟩,
        by apply Fin.ext; rfl⟩)
      (fun j hj => by
        have hlt : j.1 < n := lt_of_le_of_ne (Nat.le_of_lt_succ j.2)
          (fun h => (Finset.mem_erase.mp hj).1 (Fin.ext h))
        simp [Lext, hlt])
  have hdim : ∀ s : Fin (n + 1),
      (if s = Fin.last n then ∑ j ∈ Finset.univ.erase (Fin.last n), Lext j else Lext s) = Ldim s := by
    intro s; dsimp only [Lext, Ldim]
    by_cases hs : s = Fin.last n
    · subst hs; simp only [↓reduceIte, Fin.val_last, lt_irrefl, ↓reduceDIte]; exact hsumL
    · have hlt : s.1 < n := lt_of_le_of_ne (Nat.le_of_lt_succ s.2) (fun h => hs (Fin.ext h))
      simp [hs, hlt]
  refine coordTensor_iso_of_equiv (fun s => (finCongr (hdim s)).trans (Fintype.equivFin (Fin (Ldim s)))) _ _ fun idx => ?_
  have hsum_idx : (∑ j ∈ Finset.univ.erase (Fin.last n), (idx j).1) =
      ∑ i : Fin n, ((Fintype.equivFin (Fin (Ldim i.castSucc))).symm
        (((finCongr (hdim i.castSucc)).trans (Fintype.equivFin (Fin (Ldim i.castSucc)))) (idx i.castSucc))).1 := by
    refine Finset.sum_bij (fun j hj => (⟨j.1, lt_of_le_of_ne (Nat.le_of_lt_succ j.2)
      (fun h => (Finset.mem_erase.mp hj).1 (Fin.ext h))⟩ : Fin n)) (fun _ _ => Finset.mem_univ _)
      (fun a _ b _ h => Fin.ext (congrArg (Fin.val : Fin n → ℕ) h))
      (fun i _ => ⟨i.castSucc, Finset.mem_erase.mpr ⟨Fin.castSucc_ne_last i, Finset.mem_univ _⟩,
        by apply Fin.ext; rfl⟩)
      (fun j hj => by
        have hlt : j.1 < n := lt_of_le_of_ne (Nat.le_of_lt_succ j.2)
          (fun h => (Finset.mem_erase.mp hj).1 (Fin.ext h))
        have hcast : (⟨j.1, hlt⟩ : Fin n).castSucc = j := Fin.ext rfl
        simp [hcast])
  refine if_congr ?_ rfl rfl
  rw [hsum_idx]; simp

/-! ### `qProfile` (`Q_A(ℓ)`) and basic properties -/

private def qProfile {K : Type} [Field K] [Infinite K] {n : ℕ} (hn : 0 < n)
    (P : Price K (n + 1) (by omega)) (ℓ : Fin n → ℝ) : ℝ :=
  P.scale + sSup { y : ℝ | ∃ t : Fin (n + 1) → ℝ, (∀ j, 0 < t j) ∧
    y = polyProfile P (Fin.last n) t - ∑ i : Fin n, ℓ i * t i.castSucc }

private lemma qProfile_set_nonempty {K : Type} [Field K] [Infinite K] {n : ℕ} (hn : 0 < n)
    (P : Price K (n + 1) (by omega)) (ℓ : Fin n → ℝ) :
    { y : ℝ | ∃ t : Fin (n + 1) → ℝ, (∀ j, 0 < t j) ∧
      y = polyProfile P (Fin.last n) t - ∑ i : Fin n, ℓ i * t i.castSucc }.Nonempty :=
  ⟨_, fun _ => 1, fun _ => zero_lt_one, rfl⟩

private lemma qProfile_set_bddAbove {K : Type} [Field K] [Infinite K] {n : ℕ} (hn : 0 < n)
    (P : Price K (n + 1) (by omega)) (hD : 0 < P.scale)
    {ℓ : Fin n → ℝ} (hℓ : ∀ i, 0 < ℓ i) :
    BddAbove { y : ℝ | ∃ t : Fin (n + 1) → ℝ, (∀ j, 0 < t j) ∧
      y = polyProfile P (Fin.last n) t - ∑ i : Fin n, ℓ i * t i.castSucc } := by
  have : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
  let ℓmin : ℝ := Finset.univ.inf' Finset.univ_nonempty ℓ
  have hℓmin : 0 < ℓmin := by
    obtain ⟨i₀, _, hi₀⟩ := Finset.exists_mem_eq_inf' Finset.univ_nonempty ℓ
    dsimp only [ℓmin]; rw [hi₀]; exact hℓ i₀
  refine ⟨P.scale * Real.log (P.scale / ℓmin) - P.scale, ?_⟩
  rintro y ⟨t, ht, rfl⟩
  have hsum_er : ∑ j ∈ Finset.univ.erase (Fin.last n), t j = ∑ i : Fin n, t i.castSucc := by
    refine Finset.sum_bij (fun j hj => (⟨j.1, lt_of_le_of_ne (Nat.le_of_lt_succ j.2)
      (fun h => (Finset.mem_erase.mp hj).1 (Fin.ext h))⟩ : Fin n)) (fun _ _ => Finset.mem_univ _)
      (fun a _ b _ h => Fin.ext (congrArg (Fin.val : Fin n → ℕ) h))
      (fun i _ => ⟨i.castSucc, Finset.mem_erase.mpr ⟨Fin.castSucc_ne_last i, Finset.mem_univ _⟩,
        by apply Fin.ext; rfl⟩)
      (fun j hj => by
        have hlt : j.1 < n := lt_of_le_of_ne (Nat.le_of_lt_succ j.2)
          (fun h => (Finset.mem_erase.mp hj).1 (Fin.ext h))
        exact congrArg t (Fin.ext rfl))
  have hP := polyProfile_le_scale_log_sum P (Fin.last n) (fun j _ => ht j)
  rw [hsum_er] at hP
  set S : ℝ := ∑ i : Fin n, t i.castSucc
  have hS : 0 < S := Finset.sum_pos (fun i _ => ht i.castSucc) Finset.univ_nonempty
  have hlin : ℓmin * S ≤ ∑ i : Fin n, ℓ i * t i.castSucc := by
    rw [Finset.mul_sum]
    exact Finset.sum_le_sum fun i _ =>
      mul_le_mul_of_nonneg_right (Finset.inf'_le ℓ (Finset.mem_univ i)) (ht i.castSucc).le
  linarith [log_linear_max hD hℓmin hS]

private lemma le_qProfile {K : Type} [Field K] [Infinite K] {n : ℕ} (hn : 0 < n)
    (P : Price K (n + 1) (by omega)) (hD : 0 < P.scale)
    {ℓ : Fin n → ℝ} (hℓ : ∀ i, 0 < ℓ i) (t : Fin (n + 1) → ℝ) (ht : ∀ j, 0 < t j) :
    P.scale + polyProfile P (Fin.last n) t - ∑ i : Fin n, ℓ i * t i.castSucc ≤ qProfile hn P ℓ := by
  unfold qProfile
  have hle := le_csSup (qProfile_set_bddAbove hn P hD hℓ) ⟨t, ht, rfl⟩
  linarith

private lemma qProfile_le {K : Type} [Field K] [Infinite K] {n : ℕ} (hn : 0 < n)
    (P : Price K (n + 1) (by omega)) (ℓ : Fin n → ℝ) (C : ℝ)
    (hC : ∀ t : Fin (n + 1) → ℝ, (∀ j, 0 < t j) →
      P.scale + polyProfile P (Fin.last n) t - ∑ i : Fin n, ℓ i * t i.castSucc ≤ C) :
    qProfile hn P ℓ ≤ C := by
  unfold qProfile
  have hle : sSup { y : ℝ | ∃ t : Fin (n + 1) → ℝ, (∀ j, 0 < t j) ∧
      y = polyProfile P (Fin.last n) t - ∑ i : Fin n, ℓ i * t i.castSucc } ≤ C - P.scale := by
    refine csSup_le (qProfile_set_nonempty hn P ℓ) ?_
    rintro y ⟨t, ht, rfl⟩; linarith [hC t ht]
  linarith

private lemma qProfile_anti {K : Type} [Field K] [Infinite K] {n : ℕ} (hn : 0 < n)
    (P : Price K (n + 1) (by omega)) (hD : 0 < P.scale)
    {ℓ ℓ' : Fin n → ℝ} (hℓ : ∀ i, 0 < ℓ i) (hle : ∀ i, ℓ i ≤ ℓ' i) :
    qProfile hn P ℓ' ≤ qProfile hn P ℓ := by
  refine qProfile_le hn P ℓ' _ fun t ht => ?_
  have hsum : ∑ i : Fin n, ℓ i * t i.castSucc ≤ ∑ i : Fin n, ℓ' i * t i.castSucc :=
    Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_right (hle i) (ht i.castSucc).le
  linarith [le_qProfile hn P hD hℓ t ht]

private lemma qProfile_scale {K : Type} [Field K] [Infinite K] {n : ℕ} (hn : 0 < n)
    (P : Price K (n + 1) (by omega)) (hD : 0 < P.scale)
    {ℓ : Fin n → ℝ} (hℓ : ∀ i, 0 < ℓ i) {c : ℝ} (hc : 0 < c) :
    qProfile hn P (fun i => c * ℓ i) = qProfile hn P ℓ - P.scale * Real.log c := by
  refine le_antisymm ?_ ?_
  · refine qProfile_le hn P (fun i => c * ℓ i) _ fun t ht => ?_
    have hsc := polyProfile_scale P (Fin.last n) (fun j _ => ht j) hc
    have h2 := le_qProfile hn P hD hℓ (fun j => c * t j) (fun j => mul_pos hc (ht j))
    have hlin : ∑ i : Fin n, ℓ i * (c * t i.castSucc) = ∑ i : Fin n, (c * ℓ i) * t i.castSucc :=
      Finset.sum_congr rfl fun i _ => by ring
    rw [hsc, hlin] at h2; linarith
  · have hle : qProfile hn P ℓ ≤ qProfile hn P (fun i => c * ℓ i) + P.scale * Real.log c := by
      refine qProfile_le hn P ℓ _ fun t ht => ?_
      have hsc := polyProfile_scale P (Fin.last n) (fun j _ => ht j) (inv_pos.mpr hc)
      have h2 := le_qProfile hn P hD (fun i => mul_pos hc (hℓ i))
        (fun j => c⁻¹ * t j) (fun j => mul_pos (inv_pos.mpr hc) (ht j))
      have hlin : ∑ i : Fin n, (c * ℓ i) * (c⁻¹ * t i.castSucc) = ∑ i : Fin n, ℓ i * t i.castSucc :=
        Finset.sum_congr rfl fun i _ => by field_simp [hc.ne']
      rw [hsc, hlin, Real.log_inv] at h2; linarith
    linarith

private lemma qProfile_continuousOn {K : Type} [Field K] [Infinite K] {n : ℕ} (hn : 0 < n)
    (P : Price K (n + 1) (by omega)) (hD : 0 < P.scale) :
    ContinuousOn (qProfile hn P) { ℓ : Fin n → ℝ | ∀ i, 0 < ℓ i } := by
  have : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
  rw [Metric.continuousOn_iff]
  intro ℓ hℓ ε hε
  let lam : ℝ := Real.exp (ε / (2 * P.scale))
  have hlam1 : 1 < lam := Real.one_lt_exp_iff.mpr (by positivity)
  have hlam0 : 0 < lam := by linarith
  have hlog_lam : P.scale * Real.log lam = ε / 2 := by
    dsimp only [lam]; rw [Real.log_exp]; field_simp [hD.ne']
  let ℓmin : ℝ := Finset.univ.inf' Finset.univ_nonempty ℓ
  have hℓmin : 0 < ℓmin := by
    obtain ⟨i₀, _, hi₀⟩ := Finset.exists_mem_eq_inf' Finset.univ_nonempty ℓ
    dsimp only [ℓmin]; rw [hi₀]; exact hℓ i₀
  let δ : ℝ := (1 - lam⁻¹) * ℓmin
  have hδ : 0 < δ := mul_pos (sub_pos.mpr (inv_lt_one_of_one_lt₀ hlam1)) hℓmin
  refine ⟨δ, hδ, fun ℓ' hℓ' hdist => ?_⟩
  have hbd : ∀ i, lam⁻¹ * ℓ i ≤ ℓ' i ∧ ℓ' i ≤ lam * ℓ i := by
    intro i
    have hdi : |ℓ' i - ℓ i| < δ := by
      have := dist_le_pi_dist ℓ' ℓ i; rw [Real.dist_eq] at this; linarith
    have hli : ℓmin ≤ ℓ i := Finset.inf'_le ℓ (Finset.mem_univ i)
    have h1 : (1 - lam⁻¹) * ℓ i ≥ δ := mul_le_mul_of_nonneg_left hli (sub_nonneg.mpr (inv_lt_one_of_one_lt₀ hlam1).le)
    have h2 : (lam - 1) * ℓ i ≥ (1 - lam⁻¹) * ℓ i := by
      refine mul_le_mul_of_nonneg_right ?_ (hℓ i).le
      have : (lam - 1) ^ 2 ≥ 0 := sq_nonneg _
      have : 1 - lam⁻¹ = (lam - 1) / lam := by field_simp [hlam0.ne']
      rw [this]; exact div_le_self (by linarith) hlam1.le
    rw [abs_lt] at hdi
    constructor <;> nlinarith
  have hup := (qProfile_anti hn P hD (fun i => mul_pos (inv_pos.mpr hlam0) (hℓ i))
    (fun i => (hbd i).1)).trans_eq (qProfile_scale hn P hD hℓ (inv_pos.mpr hlam0))
  have hlo := (qProfile_scale hn P hD hℓ hlam0).symm.trans_le
    (qProfile_anti hn P hD hℓ' (fun i => (hbd i).2))
  rw [Real.log_inv] at hup
  rw [Real.dist_eq, abs_lt]
  constructor <;> linarith

/-! ### Homogeneous `m`-variate polynomial multiplication `homMulObj`, `homVal`, and `homB` -/

private abbrev HomDeg (m d : ℕ) := { α : Fin m → Fin (d + 1) // ∑ j : Fin m, (α j).1 = d }

private def homDegAt {n : ℕ} (r : Fin n → ℕ) (s : Fin (n + 1)) : ℕ :=
  if h : s.1 < n then r ⟨s.1, h⟩ else ∑ i : Fin n, r i

private lemma homDegAt_castSucc {n : ℕ} (r : Fin n → ℕ) (i : Fin n) :
    homDegAt r i.castSucc = r i := by
  simp [homDegAt, i.2]

private lemma homDegAt_last {n : ℕ} (r : Fin n → ℕ) :
    homDegAt r (Fin.last n) = ∑ i : Fin n, r i := by
  simp [homDegAt]

private def homDegZero {m : ℕ} (hm : 0 < m) (d : ℕ) : HomDeg m d :=
  ⟨fun j => if j = ⟨0, hm⟩ then ⟨d, by omega⟩ else ⟨0, by omega⟩, by
    rw [Finset.sum_eq_single (⟨0, hm⟩ : Fin m)]
    · simp
    · intro j _ hj; simp [hj]
    · intro h; exact absurd (Finset.mem_univ _) h⟩

private def homMulObj (K : Type) [Field K] {n : ℕ} (m : ℕ) (r : Fin n → ℕ) : MME.TensorObj K (n + 1) :=
  ftypeTensor K (fun s : Fin (n + 1) => HomDeg m (homDegAt r s))
    (fun α => if ∀ j : Fin m, ((α (Fin.last n)).1 j).1 = ∑ i : Fin n, ((α i.castSucc).1 j).1 then 1 else 0)

private lemma homMulObj_ne_zero {K : Type} [Field K] {n : ℕ} {m : ℕ} (hm : 0 < m) (r : Fin n → ℕ) :
    (homMulObj K m r).t ≠ 0 := by
  unfold homMulObj
  rw [ftypeTensor_ne_zero_iff]
  refine ⟨fun s => homDegZero hm (homDegAt r s), ?_⟩
  rw [if_pos]
  · exact one_ne_zero
  · intro j
    by_cases hj : j = ⟨0, hm⟩
    · subst hj; simp [homDegZero, homDegAt_last, homDegAt_castSucc]
    · simp [homDegZero, hj]

private lemma eval_homMulObj_one {K : Type} [Field K] {n : ℕ} (hn : 0 < n)
    (P : Price K (n + 1) (by omega)) (r : Fin n → ℕ) :
    P.eval (homMulObj K 1 r) = 0 := by
  have hiso : MME.TensorObj.Isomorphic (homMulObj K 1 r) (MME.TensorObj.diagObj K (n + 1) 1) := by
    refine (?_ : MME.TensorObj.Isomorphic (homMulObj K 1 r) _).trans (diagObj_iso_ftypeTensor (by omega) 1).symm
    let e (s : Fin (n + 1)) : HomDeg 1 (homDegAt r s) ≃ Fin 1 :=
      { toFun := fun _ => 0
        invFun := fun _ => homDegZero (by omega) (homDegAt r s)
        left_inv := fun ⟨α, hα⟩ => Subtype.ext <| funext fun j => by
          rw [Fin.eq_zero j]
          rw [Finset.univ_unique, Finset.sum_singleton] at hα
          exact Fin.ext (by simpa [homDegZero] using hα.symm)
        right_inv := fun i => by rw [Fin.eq_zero i] }
    refine ftypeTensor_iso_of_equiv e _ _ fun α => ?_
    change (if ∀ j : Fin 1, ((α (Fin.last n)).1 j).1 = ∑ i : Fin n, ((α i.castSucc).1 j).1 then (1 : K) else 0) =
      if ∀ _ : Fin (n + 1), (0 : Fin 1) = 0 then (1 : K) else 0
    rw [if_pos, if_pos (fun _ => rfl)]
    intro j; rw [Fin.eq_zero j]
    have hlast := (α (Fin.last n)).2.trans (homDegAt_last r)
    rw [Fin.sum_univ_one] at hlast
    have hcast : ∀ i : Fin n, ((α i.castSucc).1 0).1 = r i := fun i => by
      have hi := (α i.castSucc).2.trans (homDegAt_castSucc r i)
      rw [Fin.sum_univ_one] at hi
      exact hi
    simp_rw [hcast]; exact hlast
  rw [pb_eval_iso P hiso (homMulObj_ne_zero (by omega) r) (diagObj_ne_zero (by omega) (by omega)),
    pb_eval_diag P (by omega)]
  simp

private def homVal {K : Type} [Field K] {n : ℕ} (hn : 0 < n)
    (P : Price K (n + 1) (by omega)) (m : ℕ) (r : Fin n → ℕ) (f : Fin n → ℝ) : ℝ :=
  (P.eval (homMulObj K m r) - ∑ i : Fin n, f i * (r i : ℝ)) / (m : ℝ)

private def homB {K : Type} [Field K] {n : ℕ} (hn : 0 < n)
    (P : Price K (n + 1) (by omega)) (f : Fin n → ℝ) : ℝ :=
  sSup { y : ℝ | ∃ (m : ℕ) (_ : 0 < m) (r : Fin n → ℕ), y = homVal hn P m r f }

private lemma homB_set_nonempty {K : Type} [Field K] {n : ℕ} (hn : 0 < n)
    (P : Price K (n + 1) (by omega)) (f : Fin n → ℝ) :
    { y : ℝ | ∃ (m : ℕ) (_ : 0 < m) (r : Fin n → ℕ), y = homVal hn P m r f }.Nonempty :=
  ⟨homVal hn P 1 (fun _ => 0) f, 1, by omega, fun _ => 0, rfl⟩

/-! ### Elementary inequalities for Freudenthal and Grid cuts -/

private lemma nat_sub_sum_le {ι : Type*} (s : Finset ι) (a b : ι → ℕ) :
    (∑ i ∈ s, a i) - (∑ i ∈ s, b i) ≤ ∑ i ∈ s, (a i - b i) := by
  induction s using Finset.cons_induction with
  | empty => simp
  | cons x s hx ih =>
    rw [Finset.sum_cons, Finset.sum_cons, Finset.sum_cons]
    omega

private lemma nat_sub_sum_eq_iff {ι : Type*} (s : Finset ι) (a b : ι → ℕ)
    (hne : ∀ i ∈ s, a i ≠ b i) :
    (∑ i ∈ s, a i) - (∑ i ∈ s, b i) = ∑ i ∈ s, (a i - b i) ↔
      (∀ i ∈ s, a i < b i) ∨ (∀ i ∈ s, b i < a i) := by
  constructor
  · intro heq
    by_contra hnot; push Not at hnot
    obtain ⟨⟨i₁, hi₁, h1⟩, ⟨i₂, hi₂, h2⟩⟩ := hnot
    have hgt1 : b i₁ < a i₁ := lt_of_le_of_ne h1 (hne i₁ hi₁).symm
    have hlt2 : a i₂ < b i₂ := lt_of_le_of_ne h2 (hne i₂ hi₂)
    have hne12 : i₁ ≠ i₂ := fun h => by subst h; omega
    let s' := (s.erase i₁).erase i₂
    have hi₂' : i₂ ∈ s.erase i₁ := Finset.mem_erase.mpr ⟨hne12.symm, hi₂⟩
    have hsum_a : ∑ i ∈ s, a i = a i₁ + a i₂ + ∑ i ∈ s', a i := by
      rw [← Finset.add_sum_erase s a hi₁, ← Finset.add_sum_erase (s.erase i₁) a hi₂']; ring
    have hsum_b : ∑ i ∈ s, b i = b i₁ + b i₂ + ∑ i ∈ s', b i := by
      rw [← Finset.add_sum_erase s b hi₁, ← Finset.add_sum_erase (s.erase i₁) b hi₂']; ring
    have hsum_sub : ∑ i ∈ s, (a i - b i) = (a i₁ - b i₁) + (a i₂ - b i₂) + ∑ i ∈ s', (a i - b i) := by
      rw [← Finset.add_sum_erase s _ hi₁, ← Finset.add_sum_erase (s.erase i₁) _ hi₂']; ring
    have hrest := nat_sub_sum_le s' a b
    omega
  · rintro (hall | hall)
    · have hle : ∑ i ∈ s, a i ≤ ∑ i ∈ s, b i := Finset.sum_le_sum fun i hi => (hall i hi).le
      rw [Nat.sub_eq_zero_of_le hle, Finset.sum_eq_zero fun i hi => Nat.sub_eq_zero_of_le (hall i hi).le]
    · have hle : ∀ i ∈ s, b i ≤ a i := fun i hi => (hall i hi).le
      have hadd : (∑ i ∈ s, (a i - b i)) + ∑ i ∈ s, b i = ∑ i ∈ s, a i := by
        rw [← Finset.sum_add_distrib]
        exact Finset.sum_congr rfl fun i hi => Nat.sub_add_cancel (hle i hi)
      omega

private lemma freudenthal_log_factorial_bound (k : ℕ) (hk : 0 < k) :
    (k : ℝ) * Real.log (k : ℝ) - Real.log (k.factorial : ℝ) ≤ (k : ℝ) := by
  have hk_pos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr hk
  have hfac_pos : (0 : ℝ) < (k.factorial : ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos k)
  have hpow_le : (k : ℝ) ^ k / (k.factorial : ℝ) ≤ Real.exp (k : ℝ) :=
    Real.pow_div_factorial_le_exp (k : ℝ) hk_pos.le k
  have hlog := Real.log_le_log (div_pos (pow_pos hk_pos k) hfac_pos) hpow_le
  rw [Real.log_div (pow_pos hk_pos k).ne' hfac_pos.ne', Real.log_pow, Real.log_exp] at hlog
  exact hlog

private lemma grid_log_factorial_lower (k : ℕ) (hk : 0 < k) :
    (k : ℝ) - 1 ≤ ((k : ℝ) + 1) * Real.log (k : ℝ) - Real.log (k.factorial : ℝ) := by
  induction k with
  | zero => omega
  | succ m ih =>
    cases m with
    | zero => simp
    | succ j =>
      have hj1 : (0 : ℝ) < (j + 1 : ℕ) := by positivity
      have hj2 : (0 : ℝ) < (j + 2 : ℕ) := by positivity
      have hih := ih (by omega)
      have hlog_step : (1 : ℝ) / ((j : ℝ) + 2) ≤ Real.log (((j : ℝ) + 2) / ((j : ℝ) + 1)) := by
        have h1 := Real.log_le_sub_one_of_pos (show (0 : ℝ) < ((j : ℝ) + 1) / ((j : ℝ) + 2) by positivity)
        have h2 : Real.log (((j : ℝ) + 2) / ((j : ℝ) + 1)) = -Real.log (((j : ℝ) + 1) / ((j : ℝ) + 2)) := by
          rw [← Real.log_inv, inv_div]
        have h3 : 1 - ((j : ℝ) + 1) / ((j : ℝ) + 2) = 1 / ((j : ℝ) + 2) := by
          field_simp [(by positivity : (j : ℝ) + 2 ≠ 0)]; ring
        linarith
      have hmul := mul_le_mul_of_nonneg_left hlog_step (by positivity : (0 : ℝ) ≤ (j : ℝ) + 2)
      have h1_eq : ((j : ℝ) + 2) * (1 / ((j : ℝ) + 2)) = 1 := by
        field_simp [(by positivity : (j : ℝ) + 2 ≠ 0)]
      rw [h1_eq] at hmul
      rw [Real.log_div (by positivity) (by positivity), mul_sub] at hmul
      have hfac : ((j + 2).factorial : ℝ) = ((j : ℝ) + 2) * ((j + 1).factorial : ℝ) := by
        rw [Nat.factorial_succ, Nat.cast_mul]; push_cast; ring
      have hfac_log : Real.log ((j + 2).factorial : ℝ) =
          Real.log ((j : ℝ) + 2) + Real.log ((j + 1).factorial : ℝ) := by
        rw [hfac, Real.log_mul (by positivity) (Nat.cast_pos.mpr (Nat.factorial_pos _)).ne']
      push_cast at hih ⊢
      have h1 : (j : ℝ) + 1 + 1 = (j : ℝ) + 2 := by ring
      rw [h1, hfac_log]
      linarith

/-! ### Freudenthal cut upper bound -/

private def freudWeight {k : ℕ} (α : Fin k → ℕ) : ℕ :=
  ∑ a : Fin k, ∑ b : Fin k, if a.1 < b.1 then α a - α b else 0

private lemma perm_eq_of_order_iff {k : ℕ} (π₁ π₂ : Equiv.Perm (Fin k))
    (h : ∀ a b : Fin k, (π₁.symm a).1 < (π₁.symm b).1 ↔ (π₂.symm a).1 < (π₂.symm b).1) :
    π₁ = π₂ := by
  have hsymm : π₁.symm = π₂.symm := by
    ext a
    have hcard : ∀ π : Equiv.Perm (Fin k),
        (Finset.univ.filter (fun b : Fin k => (π b).1 < (π a).1)).card = (π a).1 := by
      intro π
      have heq : Finset.univ.filter (fun b : Fin k => (π b).1 < (π a).1) =
          Finset.image π.symm (Finset.univ.filter (fun c : Fin k => c.1 < (π a).1)) := by
        ext b; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image]
        exact ⟨fun hb => ⟨π b, hb, π.symm_apply_apply b⟩, fun ⟨c, hc, hcb⟩ => by rw [← hcb, π.apply_symm_apply]; exact hc⟩
      rw [heq, Finset.card_image_of_injective _ π.symm.injective]
      have hcard_lt : (Finset.univ.filter (fun c : Fin k => c.1 < (π a).1)).card = (π a).1 := by
        let f : Fin (π a).1 → Fin k := fun i => ⟨i.1, lt_trans i.2 (π a).2⟩
        have hf_inj : Function.Injective f := fun i j hij => Fin.ext (by simpa [f] using congrArg Fin.val hij)
        have hbij : Finset.univ.filter (fun c : Fin k => c.1 < (π a).1) = Finset.image f Finset.univ := by
          ext c; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image]
          exact ⟨fun hc => ⟨⟨c.1, hc⟩, Fin.ext rfl⟩, fun ⟨i, hi⟩ => by rw [← hi]; exact i.2⟩
        rw [hbij, Finset.card_image_of_injective Finset.univ hf_inj, Finset.card_univ, Fintype.card_fin]
      exact hcard_lt
    have hfilt : Finset.univ.filter (fun b : Fin k => (π₁.symm b).1 < (π₁.symm a).1) =
        Finset.univ.filter (fun b : Fin k => (π₂.symm b).1 < (π₂.symm a).1) := by
      ext b; simp only [Finset.mem_filter, Finset.mem_univ, true_and]; exact h b a
    rw [← hcard π₁.symm, ← hcard π₂.symm, hfilt]
  exact Equiv.symm_bijective.injective hsymm

private lemma freudenthal_cut_degen {K : Type} [Field K] [Infinite K] {n : ℕ} (hn : 0 < n)
    (P : Price K (n + 1) (by omega)) {k : ℕ} (hk : 0 < k) (r : Fin n → ℕ) :
    let Lext : Fin (n + 1) → ℕ := fun s => if h : s.1 < n then r ⟨s.1, h⟩ + k else 1
    P.scale * Real.log (k.factorial : ℝ) + P.eval (homMulObj K (k + 1) r) ≤
      (k : ℝ) * P.eval (polyMulKObj K (Fin.last n) Lext) := by
  intro Lext
  let L : Fin n → ℕ := fun i => r i + k
  have hL : ∀ i : Fin n, 0 < L i := fun i => by dsimp only [L]; omega
  let Ldim : Fin (n + 1) → ℕ := fun s => if h : s.1 < n then L ⟨s.1, h⟩ else ∑ i : Fin n, L i
  let gap (s : Fin (n + 1)) : ℕ := if s.1 < n then 1 else n
  have hLdim_eq : ∀ s : Fin (n + 1), Ldim s = homDegAt r s + gap s * k := by
    intro s; dsimp only [Ldim, L, homDegAt, gap]
    split_ifs with h
    · omega
    · rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul]
  let I_src (s : Fin (n + 1)) : Type := Fin k → Fin (Ldim s)
  let c_src (α : ∀ s : Fin (n + 1), I_src s) : K :=
    if ∀ a : Fin k, (α (Fin.last n) a).1 = ∑ i : Fin n, (α i.castSucc a).1 then 1 else 0
  let I_tgt (s : Fin (n + 1)) : Type := Equiv.Perm (Fin k) × HomDeg (k + 1) (homDegAt r s)
  let c_tgt (x : ∀ s : Fin (n + 1), I_tgt s) : K :=
    if (∀ s : Fin (n + 1), (x s).1 = (x (Fin.last n)).1) ∧
       (∀ j : Fin (k + 1), (((x (Fin.last n)).2).1 j).1 = ∑ i : Fin n, (((x i.castSucc).2).1 j).1)
    then 1 else 0
  -- Embedding `I_tgt s → I_src s`
  let emb (s : Fin (n + 1)) (y : I_tgt s) : I_src s := fun a =>
    let q := y.1.symm a
    ⟨gap s * q.1 + ∑ t : Fin (k + 1), if t.1 ≤ q.1 then (y.2.1 t).1 else 0, by
      rw [hLdim_eq s]
      have hsum_le : (∑ t : Fin (k + 1), if t.1 ≤ q.1 then (y.2.1 t).1 else 0) ≤ homDegAt r s :=
        le_trans (Finset.sum_le_sum fun t _ => by split_ifs <;> omega) (le_of_eq y.2.2)
      have hgap : gap s * q.1 + gap s ≤ gap s * k := by
        have := q.2; nlinarith [show 1 ≤ gap s by dsimp only [gap]; split_ifs <;> omega]
      have hg1 : 1 ≤ gap s := by dsimp only [gap]; split_ifs <;> omega
      omega⟩
  have hemb_strict : ∀ (s : Fin (n + 1)) (y : I_tgt s) (a b : Fin k),
      (y.1.symm a).1 < (y.1.symm b).1 ↔ (emb s y a).1 < (emb s y b).1 := by
    intro s y a b
    have hmono : ∀ u v : Fin k, (y.1.symm u).1 < (y.1.symm v).1 → (emb s y u).1 < (emb s y v).1 := by
      intro u v huv
      dsimp only [emb]
      have hsum_le : (∑ t : Fin (k + 1), if t.1 ≤ (y.1.symm u).1 then (y.2.1 t).1 else 0) ≤
          ∑ t : Fin (k + 1), if t.1 ≤ (y.1.symm v).1 then (y.2.1 t).1 else 0 :=
        Finset.sum_le_sum fun t _ => by split_ifs <;> omega
      have hg1 : 1 ≤ gap s := by dsimp only [gap]; split_ifs <;> omega
      nlinarith
    constructor
    · exact hmono a b
    · intro hlt
      rcases lt_trichotomy (y.1.symm a).1 (y.1.symm b).1 with h | h | h
      · exact h
      · have hab : a = b := y.1.symm.injective (Fin.ext h); subst hab; omega
      · exact absurd (lt_trans hlt (hmono b a h)) (lt_irrefl _)
  have hemb_ne : ∀ (s : Fin (n + 1)) (y : I_tgt s) (a b : Fin k), a ≠ b →
      (emb s y a).1 ≠ (emb s y b).1 := by
    intro s y a b hab
    have hne : (y.1.symm a).1 ≠ (y.1.symm b).1 := fun h => hab (y.1.symm.injective (Fin.ext h))
    rcases lt_or_gt_of_ne hne with h | h
    · exact ne_of_lt ((hemb_strict s y a b).mp h)
    · exact ne_of_gt ((hemb_strict s y b a).mp h)
  -- Weight inequality on matching tuples
  have hwt_le : ∀ (x : ∀ s : Fin (n + 1), I_tgt s),
      (∀ a : Fin k, (emb (Fin.last n) (x (Fin.last n)) a).1 = ∑ i : Fin n, (emb i.castSucc (x i.castSucc) a).1) →
      freudWeight (fun a => (emb (Fin.last n) (x (Fin.last n)) a).1) ≤
        ∑ i : Fin n, freudWeight (fun a => (emb i.castSucc (x i.castSucc) a).1) := by
    intro x hmatch
    dsimp only [freudWeight]
    conv_rhs => rw [Finset.sum_comm]
    refine Finset.sum_le_sum fun a _ => ?_
    conv_rhs => rw [Finset.sum_comm]
    refine Finset.sum_le_sum fun b _ => ?_
    split_ifs with hab
    · rw [hmatch a, hmatch b]; exact nat_sub_sum_le Finset.univ _ _
    · simp
  have hwt_eq_iff : ∀ (x : ∀ s : Fin (n + 1), I_tgt s),
      (∀ a : Fin k, (emb (Fin.last n) (x (Fin.last n)) a).1 = ∑ i : Fin n, (emb i.castSucc (x i.castSucc) a).1) →
      (∑ i : Fin n, freudWeight (fun a => (emb i.castSucc (x i.castSucc) a).1) =
        freudWeight (fun a => (emb (Fin.last n) (x (Fin.last n)) a).1) ↔
        (∀ s : Fin (n + 1), (x s).1 = (x (Fin.last n)).1) ∧
        (∀ j : Fin (k + 1), (((x (Fin.last n)).2).1 j).1 = ∑ i : Fin n, (((x i.castSucc).2).1 j).1)) := by
    intro x hmatch
    constructor
    · intro hweq
      -- Each `(a < b)` pair achieves equality in `nat_sub_sum_le`
      have hpair : ∀ a b : Fin k, a.1 < b.1 →
          (∀ i : Fin n, (emb i.castSucc (x i.castSucc) a).1 < (emb i.castSucc (x i.castSucc) b).1) ∨
          (∀ i : Fin n, (emb i.castSucc (x i.castSucc) b).1 < (emb i.castSucc (x i.castSucc) a).1) := by
        intro a b hab
        have hle_ab : ∀ u v : Fin k,
            (if u.1 < v.1 then (emb (Fin.last n) (x (Fin.last n)) u).1 - (emb (Fin.last n) (x (Fin.last n)) v).1 else 0) ≤
            ∑ i : Fin n, if u.1 < v.1 then (emb i.castSucc (x i.castSucc) u).1 - (emb i.castSucc (x i.castSucc) v).1 else 0 := by
          intro u v; split_ifs
          · rw [hmatch u, hmatch v]; exact nat_sub_sum_le Finset.univ _ _
          · simp
        have hsum_eq : (∑ u : Fin k, ∑ v : Fin k,
              if u.1 < v.1 then (emb (Fin.last n) (x (Fin.last n)) u).1 - (emb (Fin.last n) (x (Fin.last n)) v).1 else 0) =
            ∑ u : Fin k, ∑ v : Fin k, ∑ i : Fin n,
              if u.1 < v.1 then (emb i.castSucc (x i.castSucc) u).1 - (emb i.castSucc (x i.castSucc) v).1 else 0 := by
          change freudWeight (fun a => (emb (Fin.last n) (x (Fin.last n)) a).1) = _
          rw [← hweq]; dsimp only [freudWeight]
          rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun u _ => ?_; rw [Finset.sum_comm]
        have heq_u : ∀ u ∈ Finset.univ,
            (∑ v : Fin k, if u.1 < v.1 then (emb (Fin.last n) (x (Fin.last n)) u).1 - (emb (Fin.last n) (x (Fin.last n)) v).1 else 0) =
            ∑ v : Fin k, ∑ i : Fin n, if u.1 < v.1 then (emb i.castSucc (x i.castSucc) u).1 - (emb i.castSucc (x i.castSucc) v).1 else 0 :=
          (Finset.sum_eq_sum_iff_of_le (fun u _ => Finset.sum_le_sum fun v _ => hle_ab u v)).mp hsum_eq
        have heq_ab := (Finset.sum_eq_sum_iff_of_le (fun v _ => hle_ab a v)).mp (heq_u a (Finset.mem_univ a)) b (Finset.mem_univ b)
        rw [if_pos hab] at heq_ab
        simp only [if_pos hab, hmatch a, hmatch b] at heq_ab
        have hne_ab : a ≠ b := fun h => by subst h; omega
        have hiff := (nat_sub_sum_eq_iff Finset.univ
          (fun i : Fin n => (emb i.castSucc (x i.castSucc) a).1)
          (fun i : Fin n => (emb i.castSucc (x i.castSucc) b).1)
          (fun i _ => hemb_ne i.castSucc (x i.castSucc) a b hne_ab)).mp heq_ab
        simpa using hiff
      -- Hence all `x s`'s share the same permutation `π`
      have hord_eq : ∀ (i : Fin n) (a b : Fin k),
          ((x i.castSucc).1.symm a).1 < ((x i.castSucc).1.symm b).1 ↔
          ((x (Fin.last n)).1.symm a).1 < ((x (Fin.last n)).1.symm b).1 := by
        intro i a b
        have haux : ∀ u v : Fin k, u.1 < v.1 →
            (((x i.castSucc).1.symm u).1 < ((x i.castSucc).1.symm v).1 ↔
             ((x (Fin.last n)).1.symm u).1 < ((x (Fin.last n)).1.symm v).1) := by
          intro u v huv
          rw [hemb_strict i.castSucc, hemb_strict (Fin.last n), hmatch u, hmatch v]
          rcases hpair u v huv with hlt | hgt
          · have hsum_lt : ∑ j : Fin n, (emb j.castSucc (x j.castSucc) u).1 <
                ∑ j : Fin n, (emb j.castSucc (x j.castSucc) v).1 :=
              Finset.sum_lt_sum_of_nonempty ⟨⟨0, hn⟩, Finset.mem_univ _⟩ fun j _ => hlt j
            exact ⟨fun _ => hsum_lt, fun _ => hlt i⟩
          · have hsum_gt : ∑ j : Fin n, (emb j.castSucc (x j.castSucc) v).1 <
                ∑ j : Fin n, (emb j.castSucc (x j.castSucc) u).1 :=
              Finset.sum_lt_sum_of_nonempty ⟨⟨0, hn⟩, Finset.mem_univ _⟩ fun j _ => hgt j
            exact ⟨fun h => absurd (lt_trans h (hgt i)) (lt_irrefl _),
              fun h => absurd (lt_trans h hsum_gt) (lt_irrefl _)⟩
        rcases lt_trichotomy a.1 b.1 with h | h | h
        · exact haux a b h
        · have hab : a = b := Fin.ext h; subst hab; simp
        · have hne : a ≠ b := fun heq => by subst heq; omega
          have h1 := haux b a h
          have hne1 : ((x i.castSucc).1.symm a).1 ≠ ((x i.castSucc).1.symm b).1 :=
            fun heq => hne ((x i.castSucc).1.symm.injective (Fin.ext heq))
          have hne2 : ((x (Fin.last n)).1.symm a).1 ≠ ((x (Fin.last n)).1.symm b).1 :=
            fun heq => hne ((x (Fin.last n)).1.symm.injective (Fin.ext heq))
          omega
      have hperm_all : ∀ s : Fin (n + 1), (x s).1 = (x (Fin.last n)).1 := by
        intro s
        by_cases hs : s = Fin.last n
        · rw [hs]
        · have hlt : s.1 < n := lt_of_le_of_ne (Nat.le_of_lt_succ s.2) (fun h => hs (Fin.ext h))
          have hcast : (⟨s.1, hlt⟩ : Fin n).castSucc = s := Fin.ext rfl
          rw [← hcast]
          exact perm_eq_of_order_iff _ _ (hord_eq ⟨s.1, hlt⟩)
      refine ⟨hperm_all, ?_⟩
      -- Recover prefix sums at `a = π q` for `q : Fin k`, then consecutive differences
      let π := (x (Fin.last n)).1
      have hpref : ∀ q : Fin k,
          (∑ t : Fin (k + 1), if t.1 ≤ q.1 then (((x (Fin.last n)).2).1 t).1 else 0) =
          ∑ i : Fin n, (∑ t : Fin (k + 1), if t.1 ≤ q.1 then (((x i.castSucc).2).1 t).1 else 0) := by
        intro q
        have hm := hmatch (π q)
        dsimp only [emb] at hm
        have hq_last : (x (Fin.last n)).1.symm (π q) = q := Equiv.symm_apply_apply π q
        have hq_i : ∀ i : Fin n, (x i.castSucc).1.symm (π q) = q := fun i => by
          rw [hperm_all i.castSucc]; exact Equiv.symm_apply_apply π q
        simp only [hq_last, hq_i, gap, Fin.val_last, lt_irrefl, ↓reduceIte, Fin.val_castSucc, Fin.is_lt,
          one_mul] at hm
        rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul] at hm
        omega
      have hdeg_lt : ∀ q : Fin k, (((x (Fin.last n)).2).1 q.castSucc).1 =
          ∑ i : Fin n, (((x i.castSucc).2).1 q.castSucc).1 := by
        intro q
        induction hq : q.1 generalizing q with
        | zero =>
          have h0 := hpref q
          have honly : ∀ (f : Fin (k + 1) → ℕ), (∑ t : Fin (k + 1), if t.1 ≤ q.1 then f t else 0) = f q.castSucc := by
            intro f; rw [Finset.sum_eq_single q.castSucc]
            · simp
            · intro t _ ht; rw [if_neg]; intro hle; apply ht; apply Fin.ext; change t.1 = q.1; omega
            · intro h; exact absurd (Finset.mem_univ _) h
          simpa [honly] using h0
        | succ m _ =>
          let q' : Fin k := ⟨m, by omega⟩
          have hstep : ∀ (f : Fin (k + 1) → ℕ),
              (∑ t : Fin (k + 1), if t.1 ≤ q.1 then f t else 0) =
              (∑ t : Fin (k + 1), if t.1 ≤ q'.1 then f t else 0) + f q.castSucc := by
            intro f
            have hadd : ∀ t : Fin (k + 1),
                (if t.1 ≤ q.1 then f t else 0) =
                (if t.1 ≤ q'.1 then f t else 0) + (if t = q.castSucc then f q.castSucc else 0) := by
              intro t; dsimp only [q']
              by_cases h1 : t.1 ≤ m
              · have hne : t ≠ q.castSucc := fun h => by subst h; simp at h1; omega
                simp [h1, hq, hne, show t.1 ≤ m + 1 by omega]
              · by_cases h2 : t = q.castSucc
                · subst h2; simp [hq]
                · have hnot : ¬ t.1 ≤ m + 1 := by
                    intro hle; apply h2; apply Fin.ext; change t.1 = q.1; omega
                  simp [h1, h2, hq, hnot]
            simp_rw [hadd]; rw [Finset.sum_add_distrib, Finset.sum_ite_eq' Finset.univ q.castSucc,
              if_pos (Finset.mem_univ _)]
          have h1 := hpref q
          have h2 := hpref q'
          simp_rw [hstep] at h1
          rw [Finset.sum_add_distrib] at h1
          omega
      intro j
      by_cases hj : j = Fin.last k
      · subst hj
        have htot_last := ((x (Fin.last n)).2).2.trans (homDegAt_last r)
        rw [Fin.sum_univ_castSucc] at htot_last
        have htot_i : ∀ i : Fin n, (∑ q : Fin k, (((x i.castSucc).2).1 q.castSucc).1) +
            (((x i.castSucc).2).1 (Fin.last k)).1 = r i := fun i => by
          have := ((x i.castSucc).2).2.trans (homDegAt_castSucc r i); rw [Fin.sum_univ_castSucc] at this; exact this
        have hsum_tot : (∑ q : Fin k, ∑ i : Fin n, (((x i.castSucc).2).1 q.castSucc).1) +
            ∑ i : Fin n, (((x i.castSucc).2).1 (Fin.last k)).1 = ∑ i : Fin n, r i := by
          rw [Finset.sum_comm, ← Finset.sum_add_distrib]
          exact Finset.sum_congr rfl fun i _ => htot_i i
        simp_rw [hdeg_lt] at htot_last
        omega
      · have hlt : j.1 < k := lt_of_le_of_ne (Nat.le_of_lt_succ j.2) (fun h => hj (Fin.ext h))
        have hcast : (⟨j.1, hlt⟩ : Fin k).castSucc = j := Fin.ext rfl
        rw [← hcast]; exact hdeg_lt ⟨j.1, hlt⟩
    · rintro ⟨hperm, _⟩
      dsimp only [freudWeight]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun a _ => ?_
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun b _ => ?_
      split_ifs with hab
      · rw [hmatch a, hmatch b]
        symm
        have hne_ab : a ≠ b := fun h => by subst h; omega
        rw [nat_sub_sum_eq_iff Finset.univ _ _ (fun i _ => hemb_ne i.castSucc (x i.castSucc) a b hne_ab)]
        have hne_perm : ((x (Fin.last n)).1.symm a).1 ≠ ((x (Fin.last n)).1.symm b).1 :=
          fun h => hne_ab ((x (Fin.last n)).1.symm.injective (Fin.ext h))
        rcases lt_or_gt_of_ne hne_perm with h | h
        · left; intro i _; rw [← hemb_strict, hperm i.castSucc]; exact h
        · right; intro i _; rw [← hemb_strict, hperm i.castSucc]; exact h
      · simp
  -- Polynomial family degenerating `kronPow (polyMulKObj Lext) k` to `diagObj (k!) ⊗ homMulObj (k+1) r`
  let c_poly (x : ∀ s : Fin (n + 1), I_tgt s) : Polynomial K :=
    if ∀ a : Fin k, (emb (Fin.last n) (x (Fin.last n)) a).1 = ∑ i : Fin n, (emb i.castSucc (x i.castSucc) a).1 then
      Polynomial.X ^ ((∑ i : Fin n, freudWeight (fun a => (emb i.castSucc (x i.castSucc) a).1)) -
        freudWeight (fun a => (emb (Fin.last n) (x (Fin.last n)) a).1))
    else 0
  have hc0 : ∀ x, (c_poly x).eval 0 = c_tgt x := by
    intro x
    by_cases hm : ∀ a : Fin k, (emb (Fin.last n) (x (Fin.last n)) a).1 = ∑ i : Fin n, (emb i.castSucc (x i.castSucc) a).1
    · dsimp only [c_poly, c_tgt]
      rw [if_pos hm, Polynomial.eval_pow, Polynomial.eval_X, zero_pow_eq]
      have hle := hwt_le x hm
      have hiff := hwt_eq_iff x hm
      refine if_congr ⟨fun h => hiff.mp (by omega), fun h => by rw [hiff.mpr h, Nat.sub_self]⟩ rfl rfl
    · dsimp only [c_poly, c_tgt]
      rw [if_neg hm, Polynomial.eval_zero, if_neg]
      rintro ⟨hperm, hdeg⟩
      apply hm; intro a; dsimp only [emb]
      have hq : ∀ i : Fin n, (x i.castSucc).1.symm a = (x (Fin.last n)).1.symm a := fun i => by
        rw [hperm i.castSucc]
      simp only [hq, gap, Fin.val_last, lt_irrefl, ↓reduceIte, Fin.val_castSucc, Fin.is_lt, one_mul]
      rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul, Finset.sum_comm]
      congr 1; refine Finset.sum_congr rfl fun t _ => ?_
      split_ifs
      · exact hdeg t
      · simp
  have h0_nz : ∃ x, (c_poly x).eval 0 ≠ 0 := by
    refine ⟨fun s => (1, homDegZero (by omega) (homDegAt r s)), ?_⟩
    rw [hc0 (fun s => (1, homDegZero (by omega) (homDegAt r s)))]
    dsimp only [c_tgt]; rw [if_pos]
    · exact one_ne_zero
    · refine ⟨fun _ => rfl, fun j => ?_⟩
      by_cases hj : j = 0
      · subst hj; simp [homDegZero, homDegAt_last, homDegAt_castSucc]
      · simp [homDegZero, hj]
  have hε_rest : ∀ ε : K, ε ≠ 0 →
      MME.TensorObj.Restrict (ftypeTensor K I_tgt (fun x => (c_poly x).eval ε)) (ftypeTensor K I_src c_src) := by
    intro ε hε
    rw [ftypeTensor_restrict_iff]
    refine ⟨fun s y z => if z = emb s y then
        (if s = Fin.last n then (ε⁻¹) ^ freudWeight (fun a => (z a).1) else ε ^ freudWeight (fun a => (z a).1))
      else 0, fun x => ?_⟩
    rw [Finset.sum_eq_single (fun s => emb s (x s))]
    · simp only [↓reduceIte]
      rw [Fin.prod_univ_castSucc, if_pos rfl]
      have hrest : (∏ i : Fin n, if i.castSucc = Fin.last n then (ε⁻¹) ^ freudWeight (fun a => (emb i.castSucc (x i.castSucc) a).1)
          else ε ^ freudWeight (fun a => (emb i.castSucc (x i.castSucc) a).1)) =
          ε ^ (∑ i : Fin n, freudWeight (fun a => (emb i.castSucc (x i.castSucc) a).1)) := by
        rw [← Finset.prod_pow_eq_pow_sum]
        exact Finset.prod_congr rfl fun i _ => if_neg (Fin.castSucc_ne_last i)
      rw [hrest]
      by_cases hm : ∀ a : Fin k, (emb (Fin.last n) (x (Fin.last n)) a).1 = ∑ i : Fin n, (emb i.castSucc (x i.castSucc) a).1
      · dsimp only [c_poly, c_src]
        rw [if_pos hm, if_pos hm, one_mul, Polynomial.eval_pow, Polynomial.eval_X]
        have hle := hwt_le x hm
        set A := ∑ i : Fin n, freudWeight (fun a => (emb i.castSucc (x i.castSucc) a).1)
        set B := freudWeight (fun a => (emb (Fin.last n) (x (Fin.last n)) a).1)
        have hmul_pow : ε ^ (A - B) * ε ^ B = ε ^ A := by rw [← pow_add, Nat.sub_add_cancel hle]
        rw [← hmul_pow, mul_assoc, ← mul_pow, mul_inv_cancel₀ hε, one_pow, mul_one]
      · dsimp only [c_poly, c_src]; rw [if_neg hm, if_neg hm, Polynomial.eval_zero, zero_mul]
    · intro z _ hne
      have hex : ∃ s, z s ≠ emb s (x s) := by
        by_contra hall; push Not at hall; exact hne (funext hall)
      obtain ⟨s₀, hs₀⟩ := hex
      rw [Finset.prod_eq_zero (Finset.mem_univ s₀) (if_neg hs₀), mul_zero]
    · intro h; exact absurd (Finset.mem_univ _) h
  -- Relate `ftypeTensor K I_src c_src` to `kronPow (polyMulKObj Lext) k` and `c_tgt` to `diagObj (k!) ⊗ homMulObj (k+1) r`
  have hsrc_iso : MME.TensorObj.Isomorphic
      (kronPow (polyMulKObj K (Fin.last n) Lext) k) (ftypeTensor K I_src c_src) := by
    have h1 := polyMulKObj_last_iso_ftypeTensor (K := K) hn L hL
    have hpow : ∀ q : ℕ, MME.TensorObj.Isomorphic (kronPow (polyMulKObj K (Fin.last n) Lext) q)
        (kronPow (ftypeTensor K (fun s => Fin (Ldim s))
          (fun x => if (x (Fin.last n)).1 = ∑ i : Fin n, (x i.castSucc).1 then 1 else 0)) q) := by
      intro q
      induction q with
      | zero => exact MME.TensorObj.Isomorphic.refl _
      | succ m ih => exact kron_iso_congr ih h1
    refine (hpow k).trans ((ftypeTensor_kronPow_iso (by omega) _ k).trans ?_)
    refine ftypeTensor_iso_of_equiv (fun _ => Equiv.refl _) _ _ fun α => ?_
    dsimp only [c_src, Equiv.refl_apply]
    by_cases hm : ∀ a : Fin k, (α (Fin.last n) a).1 = ∑ i : Fin n, (α i.castSucc a).1
    · rw [if_pos hm]; exact Finset.prod_eq_one fun a _ => if_pos (hm a)
    · rw [if_neg hm]; push Not at hm; obtain ⟨a₀, ha₀⟩ := hm
      exact Finset.prod_eq_zero (Finset.mem_univ a₀) (if_neg ha₀)
  have htgt_iso : MME.TensorObj.Isomorphic
      (MME.TensorObj.kron (MME.TensorObj.diagObj K (n + 1) k.factorial) (homMulObj K (k + 1) r))
      (ftypeTensor K I_tgt c_tgt) := by
    refine (kron_iso_congr (diagObj_iso_ftypeTensor (by omega) k.factorial) (MME.TensorObj.Isomorphic.refl _)).trans ?_
    refine (ftypeTensor_kron_iso _ _).trans ?_
    have hcard_perm : Fintype.card (Equiv.Perm (Fin k)) = k.factorial := by
      rw [Fintype.card_perm, Fintype.card_fin]
    let ePerm : Fin k.factorial ≃ Equiv.Perm (Fin k) :=
      (finCongr hcard_perm.symm).trans (Fintype.equivFin (Equiv.Perm (Fin k))).symm
    refine ftypeTensor_iso_of_equiv (fun s => Equiv.prodCongr ePerm (Equiv.refl _)) _ _ fun x => ?_
    dsimp only [c_tgt, Equiv.prodCongr_apply, Prod.map_apply, Equiv.refl_apply]
    have hperm_iff : (∀ s : Fin (n + 1), (x s).1 = (x ⟨0, by omega⟩).1) ↔
        (∀ s : Fin (n + 1), ePerm (x s).1 = ePerm (x (Fin.last n)).1) :=
      ⟨fun h s => by rw [h s, h (Fin.last n)], fun h s => ePerm.injective (by rw [h s, h ⟨0, by omega⟩])⟩
    by_cases h1 : ∀ s : Fin (n + 1), (x s).1 = (x ⟨0, by omega⟩).1
    · rw [if_pos h1, one_mul]
      by_cases h2 : ∀ j : Fin (k + 1), (((x (Fin.last n)).2).1 j).1 = ∑ i : Fin n, (((x i.castSucc).2).1 j).1
      · rw [if_pos h2, if_pos ⟨hperm_iff.mp h1, h2⟩]
      · rw [if_neg h2, if_neg (fun ⟨_, hh⟩ => h2 hh)]
    · rw [if_neg h1, zero_mul, if_neg (fun ⟨hh, _⟩ => h1 (hperm_iff.mpr hh))]
  -- Apply `ftypeTensor_poly_degen` and read off the price inequality
  have hsrc_ne : (ftypeTensor K I_src c_src).t ≠ 0 := by
    rw [ftypeTensor_ne_zero_iff]
    refine ⟨fun s _ => ⟨0, by rw [hLdim_eq s]; have : 1 ≤ gap s := (by dsimp only [gap]; split_ifs <;> omega); nlinarith⟩, ?_⟩
    simp [c_src]
  have hdegen := ftypeTensor_poly_degen P c_poly (ftypeTensor K I_src c_src) hsrc_ne h0_nz hε_rest
  have hc0_eq : ftypeTensor K I_tgt (fun x => (c_poly x).eval 0) = ftypeTensor K I_tgt c_tgt := by
    congr 1; funext x; exact hc0 x
  rw [hc0_eq] at hdegen
  have hLext_pos : ∀ j : Fin (n + 1), j ≠ Fin.last n → 0 < Lext j := fun j hj => by
    have hlt : j.1 < n := lt_of_le_of_ne (Nat.le_of_lt_succ j.2) (fun h => hj (Fin.ext h))
    simp only [Lext, dif_pos hlt]; omega
  have hpoly_ne : (polyMulKObj K (Fin.last n) Lext).t ≠ 0 :=
    polyMulKObj_ne_zero (by omega) (Fin.last n) Lext hLext_pos
  have hpow_ne : (kronPow (polyMulKObj K (Fin.last n) Lext) k).t ≠ 0 := by
    intro h0; obtain ⟨f, hf⟩ := hsrc_iso.2; rw [h0, map_zero] at hf; exact hsrc_ne hf.symm
  have htgt_ne : (ftypeTensor K I_tgt c_tgt).t ≠ 0 := by
    rw [← hc0_eq, ftypeTensor_ne_zero_iff]; exact h0_nz
  have hkron_ne : (MME.TensorObj.kron (MME.TensorObj.diagObj K (n + 1) k.factorial) (homMulObj K (k + 1) r)).t ≠ 0 := by
    intro h0; obtain ⟨f, hf⟩ := htgt_iso.2; rw [h0, map_zero] at hf; exact htgt_ne hf.symm
  rw [← pb_eval_iso P htgt_iso hkron_ne htgt_ne,
    ← pb_eval_iso P hsrc_iso hpow_ne hsrc_ne,
    pb_eval_kron P (diagObj_ne_zero (by omega) (Nat.factorial_pos k)) (homMulObj_ne_zero (by omega) r),
    pb_eval_diag P (Nat.factorial_pos k),
    pb_eval_kronPow P k hpoly_ne] at hdegen
  exact hdegen

private lemma homVal_le_qProfile_upper {K : Type} [Field K] [Infinite K] {n : ℕ} (hn : 0 < n)
    (P : Price K (n + 1) (by omega)) (hD : 0 < P.scale)
    {ℓ : Fin n → ℝ} (hℓ : ∀ i, 0 < ℓ i) {N : ℝ} (hN : 0 < N)
    {m : ℕ} (hm : 0 < m) (r : Fin n → ℕ) :
    homVal hn P m r (fun i => ℓ i / N) ≤
      max 0 (P.scale * Real.log N + qProfile hn P ℓ + (∑ i : Fin n, ℓ i) / N) := by
  cases m with
  | zero => omega
  | succ k =>
    cases k with
    | zero =>
      dsimp only [homVal]
      rw [eval_homMulObj_one hn P r]
      have hlin_nn : 0 ≤ ∑ i : Fin n, (ℓ i / N) * (r i : ℝ) :=
        Finset.sum_nonneg fun i _ => mul_nonneg (div_nonneg (hℓ i).le hN.le) (Nat.cast_nonneg _)
      have h01 : ((0 + 1 : ℕ) : ℝ) = 1 := by norm_num
      rw [h01, div_one]
      exact le_trans (by linarith) (le_max_left _ _)
    | succ k' =>
      set k := k' + 1
      have hk : 0 < k := by omega
      have hk_r : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr hk
      have hfreud := freudenthal_cut_degen hn P hk r
      let Lext : Fin (n + 1) → ℕ := fun s => if h : s.1 < n then r ⟨s.1, h⟩ + k else 1
      have hLext_pos : ∀ j : Fin (n + 1), j ≠ Fin.last n → 0 < Lext j := fun j hj => by
        have hlt : j.1 < n := lt_of_le_of_ne (Nat.le_of_lt_succ j.2) (fun h => hj (Fin.ext h))
        simp only [Lext, dif_pos hlt]; omega
      have hP_le := eval_polyMulKObj_le_polyProfile P (Fin.last n) Lext hLext_pos
      let t : Fin (n + 1) → ℝ := fun s => ((Lext s : ℝ)) / ((k : ℝ) * N)
      have ht_pos : ∀ j : Fin (n + 1), 0 < t j := fun j => by
        dsimp only [t, Lext]
        split_ifs
        · exact div_pos (by positivity) (mul_pos hk_r hN)
        · exact div_pos (by norm_num) (mul_pos hk_r hN)
      have hsc := polyProfile_scale P (Fin.last n) (fun j _ => ht_pos j) (mul_pos hk_r hN)
      have hkt : (fun j : Fin (n + 1) => ((k : ℝ) * N) * t j) = fun j => (Lext j : ℝ) := by
        funext j; dsimp only [t]; field_simp [hk_r.ne', hN.ne']
      rw [hkt] at hsc
      have hQ := le_qProfile hn P hD hℓ t ht_pos
      have hlog_fac := freudenthal_log_factorial_bound k hk
      have hlin_t : ∑ i : Fin n, ℓ i * t i.castSucc =
          ((∑ i : Fin n, (ℓ i / N) * (r i : ℝ)) + (k : ℝ) * ((∑ i : Fin n, ℓ i) / N)) / (k : ℝ) := by
        have hterm : ∀ i : Fin n, ℓ i * t i.castSucc = ((ℓ i / N) * (r i : ℝ) + (k : ℝ) * (ℓ i / N)) / (k : ℝ) := by
          intro i; dsimp only [t, Lext]; rw [dif_pos (by simp : i.castSucc.1 < n)]
          have hi : (⟨i.castSucc.1, by simp⟩ : Fin n) = i := Fin.ext rfl
          rw [hi]; push_cast; field_simp [hk_r.ne', hN.ne']
        simp_rw [hterm, ← Finset.sum_div, Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.sum_div]
      have hlog_mul : Real.log ((k : ℝ) * N) = Real.log (k : ℝ) + Real.log N :=
        Real.log_mul hk_r.ne' hN.ne'
      have hbound_k : P.eval (homMulObj K (k + 1) r) - ∑ i : Fin n, (ℓ i / N) * (r i : ℝ) ≤
          (k : ℝ) * (P.scale * Real.log N + qProfile hn P ℓ + (∑ i : Fin n, ℓ i) / N) := by
        have h1 : P.eval (polyMulKObj K (Fin.last n) Lext) ≤
            polyProfile P (Fin.last n) t + P.scale * (Real.log (k : ℝ) + Real.log N) := by
          rw [← hlog_mul, ← hsc]; exact hP_le
        have h2 : (k : ℝ) * polyProfile P (Fin.last n) t ≤
            (k : ℝ) * qProfile hn P ℓ - (k : ℝ) * P.scale +
            (∑ i : Fin n, (ℓ i / N) * (r i : ℝ)) + (k : ℝ) * ((∑ i : Fin n, ℓ i) / N) := by
          have := mul_le_mul_of_nonneg_left hQ hk_r.le
          rw [hlin_t, mul_sub, mul_div_cancel₀ _ hk_r.ne'] at this
          linarith
        have h3 : (k : ℝ) * (P.scale * Real.log (k : ℝ)) - P.scale * Real.log (k.factorial : ℝ) ≤ (k : ℝ) * P.scale := by
          have := mul_le_mul_of_nonneg_left hlog_fac hD.le; linarith
        nlinarith
      set M := max 0 (P.scale * Real.log N + qProfile hn P ℓ + (∑ i : Fin n, ℓ i) / N)
      have hM0 : 0 ≤ M := le_max_left _ _
      have hM1 : P.scale * Real.log N + qProfile hn P ℓ + (∑ i : Fin n, ℓ i) / N ≤ M := le_max_right _ _
      dsimp only [homVal]
      rw [div_le_iff₀ (by positivity : (0 : ℝ) < ((k + 1 : ℕ) : ℝ))]
      push_cast
      nlinarith

private lemma homB_bddAbove {K : Type} [Field K] [Infinite K] {n : ℕ} (hn : 0 < n)
    (P : Price K (n + 1) (by omega)) (hD : 0 < P.scale)
    {f : Fin n → ℝ} (hf : ∀ i, 0 < f i) :
    BddAbove { y : ℝ | ∃ (m : ℕ) (_ : 0 < m) (r : Fin n → ℕ), y = homVal hn P m r f } := by
  refine ⟨max 0 (P.scale * Real.log 1 + qProfile hn P f + (∑ i : Fin n, f i) / 1), ?_⟩
  rintro y ⟨m, hm, r, rfl⟩
  have hf_eq : f = fun i => f i / 1 := funext fun i => by simp
  conv_lhs => rw [hf_eq]
  exact homVal_le_qProfile_upper hn P hD hf zero_lt_one hm r

private lemma homVal_le_homB {K : Type} [Field K] [Infinite K] {n : ℕ} (hn : 0 < n)
    (P : Price K (n + 1) (by omega)) (hD : 0 < P.scale)
    {f : Fin n → ℝ} (hf : ∀ i, 0 < f i) {m : ℕ} (hm : 0 < m) (r : Fin n → ℕ) :
    homVal hn P m r f ≤ homB hn P f :=
  le_csSup (homB_bddAbove hn P hD hf) ⟨m, hm, r, rfl⟩

private lemma homB_le {K : Type} [Field K] [Infinite K] {n : ℕ} (hn : 0 < n)
    (P : Price K (n + 1) (by omega)) (f : Fin n → ℝ) (C : ℝ)
    (hC : ∀ (m : ℕ), 0 < m → ∀ r : Fin n → ℕ, homVal hn P m r f ≤ C) :
    homB hn P f ≤ C := by
  refine csSup_le (homB_set_nonempty hn P f) ?_
  rintro y ⟨m, hm, r, rfl⟩; exact hC m hm r

private lemma homB_le_qProfile_upper {K : Type} [Field K] [Infinite K] {n : ℕ} (hn : 0 < n)
    (P : Price K (n + 1) (by omega)) (hD : 0 < P.scale)
    {ℓ : Fin n → ℝ} (hℓ : ∀ i, 0 < ℓ i) {N : ℝ} (hN : 0 < N)
    (hQnn : 0 ≤ P.scale * Real.log N + qProfile hn P ℓ) :
    homB hn P (fun i => ℓ i / N) ≤ P.scale * Real.log N + qProfile hn P ℓ + (∑ i : Fin n, ℓ i) / N := by
  refine homB_le hn P _ _ fun m hm r => ?_
  have hsum_nn : 0 ≤ (∑ i : Fin n, ℓ i) / N :=
    div_nonneg (Finset.sum_nonneg fun i _ => (hℓ i).le) hN.le
  have hmax : max 0 (P.scale * Real.log N + qProfile hn P ℓ + (∑ i : Fin n, ℓ i) / N) =
      P.scale * Real.log N + qProfile hn P ℓ + (∑ i : Fin n, ℓ i) / N :=
    max_eq_right (by linarith)
  rw [← hmax]
  exact homVal_le_qProfile_upper hn P hD hℓ hN hm r

/-! ### Glue homogenization and Grid cut lower bound -/

private lemma homMulObj_glue_kronPow {K : Type} [Field K] {n : ℕ} (hn : 0 < n)
    {k q : ℕ} (hk : 0 < k) (hq : 0 < q) (r : Fin n → ℕ) :
    MME.TensorObj.Restrict
      (kronPow (homMulObj K (k + 1) r) q)
      (homMulObj K (q * k + 1) (fun i => q * r i)) := by
  have hdeg_mul : ∀ s : Fin (n + 1), homDegAt (fun i => q * r i) s = q * homDegAt r s := fun s => by
    dsimp only [homDegAt]; split_ifs
    · rfl
    · rw [Finset.mul_sum]
  refine MME.TensorObj.Restrict.trans (ftypeTensor_kronPow_iso (by omega) _ q).1 ?_
  unfold homMulObj
  rw [ftypeTensor_restrict_iff]
  -- Glue `q` tuples of `HomDeg (k + 1) d` into one `HomDeg (q * k + 1) (q * d)`
  let glue (s : Fin (n + 1)) (α : Fin q → HomDeg (k + 1) (homDegAt r s)) :
      HomDeg (q * k + 1) (homDegAt (fun i => q * r i) s) :=
    ⟨fun j =>
      if hj : j.1 < q * k then
        let a : Fin q := ⟨j.1 / k, Nat.div_lt_of_lt_mul (lt_of_lt_of_eq hj (mul_comm q k))⟩
        let t : Fin k := ⟨j.1 % k, Nat.mod_lt j.1 hk⟩
        ⟨((α a).1 t.castSucc).1, by
          rw [hdeg_mul s]
          have h1 : ((α a).1 t.castSucc).1 ≤ homDegAt r s := by
            have := ((α a).1 t.castSucc).2; omega
          nlinarith⟩
      else
        ⟨∑ a : Fin q, ((α a).1 (Fin.last k)).1, by
          rw [hdeg_mul s]
          have h1 : ∑ a : Fin q, ((α a).1 (Fin.last k)).1 ≤ ∑ _a : Fin q, homDegAt r s :=
            Finset.sum_le_sum fun a _ => by have := ((α a).1 (Fin.last k)).2; omega
          simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul] at h1
          omega⟩, by
      rw [Fin.sum_univ_castSucc]
      dsimp only
      rw [dif_neg (by simp)]
      have hcast : (∑ j : Fin (q * k),
          ((if hj : j.castSucc.1 < q * k then
            (⟨((α ⟨j.castSucc.1 / k, Nat.div_lt_of_lt_mul (lt_of_lt_of_eq hj (mul_comm q k))⟩).1 (⟨j.castSucc.1 % k, Nat.mod_lt _ hk⟩ : Fin k).castSucc).1,
              by rw [hdeg_mul s]; have := ((α ⟨j.castSucc.1 / k, Nat.div_lt_of_lt_mul (lt_of_lt_of_eq hj (mul_comm q k))⟩).1 (⟨j.castSucc.1 % k, Nat.mod_lt _ hk⟩ : Fin k).castSucc).2; nlinarith⟩ : Fin (homDegAt (fun i => q * r i) s + 1))
          else
            (⟨∑ a : Fin q, ((α a).1 (Fin.last k)).1,
              by rw [hdeg_mul s]; have h1 : ∑ a : Fin q, ((α a).1 (Fin.last k)).1 ≤ ∑ _a : Fin q, homDegAt r s := Finset.sum_le_sum (fun a _ => by have := ((α a).1 (Fin.last k)).2; omega); simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul] at h1; omega⟩ : Fin (homDegAt (fun i => q * r i) s + 1)))).1) =
          ∑ a : Fin q, ∑ t : Fin k, ((α a).1 t.castSucc).1 := by
        have hsimpl : ∀ j : Fin (q * k),
            ((if hj : j.castSucc.1 < q * k then
              (⟨((α ⟨j.castSucc.1 / k, Nat.div_lt_of_lt_mul (lt_of_lt_of_eq hj (mul_comm q k))⟩).1 (⟨j.castSucc.1 % k, Nat.mod_lt _ hk⟩ : Fin k).castSucc).1,
                by rw [hdeg_mul s]; have := ((α ⟨j.castSucc.1 / k, Nat.div_lt_of_lt_mul (lt_of_lt_of_eq hj (mul_comm q k))⟩).1 (⟨j.castSucc.1 % k, Nat.mod_lt _ hk⟩ : Fin k).castSucc).2; nlinarith⟩ : Fin (homDegAt (fun i => q * r i) s + 1))
            else
              (⟨∑ a : Fin q, ((α a).1 (Fin.last k)).1,
                by rw [hdeg_mul s]; have h1 : ∑ a : Fin q, ((α a).1 (Fin.last k)).1 ≤ ∑ _a : Fin q, homDegAt r s := Finset.sum_le_sum (fun a _ => by have := ((α a).1 (Fin.last k)).2; omega); simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul] at h1; omega⟩ : Fin (homDegAt (fun i => q * r i) s + 1)))).1 =
            ((α ⟨j.1 / k, Nat.div_lt_of_lt_mul (lt_of_lt_of_eq j.2 (mul_comm q k))⟩).1 (⟨j.1 % k, Nat.mod_lt _ hk⟩ : Fin k).castSucc).1 := fun j => by
          rw [dif_pos (show j.castSucc.1 < q * k from j.2)]; rfl
        simp_rw [hsimpl]
        rw [← Equiv.sum_comp finProdFinEquiv, Fintype.sum_prod_type]
        refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun t _ => ?_
        have hval : (finProdFinEquiv (a, t)).1 = k * a.1 + t.1 := by
          simp [finProdFinEquiv]; ring
        have hdiv : (finProdFinEquiv (a, t)).1 / k = a.1 := by
          rw [hval, Nat.mul_add_div hk, Nat.div_eq_of_lt t.2, add_zero]
        have hmod : (finProdFinEquiv (a, t)).1 % k = t.1 := by
          rw [hval, Nat.mul_add_mod, Nat.mod_eq_of_lt t.2]
        have ha_eq : (⟨(finProdFinEquiv (a, t)).1 / k, Nat.div_lt_of_lt_mul (lt_of_lt_of_eq (finProdFinEquiv (a, t)).2 (mul_comm q k))⟩ : Fin q) = a :=
          Fin.ext hdiv
        have ht_eq : (⟨(finProdFinEquiv (a, t)).1 % k, Nat.mod_lt _ hk⟩ : Fin k) = t :=
          Fin.ext hmod
        rw [ha_eq, ht_eq]
      rw [hcast, ← Finset.sum_add_distrib, hdeg_mul s]
      have htot : ∀ a : Fin q, (∑ t : Fin k, ((α a).1 t.castSucc).1) + ((α a).1 (Fin.last k)).1 = homDegAt r s :=
        fun a => (Fin.sum_univ_castSucc (f := fun j : Fin (k + 1) => ((α a).1 j).1)).symm.trans (α a).2
      simp_rw [htot, Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul]⟩
  refine ⟨fun s α β => if β = glue s α then 1 else 0, fun x => ?_⟩
  rw [Finset.sum_eq_single (fun s => glue s (x s))]
  · simp only [↓reduceIte, Finset.prod_const_one, mul_one]
    have hiff : (∀ a : Fin q, ∀ j : Fin (k + 1),
        (((x (Fin.last n) a).1 j).1 = ∑ i : Fin n, ((x i.castSucc a).1 j).1)) ↔
        (∀ j : Fin (q * k + 1), ((glue (Fin.last n) (x (Fin.last n))).1 j).1 =
          ∑ i : Fin n, ((glue i.castSucc (x i.castSucc)).1 j).1) := by
      constructor
      · intro h j
        dsimp only [glue]
        by_cases hj : j.1 < q * k
        · simp only [dif_pos hj]; exact h _ _
        · simp only [dif_neg hj]; rw [Finset.sum_comm]; exact Finset.sum_congr rfl fun a _ => h a (Fin.last k)
      · intro h a j
        by_cases hj : j = Fin.last k
        · subst hj
          have hlt_eq : ∀ t : Fin k, ((x (Fin.last n) a).1 t.castSucc).1 =
              ∑ i : Fin n, ((x i.castSucc a).1 t.castSucc).1 := by
            intro t
            let j0 : Fin (q * k + 1) := (finProdFinEquiv (a, t)).castSucc
            have hj0 : j0.1 < q * k := (finProdFinEquiv (a, t)).2
            have hstep := h j0
            dsimp only [glue] at hstep
            simp only [dif_pos hj0] at hstep
            have hval : j0.1 = k * a.1 + t.1 := by
              change (finProdFinEquiv (a, t)).1 = k * a.1 + t.1
              simp [finProdFinEquiv]; ring
            have ha_eq : (⟨j0.1 / k, Nat.div_lt_of_lt_mul (lt_of_lt_of_eq hj0 (mul_comm q k))⟩ : Fin q) = a := by
              apply Fin.ext; change j0.1 / k = a.1
              rw [hval, Nat.mul_add_div hk, Nat.div_eq_of_lt t.2, add_zero]
            have ht_eq : (⟨j0.1 % k, Nat.mod_lt _ hk⟩ : Fin k) = t := by
              apply Fin.ext; change j0.1 % k = t.1
              rw [hval, Nat.mul_add_mod, Nat.mod_eq_of_lt t.2]
            simpa [ha_eq, ht_eq] using hstep
          have htot_last := (x (Fin.last n) a).2.trans (homDegAt_last r)
          rw [Fin.sum_univ_castSucc] at htot_last
          have htot_i : ∀ i : Fin n, (∑ t : Fin k, ((x i.castSucc a).1 t.castSucc).1) +
              ((x i.castSucc a).1 (Fin.last k)).1 = r i := fun i => by
            have := (x i.castSucc a).2.trans (homDegAt_castSucc r i); rw [Fin.sum_univ_castSucc] at this; exact this
          have hsum_i : (∑ t : Fin k, ∑ i : Fin n, ((x i.castSucc a).1 t.castSucc).1) +
              ∑ i : Fin n, ((x i.castSucc a).1 (Fin.last k)).1 = ∑ i : Fin n, r i := by
            rw [Finset.sum_comm, ← Finset.sum_add_distrib]
            exact Finset.sum_congr rfl fun i _ => htot_i i
          simp_rw [hlt_eq] at htot_last
          omega
        · have hlt : j.1 < k := lt_of_le_of_ne (Nat.le_of_lt_succ j.2) (fun heq => hj (Fin.ext heq))
          let t : Fin k := ⟨j.1, hlt⟩
          let j0 : Fin (q * k + 1) := (finProdFinEquiv (a, t)).castSucc
          have hj0 : j0.1 < q * k := (finProdFinEquiv (a, t)).2
          have hstep := h j0
          dsimp only [glue] at hstep
          simp only [dif_pos hj0] at hstep
          have hval : j0.1 = k * a.1 + t.1 := by
            change (finProdFinEquiv (a, t)).1 = k * a.1 + t.1
            simp [finProdFinEquiv]; ring
          have ha_eq : (⟨j0.1 / k, Nat.div_lt_of_lt_mul (lt_of_lt_of_eq hj0 (mul_comm q k))⟩ : Fin q) = a := by
            apply Fin.ext; change j0.1 / k = a.1
            rw [hval, Nat.mul_add_div hk, Nat.div_eq_of_lt t.2, add_zero]
          have ht_eq : (⟨j0.1 % k, Nat.mod_lt _ hk⟩ : Fin k).castSucc = j := by
            apply Fin.ext; change j0.1 % k = j.1
            rw [hval, Nat.mul_add_mod, Nat.mod_eq_of_lt t.2]
          simpa [ha_eq, ht_eq] using hstep
    by_cases hall : ∀ a : Fin q, ∀ j : Fin (k + 1),
        (((x (Fin.last n) a).1 j).1 = ∑ i : Fin n, ((x i.castSucc a).1 j).1)
    · rw [if_pos (hiff.mp hall)]
      exact Finset.prod_eq_one fun a _ => if_pos (hall a)
    · rw [if_neg (fun h => hall (hiff.mpr h))]
      push Not at hall; obtain ⟨a₀, j₀, hj₀⟩ := hall
      exact Finset.prod_eq_zero (Finset.mem_univ a₀) (if_neg (fun h => hj₀ (h j₀)))
  · intro β _ hne
    have hex : ∃ s, β s ≠ glue s (x s) := by
      by_contra hall; push Not at hall; exact hne (funext hall)
    obtain ⟨s₀, hs₀⟩ := hex
    rw [Finset.prod_eq_zero (Finset.mem_univ s₀) (if_neg hs₀), mul_zero]
  · intro h; exact absurd (Finset.mem_univ _) h

private lemma div_k_le_homB {K : Type} [Field K] [Infinite K] {n : ℕ} (hn : 0 < n)
    (P : Price K (n + 1) (by omega)) (hD : 0 < P.scale)
    {f : Fin n → ℝ} (hf : ∀ i, 0 < f i) {k : ℕ} (hk : 0 < k) (r : Fin n → ℕ) :
    (P.eval (homMulObj K (k + 1) r) - ∑ i : Fin n, f i * (r i : ℝ)) / (k : ℝ) ≤ homB hn P f := by
  set V := P.eval (homMulObj K (k + 1) r) - ∑ i : Fin n, f i * (r i : ℝ)
  have hlim : Tendsto (fun q : ℕ => ((q : ℝ) * V) / ((q * k + 1 : ℕ) : ℝ)) atTop (𝓝 (V / (k : ℝ))) := by
    have h1 : Tendsto (fun q : ℕ => V / ((k : ℝ) + 1 / (q : ℝ))) atTop (𝓝 (V / ((k : ℝ) + 0))) :=
      tendsto_const_nhds.div (tendsto_const_nhds.add (tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop))
        (by positivity)
    rw [add_zero] at h1
    refine h1.congr' ?_
    filter_upwards [eventually_ge_atTop 1] with q hq
    have hq_r : (0 : ℝ) < (q : ℝ) := Nat.cast_pos.mpr hq
    have hk_r : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr hk
    push_cast
    field_simp [hq_r.ne', (by positivity : (q : ℝ) * (k : ℝ) + 1 ≠ 0)]
  refine le_of_tendsto hlim ?_
  filter_upwards [eventually_ge_atTop 1] with q hq
  have hrest := homMulObj_glue_kronPow (K := K) hn hk hq r
  have hpow_ne : (kronPow (homMulObj K (k + 1) r) q).t ≠ 0 := by
    have hiso := ftypeTensor_kronPow_iso (by omega : 0 < n + 1)
      (I := fun s => HomDeg (k + 1) (homDegAt r s))
      (fun α => if ∀ j : Fin (k + 1), ((α (Fin.last n)).1 j).1 = ∑ i : Fin n, ((α i.castSucc).1 j).1 then (1 : K) else 0) q
    intro h0; unfold homMulObj at h0; obtain ⟨g, hg⟩ := hiso.2
    rw [h0, map_zero] at hg
    have hnz : (ftypeTensor K (fun s => Fin q → HomDeg (k + 1) (homDegAt r s))
        (fun x => ∏ a : Fin q, if ∀ j : Fin (k + 1), ((x (Fin.last n) a).1 j).1 = ∑ i : Fin n, ((x i.castSucc a).1 j).1 then (1 : K) else 0)).t ≠ 0 := by
      rw [ftypeTensor_ne_zero_iff]
      refine ⟨fun s _ => homDegZero (by omega) (homDegAt r s), ?_⟩
      refine Finset.prod_ne_zero_iff.mpr fun _ _ => ?_
      rw [if_pos]
      · exact one_ne_zero
      · intro j; by_cases hj : j = 0
        · subst hj; simp [homDegZero, homDegAt_last, homDegAt_castSucc]
        · simp [homDegZero, hj]
    exact hnz hg.symm
  have hmono := pb_eval_mono P hrest hpow_ne
  rw [pb_eval_kronPow P q (homMulObj_ne_zero (by omega) r)] at hmono
  have hle_B := homVal_le_homB hn P hD hf (by omega : 0 < q * k + 1) (fun i => q * r i)
  dsimp only [homVal] at hle_B
  have hlin : ∑ i : Fin n, f i * ((q * r i : ℕ) : ℝ) = (q : ℝ) * ∑ i : Fin n, f i * (r i : ℝ) := by
    rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun i _ => by push_cast; ring
  rw [hlin] at hle_B
  have hnum : (q : ℝ) * V ≤ P.eval (homMulObj K (q * k + 1) (fun i => q * r i)) - (q : ℝ) * ∑ i : Fin n, f i * (r i : ℝ) := by
    dsimp only [V]; linarith
  exact (div_le_div_of_nonneg_right hnum (by positivity)).trans hle_B

private def gridBlock {K_grid k : ℕ} (S : { S : Finset (Fin K_grid) // S.card = k }) (a : Fin k) : ℕ :=
  let e := S.1.orderEmbOfFin S.2
  if h : a.1 = 0 then (e a).1
  else (e a).1 - (e ⟨a.1 - 1, by omega⟩).1 - 1

private lemma gridBlock_prefix {K_grid k : ℕ} (S : { S : Finset (Fin K_grid) // S.card = k }) (a : Fin k) :
    (S.1.orderEmbOfFin S.2 a).1 = a.1 + ∑ j : Fin k, if j.1 ≤ a.1 then gridBlock S j else 0 := by
  let e := S.1.orderEmbOfFin S.2
  induction ha : a.1 generalizing a with
  | zero =>
    have hsum : (∑ j : Fin k, if j.1 ≤ 0 then gridBlock S j else 0) = gridBlock S a := by
      rw [Finset.sum_eq_single a]
      · simp [ha]
      · intro j _ hj; rw [if_neg]; intro hle; apply hj; apply Fin.ext; omega
      · intro h; exact absurd (Finset.mem_univ _) h
    rw [hsum]; simp [gridBlock, ha]
  | succ m ih =>
    let a' : Fin k := ⟨m, by omega⟩
    have hprev := ih a' rfl
    have hlt : (e a').1 < (e a).1 := e.strictMono (show a' < a by simp [Fin.lt_def, a', ha])
    have hstep : (∑ j : Fin k, if j.1 ≤ m + 1 then gridBlock S j else 0) =
        (∑ j : Fin k, if j.1 ≤ a'.1 then gridBlock S j else 0) + gridBlock S a := by
      have hadd : ∀ j : Fin k,
          (if j.1 ≤ m + 1 then gridBlock S j else 0) =
          (if j.1 ≤ a'.1 then gridBlock S j else 0) + (if j = a then gridBlock S a else 0) := by
        intro j; dsimp only [a']
        by_cases h1 : j.1 ≤ m
        · have hne : j ≠ a := fun h => by subst h; omega
          simp [h1, hne, show j.1 ≤ m + 1 by omega]
        · by_cases h2 : j = a
          · subst h2; simp [ha]
          · have hnot : ¬ j.1 ≤ m + 1 := by intro hle; apply h2; apply Fin.ext; omega
            simp [h1, h2, hnot]
      simp_rw [hadd]; rw [Finset.sum_add_distrib, Finset.sum_ite_eq' Finset.univ a, if_pos (Finset.mem_univ _)]
    rw [hstep]
    have hgb : gridBlock S a = (e a).1 - (e a').1 - 1 := by
      dsimp only [gridBlock]; rw [dif_neg (by omega)]
      have hsub : (⟨a.1 - 1, by omega⟩ : Fin k) = a' := Fin.ext (by dsimp only [a']; omega)
      rw [hsub]
    dsimp only [e, a'] at hlt hgb hprev hstep ⊢
    omega

private lemma gridBlock_sum_le {K_grid k : ℕ} (hk : 0 < k) (hKk : k ≤ K_grid)
    (S : { S : Finset (Fin K_grid) // S.card = k }) :
    ∑ a : Fin k, gridBlock S a ≤ K_grid - k := by
  let amax : Fin k := ⟨k - 1, by omega⟩
  have hp := gridBlock_prefix S amax
  have hall : (∑ j : Fin k, if j.1 ≤ amax.1 then gridBlock S j else 0) = ∑ j : Fin k, gridBlock S j :=
    Finset.sum_congr rfl fun j _ => if_pos (by dsimp only [amax]; omega)
  rw [hall] at hp
  have hlt : (S.1.orderEmbOfFin S.2 amax).1 < K_grid := (S.1.orderEmbOfFin S.2 amax).2
  dsimp only [amax] at hp
  omega

private lemma gridBlock_injective {K_grid k : ℕ}
    {S₁ S₂ : { S : Finset (Fin K_grid) // S.card = k }}
    (h : gridBlock S₁ = gridBlock S₂) : S₁ = S₂ := by
  apply Subtype.ext
  have he : S₁.1.orderEmbOfFin S₁.2 = S₂.1.orderEmbOfFin S₂.2 := by
    ext a
    rw [gridBlock_prefix S₁ a, gridBlock_prefix S₂ a, h]
  have h1 : S₁.1 = Finset.image (S₁.1.orderEmbOfFin S₁.2) Finset.univ := by
    ext x; simp
  have h2 : S₂.1 = Finset.image (S₂.1.orderEmbOfFin S₂.2) Finset.univ := by
    ext x; simp
  rw [h1, h2, he]

private def gridEmb {n k K_grid : ℕ} (hk : 0 < k) (hKk : k ≤ K_grid) (L : Fin n → ℕ)
    (s : Fin (n + 1))
    (y : { S : Finset (Fin K_grid) // S.card = k } ×
      (Fin k → Fin (if h : s.1 < n then L ⟨s.1, h⟩ else ∑ i : Fin n, L i))) :
    HomDeg (k + 1) (homDegAt (fun i => K_grid * L i) s) :=
  let Ldim : ℕ := if h : s.1 < n then L ⟨s.1, h⟩ else ∑ i : Fin n, L i
  have hdeg_eq : homDegAt (fun i => K_grid * L i) s = K_grid * Ldim := by
    dsimp only [homDegAt, Ldim]; split_ifs
    · rfl
    · rw [Finset.mul_sum]
  let pref : Fin k → ℕ := fun a => gridBlock y.1 a * Ldim + (y.2 a).1
  have hpref_sum : ∑ a : Fin k, pref a ≤ K_grid * Ldim := by
    calc ∑ a : Fin k, (gridBlock y.1 a * Ldim + (y.2 a).1)
        = (∑ a : Fin k, gridBlock y.1 a) * Ldim + ∑ a : Fin k, (y.2 a).1 := by
          rw [Finset.sum_add_distrib, Finset.sum_mul]
      _ ≤ (K_grid - k) * Ldim + ∑ _a : Fin k, Ldim := by
          refine Nat.add_le_add (Nat.mul_le_mul_right _ (gridBlock_sum_le hk hKk y.1))
            (Finset.sum_le_sum fun a _ => (y.2 a).2.le)
      _ = (K_grid - k + k) * Ldim := by
          simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul]; ring
      _ = K_grid * Ldim := by rw [Nat.sub_add_cancel hKk]
  ⟨fun j =>
    if hj : j.1 < k then
      ⟨pref ⟨j.1, hj⟩, by
        rw [hdeg_eq]
        have h1 : pref ⟨j.1, hj⟩ ≤ ∑ a : Fin k, pref a :=
          Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_univ _)
        omega⟩
    else
      ⟨K_grid * Ldim - ∑ a : Fin k, pref a, by rw [hdeg_eq]; omega⟩, by
    rw [Fin.sum_univ_castSucc]
    simp only [Fin.val_castSucc, Fin.is_lt, ↓reduceDIte, Fin.val_last, lt_irrefl]
    exact (Nat.add_sub_of_le hpref_sum).trans hdeg_eq.symm⟩

private def gridWIn {n k : ℕ} (K_grid : ℕ) (L : Fin n → ℕ) (i : Fin n) {d : ℕ} (α : HomDeg (k + 1) d) : ℕ :=
  ∑ a : Fin k, ∑ p ∈ Finset.Ico 1 K_grid, (2 * (α.1 a.castSucc).1 + 1 - 2 * p * L i)

private def gridWOut {n k : ℕ} (K_grid : ℕ) (L : Fin n → ℕ) {d : ℕ} (γ : HomDeg (k + 1) d) : ℕ :=
  ∑ a : Fin k, ∑ p ∈ Finset.Ico 1 K_grid, (2 * (γ.1 a.castSucc).1 + n - 2 * p * (∑ i : Fin n, L i))

private lemma grid_cut_wt_le_and_eq_iff {n k K_grid : ℕ} (hn : 0 < n) (hk : 0 < k) (hKk : k ≤ K_grid)
    (L : Fin n → ℕ) (hL : ∀ i : Fin n, 0 < L i)
    (x : ∀ s : Fin (n + 1), { S : Finset (Fin K_grid) // S.card = k } ×
      (Fin k → Fin (if h : s.1 < n then L ⟨s.1, h⟩ else ∑ i : Fin n, L i)))
    (hm : ∀ j : Fin (k + 1), ((gridEmb hk hKk L (Fin.last n) (x (Fin.last n))).1 j).1 =
        ∑ i : Fin n, ((gridEmb hk hKk L i.castSucc (x i.castSucc)).1 j).1) :
    gridWOut K_grid L (gridEmb hk hKk L (Fin.last n) (x (Fin.last n))) ≤
      ∑ i : Fin n, gridWIn K_grid L i (gridEmb hk hKk L i.castSucc (x i.castSucc)) ∧
    ((∑ i : Fin n, gridWIn K_grid L i (gridEmb hk hKk L i.castSucc (x i.castSucc))) =
      gridWOut K_grid L (gridEmb hk hKk L (Fin.last n) (x (Fin.last n))) ↔
      (∀ s : Fin (n + 1), (x s).1 = (x (Fin.last n)).1) ∧
      (∀ a : Fin k, ((x (Fin.last n)).2 a).1 = ∑ i : Fin n, ((x i.castSucc).2 a).1)) := by
  have : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
  let Ldim (s : Fin (n + 1)) : ℕ := if h : s.1 < n then L ⟨s.1, h⟩ else ∑ i : Fin n, L i
  have hemb_cast : ∀ (s : Fin (n + 1)) (a : Fin k),
      ((gridEmb hk hKk L s (x s)).1 a.castSucc).1 = gridBlock (x s).1 a * Ldim s + ((x s).2 a).1 := fun s a => by
    dsimp only [gridEmb, Ldim]; simp [Fin.is_lt]
  have hLlast : Ldim (Fin.last n) = ∑ i : Fin n, L i := by simp [Ldim]
  have hLcast : ∀ i : Fin n, Ldim i.castSucc = L i := fun i => by simp [Ldim, i.2]
  have hemb_i : ∀ (i : Fin n) (a : Fin k),
      ((gridEmb hk hKk L i.castSucc (x i.castSucc)).1 a.castSucc).1 =
        gridBlock (x i.castSucc).1 a * L i + ((x i.castSucc).2 a).1 := fun i a =>
    (hemb_cast i.castSucc a).trans (congrArg (fun d => gridBlock (x i.castSucc).1 a * d + ((x i.castSucc).2 a).1) (hLcast i))
  have hterm_le : ∀ (a : Fin k) (p : ℕ),
      (2 * ((gridEmb hk hKk L (Fin.last n) (x (Fin.last n))).1 a.castSucc).1 + n - 2 * p * (∑ i : Fin n, L i)) ≤
      ∑ i : Fin n, (2 * ((gridEmb hk hKk L i.castSucc (x i.castSucc)).1 a.castSucc).1 + 1 - 2 * p * L i) := by
    intro a p
    have hsum1 : ∑ i : Fin n, (2 * ((gridEmb hk hKk L i.castSucc (x i.castSucc)).1 a.castSucc).1 + 1) =
        2 * ((gridEmb hk hKk L (Fin.last n) (x (Fin.last n))).1 a.castSucc).1 + n := by
      rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← hm a.castSucc, Finset.sum_const,
        Finset.card_univ, Fintype.card_fin, smul_eq_mul, mul_one]
    have hsum2 : ∑ i : Fin n, (2 * p * L i) = 2 * p * (∑ i : Fin n, L i) := by rw [← Finset.mul_sum]
    rw [← hsum1, ← hsum2]; exact nat_sub_sum_le Finset.univ _ _
  have hblock_lt : ∀ (S : { S : Finset (Fin K_grid) // S.card = k }) (a : Fin k), gridBlock S a < K_grid := fun S a => by
    have hle := gridBlock_sum_le hk hKk S
    have h1 : gridBlock S a ≤ ∑ b : Fin k, gridBlock S b :=
      Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_univ a)
    omega
  constructor
  · dsimp only [gridWOut, gridWIn]
    conv_rhs => rw [Finset.sum_comm]
    refine Finset.sum_le_sum fun a _ => ?_
    conv_rhs => rw [Finset.sum_comm]
    exact Finset.sum_le_sum fun p _ => hterm_le a p
  · constructor
    · intro hweq
      have hsum_eq : (∑ a : Fin k, ∑ p ∈ Finset.Ico 1 K_grid,
            (2 * ((gridEmb hk hKk L (Fin.last n) (x (Fin.last n))).1 a.castSucc).1 + n - 2 * p * (∑ i : Fin n, L i))) =
          ∑ a : Fin k, ∑ p ∈ Finset.Ico 1 K_grid,
            ∑ i : Fin n, (2 * ((gridEmb hk hKk L i.castSucc (x i.castSucc)).1 a.castSucc).1 + 1 - 2 * p * L i) := by
        change gridWOut K_grid L (gridEmb hk hKk L (Fin.last n) (x (Fin.last n))) = _
        rw [← hweq]; dsimp only [gridWIn]
        rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun a _ => ?_; rw [Finset.sum_comm]
      have heq_a := (Finset.sum_eq_sum_iff_of_le (fun a _ => Finset.sum_le_sum fun p _ => hterm_le a p)).mp hsum_eq
      have heq_ap : ∀ (a : Fin k) (p : ℕ), p ∈ Finset.Ico 1 K_grid →
          (∀ i : Fin n, gridBlock (x i.castSucc).1 a < p) ∨
          (∀ i : Fin n, p ≤ gridBlock (x i.castSucc).1 a) := by
        intro a p hp
        have hstep := (Finset.sum_eq_sum_iff_of_le (fun q _ => hterm_le a q)).mp (heq_a a (Finset.mem_univ a)) p hp
        have hsum1 : ∑ i : Fin n, (2 * ((gridEmb hk hKk L i.castSucc (x i.castSucc)).1 a.castSucc).1 + 1) =
            2 * ((gridEmb hk hKk L (Fin.last n) (x (Fin.last n))).1 a.castSucc).1 + n := by
          rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← hm a.castSucc, Finset.sum_const,
            Finset.card_univ, Fintype.card_fin, smul_eq_mul, mul_one]
        have hsum2 : ∑ i : Fin n, (2 * p * L i) = 2 * p * (∑ i : Fin n, L i) := by rw [← Finset.mul_sum]
        rw [← hsum1, ← hsum2] at hstep
        have hiff := (nat_sub_sum_eq_iff Finset.univ _ _ (fun i _ => by rw [mul_assoc]; omega)).mp hstep
        have hdiv : ∀ i : Fin n,
            (2 * ((gridEmb hk hKk L i.castSucc (x i.castSucc)).1 a.castSucc).1 + 1 < 2 * p * L i ↔
              gridBlock (x i.castSucc).1 a < p) ∧
            (2 * p * L i < 2 * ((gridEmb hk hKk L i.castSucc (x i.castSucc)).1 a.castSucc).1 + 1 ↔
              p ≤ gridBlock (x i.castSucc).1 a) := by
          intro i; rw [hemb_i i a]
          have hrem : ((x i.castSucc).2 a).1 < L i := lt_of_lt_of_eq ((x i.castSucc).2 a).2 (hLcast i)
          have hpos := hL i
          constructor
          · constructor
            · intro hlt; by_contra hge; push Not at hge
              have : p * L i ≤ gridBlock (x i.castSucc).1 a * L i := Nat.mul_le_mul_right _ hge; nlinarith
            · intro hlt
              have : (gridBlock (x i.castSucc).1 a + 1) * L i ≤ p * L i := Nat.mul_le_mul_right _ hlt; nlinarith
          · constructor
            · intro hlt; by_contra hge; push Not at hge
              have : (gridBlock (x i.castSucc).1 a + 1) * L i ≤ p * L i := Nat.mul_le_mul_right _ hge; nlinarith
            · intro hge
              have : p * L i ≤ gridBlock (x i.castSucc).1 a * L i := Nat.mul_le_mul_right _ hge; nlinarith
        rcases hiff with h1 | h2
        · left; intro i; exact (hdiv i).1.mp (h1 i (Finset.mem_univ i))
        · right; intro i; exact (hdiv i).2.mp (h2 i (Finset.mem_univ i))
      let S₀ := (x (⟨0, hn⟩ : Fin n).castSucc).1
      have hblock_in : ∀ (i : Fin n) (a : Fin k), gridBlock (x i.castSucc).1 a = gridBlock S₀ a := by
        intro i a; by_contra hne
        rcases lt_or_gt_of_ne hne with hlt | hgt
        · have hp : gridBlock (x i.castSucc).1 a + 1 ∈ Finset.Ico 1 K_grid := by
            rw [Finset.mem_Ico]; exact ⟨by omega, hblock_lt S₀ a |>.trans_le' (by omega)⟩
          rcases heq_ap a _ hp with h1 | h2
          · have h0 := h1 ⟨0, hn⟩; change gridBlock S₀ a < _ at h0; omega
          · have := h2 i; omega
        · have hp : gridBlock S₀ a + 1 ∈ Finset.Ico 1 K_grid := by
            rw [Finset.mem_Ico]; exact ⟨by omega, hblock_lt (x i.castSucc).1 a |>.trans_le' (by omega)⟩
          rcases heq_ap a _ hp with h1 | h2
          · have := h1 i; omega
          · have h0 := h2 ⟨0, hn⟩; change _ ≤ gridBlock S₀ a at h0; omega
      have hS_in : ∀ i : Fin n, (x i.castSucc).1 = S₀ := fun i =>
        gridBlock_injective (funext fun a => hblock_in i a)
      have hlast_pair : ∀ a : Fin k,
          gridBlock (x (Fin.last n)).1 a = gridBlock S₀ a ∧
          ((x (Fin.last n)).2 a).1 = ∑ i : Fin n, ((x i.castSucc).2 a).1 := by
        intro a
        have hma := hm a.castSucc
        have hlhs : ((gridEmb hk hKk L (Fin.last n) (x (Fin.last n))).1 a.castSucc).1 =
            gridBlock (x (Fin.last n)).1 a * (∑ i : Fin n, L i) + ((x (Fin.last n)).2 a).1 :=
          (hemb_cast (Fin.last n) a).trans (congrArg (fun d => gridBlock (x (Fin.last n)).1 a * d + ((x (Fin.last n)).2 a).1) hLlast)
        rw [hlhs] at hma; simp_rw [hemb_i, hblock_in] at hma
        rw [Finset.sum_add_distrib, ← Finset.mul_sum] at hma
        let M := ∑ i : Fin n, L i
        let b1 := gridBlock (x (Fin.last n)).1 a
        let b2 := gridBlock S₀ a
        have hma' : b1 * M + ((x (Fin.last n)).2 a).1 = b2 * M + ∑ i : Fin n, ((x i.castSucc).2 a).1 := hma
        have hrem_last : ((x (Fin.last n)).2 a).1 < M := lt_of_lt_of_eq ((x (Fin.last n)).2 a).2 hLlast
        have hrem_sum : ∑ i : Fin n, ((x i.castSucc).2 a).1 < M :=
          Finset.sum_lt_sum_of_nonempty Finset.univ_nonempty fun i _ =>
            lt_of_lt_of_eq ((x i.castSucc).2 a).2 (hLcast i)
        have hb_eq : b1 = b2 := by
          by_contra hne
          rcases lt_or_gt_of_ne hne with hlt | hgt
          · have hmul : b1 * M + M ≤ b2 * M := by simpa [add_mul, one_mul] using Nat.mul_le_mul_right M hlt
            omega
          · have hmul : b2 * M + M ≤ b1 * M := by simpa [add_mul, one_mul] using Nat.mul_le_mul_right M hgt
            omega
        rw [hb_eq] at hma'; exact ⟨hb_eq, by omega⟩
      have hS_last : (x (Fin.last n)).1 = S₀ := gridBlock_injective (funext fun a => (hlast_pair a).1)
      refine ⟨fun s => ?_, fun a => (hlast_pair a).2⟩
      by_cases hs : s = Fin.last n
      · rw [hs]
      · have hlt : s.1 < n := lt_of_le_of_ne (Nat.le_of_lt_succ s.2) (fun h => hs (Fin.ext h))
        have hcast : (⟨s.1, hlt⟩ : Fin n).castSucc = s := Fin.ext rfl
        rw [← hcast, hS_in, hS_last]
    · rintro ⟨hS_all, _⟩
      dsimp only [gridWIn, gridWOut]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun a _ => ?_
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun p _ => ?_
      have hsum1 : ∑ i : Fin n, (2 * ((gridEmb hk hKk L i.castSucc (x i.castSucc)).1 a.castSucc).1 + 1) =
          2 * ((gridEmb hk hKk L (Fin.last n) (x (Fin.last n))).1 a.castSucc).1 + n := by
        rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← hm a.castSucc, Finset.sum_const,
          Finset.card_univ, Fintype.card_fin, smul_eq_mul, mul_one]
      have hsum2 : ∑ i : Fin n, (2 * p * L i) = 2 * p * (∑ i : Fin n, L i) := by rw [← Finset.mul_sum]
      rw [← hsum1, ← hsum2]; symm
      rw [nat_sub_sum_eq_iff Finset.univ _ _ (fun i _ => by rw [mul_assoc]; omega)]
      by_cases hbp : gridBlock (x (Fin.last n)).1 a < p
      · left; intro i _
        rw [hemb_i i a, hS_all i.castSucc]
        have hrem : ((x i.castSucc).2 a).1 < L i := lt_of_lt_of_eq ((x i.castSucc).2 a).2 (hLcast i)
        have hmul : gridBlock (x (Fin.last n)).1 a * L i + L i ≤ p * L i := by
          simpa [add_mul, one_mul] using Nat.mul_le_mul_right (L i) hbp
        have h2p : 2 * p * L i = 2 * (p * L i) := by ring
        omega
      · right; intro i _
        rw [hemb_i i a, hS_all i.castSucc]
        have hmul : p * L i ≤ gridBlock (x (Fin.last n)).1 a * L i := Nat.mul_le_mul_right (L i) (by omega)
        have h2p : 2 * p * L i = 2 * (p * L i) := by ring
        omega

private lemma grid_cut_degen {K : Type} [Field K] [Infinite K] {n : ℕ} (hn : 0 < n)
    (P : Price K (n + 1) (by omega)) {k K_grid : ℕ} (hk : 0 < k) (hKk : k ≤ K_grid)
    (L : Fin n → ℕ) (hL : ∀ i : Fin n, 0 < L i) :
    let Lext : Fin (n + 1) → ℕ := fun s => if h : s.1 < n then L ⟨s.1, h⟩ else 1
    P.scale * Real.log ((K_grid.choose k : ℕ) : ℝ) +
      (k : ℝ) * P.eval (polyMulKObj K (Fin.last n) Lext) ≤
      P.eval (homMulObj K (k + 1) (fun i => K_grid * L i)) := by
  intro Lext
  have : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
  let Ldim : Fin (n + 1) → ℕ := fun s => if h : s.1 < n then L ⟨s.1, h⟩ else ∑ i : Fin n, L i
  have hLdim_pos : ∀ s : Fin (n + 1), 0 < Ldim s := fun s => by
    dsimp only [Ldim]; split_ifs with hs
    · exact hL ⟨s.1, hs⟩
    · exact Finset.sum_pos (fun i _ => hL i) Finset.univ_nonempty
  let KSub := { S : Finset (Fin K_grid) // S.card = k }
  have hcard_KSub : Fintype.card KSub = K_grid.choose k := by
    let e : KSub ≃ Finset.powersetCard k (Finset.univ : Finset (Fin K_grid)) :=
      { toFun := fun ⟨S, hS⟩ => ⟨S, Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, hS⟩⟩
        invFun := fun ⟨S, hS⟩ => ⟨S, (Finset.mem_powersetCard.mp hS).2⟩
        left_inv := fun _ => rfl
        right_inv := fun _ => rfl }
    rw [Fintype.card_congr e, Fintype.card_coe, Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin]
  have hchoose_pos : 0 < K_grid.choose k := Nat.choose_pos hKk
  let I_tgt (s : Fin (n + 1)) : Type := KSub × (Fin k → Fin (Ldim s))
  let c_tgt (x : ∀ s : Fin (n + 1), I_tgt s) : K :=
    if (∀ s : Fin (n + 1), (x s).1 = (x (Fin.last n)).1) ∧
       (∀ a : Fin k, ((x (Fin.last n)).2 a).1 = ∑ i : Fin n, ((x i.castSucc).2 a).1)
    then 1 else 0
  let c_poly (x : ∀ s : Fin (n + 1), I_tgt s) : Polynomial K :=
    if ∀ j : Fin (k + 1), ((gridEmb hk hKk L (Fin.last n) (x (Fin.last n))).1 j).1 =
        ∑ i : Fin n, ((gridEmb hk hKk L i.castSucc (x i.castSucc)).1 j).1 then
      Polynomial.X ^ ((∑ i : Fin n, gridWIn K_grid L i (gridEmb hk hKk L i.castSucc (x i.castSucc))) -
        gridWOut K_grid L (gridEmb hk hKk L (Fin.last n) (x (Fin.last n))))
    else 0
  have hc0 : ∀ x, (c_poly x).eval 0 = c_tgt x := by
    intro x
    by_cases hm : ∀ j : Fin (k + 1), ((gridEmb hk hKk L (Fin.last n) (x (Fin.last n))).1 j).1 =
        ∑ i : Fin n, ((gridEmb hk hKk L i.castSucc (x i.castSucc)).1 j).1
    · dsimp only [c_poly, c_tgt]
      rw [if_pos hm, Polynomial.eval_pow, Polynomial.eval_X, zero_pow_eq]
      obtain ⟨hle, hiff⟩ := grid_cut_wt_le_and_eq_iff hn hk hKk L hL x hm
      refine if_congr ⟨fun h => hiff.mp (by omega), fun h => by rw [hiff.mpr h, Nat.sub_self]⟩ rfl rfl
    · dsimp only [c_poly, c_tgt]
      rw [if_neg hm, Polynomial.eval_zero, if_neg]
      rintro ⟨hS_all, hrem⟩
      apply hm; intro j
      have hcast_eq : ∀ a : Fin k, ((gridEmb hk hKk L (Fin.last n) (x (Fin.last n))).1 a.castSucc).1 =
          ∑ i : Fin n, ((gridEmb hk hKk L i.castSucc (x i.castSucc)).1 a.castSucc).1 := by
        intro a
        have hLlast : Ldim (Fin.last n) = ∑ i : Fin n, L i := by simp [Ldim]
        have hLcast : ∀ i : Fin n, Ldim i.castSucc = L i := fun i => by simp [Ldim, i.2]
        have hlhs : ((gridEmb hk hKk L (Fin.last n) (x (Fin.last n))).1 a.castSucc).1 =
            gridBlock (x (Fin.last n)).1 a * (∑ i : Fin n, L i) + ((x (Fin.last n)).2 a).1 := by
          dsimp only [gridEmb]; simp only [Fin.val_castSucc, Fin.is_lt, ↓reduceDIte]
          exact congrArg (fun d => gridBlock (x (Fin.last n)).1 a * d + ((x (Fin.last n)).2 a).1) hLlast
        have hrhs : ∀ i : Fin n, ((gridEmb hk hKk L i.castSucc (x i.castSucc)).1 a.castSucc).1 =
            gridBlock (x (Fin.last n)).1 a * L i + ((x i.castSucc).2 a).1 := fun i => by
          dsimp only [gridEmb]; simp only [Fin.val_castSucc, Fin.is_lt, ↓reduceDIte]
          rw [hS_all i.castSucc]
        rw [hlhs]; simp_rw [hrhs, Finset.sum_add_distrib, ← Finset.mul_sum, hrem a]
      by_cases hj : j = Fin.last k
      · subst hj
        have htot_last := (gridEmb hk hKk L (Fin.last n) (x (Fin.last n))).2.trans (homDegAt_last (fun i => K_grid * L i))
        rw [Fin.sum_univ_castSucc] at htot_last
        have htot_i : ∀ i : Fin n, (∑ a : Fin k, ((gridEmb hk hKk L i.castSucc (x i.castSucc)).1 a.castSucc).1) +
            ((gridEmb hk hKk L i.castSucc (x i.castSucc)).1 (Fin.last k)).1 = K_grid * L i := fun i => by
          have := (gridEmb hk hKk L i.castSucc (x i.castSucc)).2.trans (homDegAt_castSucc (fun j => K_grid * L j) i)
          rw [Fin.sum_univ_castSucc] at this; exact this
        have hsum_i : (∑ a : Fin k, ∑ i : Fin n, ((gridEmb hk hKk L i.castSucc (x i.castSucc)).1 a.castSucc).1) +
            ∑ i : Fin n, ((gridEmb hk hKk L i.castSucc (x i.castSucc)).1 (Fin.last k)).1 = ∑ i : Fin n, K_grid * L i := by
          rw [Finset.sum_comm, ← Finset.sum_add_distrib]
          exact Finset.sum_congr rfl fun i _ => htot_i i
        simp_rw [hcast_eq] at htot_last
        omega
      · have hlt : j.1 < k := lt_of_le_of_ne (Nat.le_of_lt_succ j.2) (fun h => hj (Fin.ext h))
        have hc : (⟨j.1, hlt⟩ : Fin k).castSucc = j := Fin.ext rfl
        rw [← hc]; exact hcast_eq ⟨j.1, hlt⟩
  have hS0 : Nonempty KSub := Fintype.card_pos_iff.mp (by rw [hcard_KSub]; exact hchoose_pos)
  obtain ⟨S_base⟩ := hS0
  have h0_nz : ∃ x, (c_poly x).eval 0 ≠ 0 := by
    refine ⟨fun s => (S_base, fun _ => ⟨0, hLdim_pos s⟩), ?_⟩
    rw [hc0 (fun s => (S_base, fun _ => ⟨0, hLdim_pos s⟩))]
    dsimp only [c_tgt]; rw [if_pos ⟨fun _ => rfl, fun _ => by simp⟩]
    exact one_ne_zero
  have hε_rest : ∀ ε : K, ε ≠ 0 →
      MME.TensorObj.Restrict (ftypeTensor K I_tgt (fun x => (c_poly x).eval ε))
        (homMulObj K (k + 1) (fun i => K_grid * L i)) := by
    intro ε hε
    unfold homMulObj
    rw [ftypeTensor_restrict_iff]
    refine ⟨fun s y z => if z = gridEmb hk hKk L s y then
        (if hs : s.1 < n then ε ^ gridWIn K_grid L ⟨s.1, hs⟩ z else (ε⁻¹) ^ gridWOut K_grid L z)
      else 0, fun x => ?_⟩
    rw [Finset.sum_eq_single (fun s => gridEmb hk hKk L s (x s))]
    · simp only [↓reduceIte]
      rw [Fin.prod_univ_castSucc, dif_neg (by simp : ¬ (Fin.last n).1 < n)]
      have hrest : (∏ i : Fin n,
          if hs : i.castSucc.1 < n then ε ^ gridWIn K_grid L ⟨i.castSucc.1, hs⟩ (gridEmb hk hKk L i.castSucc (x i.castSucc))
          else (ε⁻¹) ^ gridWOut K_grid L (gridEmb hk hKk L i.castSucc (x i.castSucc))) =
          ε ^ (∑ i : Fin n, gridWIn K_grid L i (gridEmb hk hKk L i.castSucc (x i.castSucc))) := by
        rw [← Finset.prod_pow_eq_pow_sum]
        refine Finset.prod_congr rfl fun i _ => ?_
        rw [dif_pos (by simp : i.castSucc.1 < n)]; rfl
      rw [hrest]
      by_cases hm : ∀ j : Fin (k + 1), ((gridEmb hk hKk L (Fin.last n) (x (Fin.last n))).1 j).1 =
          ∑ i : Fin n, ((gridEmb hk hKk L i.castSucc (x i.castSucc)).1 j).1
      · dsimp only [c_poly]
        rw [if_pos hm, if_pos hm, one_mul, Polynomial.eval_pow, Polynomial.eval_X]
        have hle := (grid_cut_wt_le_and_eq_iff hn hk hKk L hL x hm).1
        set A := ∑ i : Fin n, gridWIn K_grid L i (gridEmb hk hKk L i.castSucc (x i.castSucc))
        set B := gridWOut K_grid L (gridEmb hk hKk L (Fin.last n) (x (Fin.last n)))
        change ε ^ (A - B) = ε ^ A * (ε⁻¹) ^ B
        have hmul_pow : ε ^ (A - B) * ε ^ B = ε ^ A := by rw [← pow_add, Nat.sub_add_cancel hle]
        rw [← hmul_pow, mul_assoc, ← mul_pow, mul_inv_cancel₀ hε, one_pow, mul_one]
      · dsimp only [c_poly]; rw [if_neg hm, if_neg hm, Polynomial.eval_zero, zero_mul]
    · intro z _ hne
      have hex : ∃ s, z s ≠ gridEmb hk hKk L s (x s) := by
        by_contra hall; push Not at hall; exact hne (funext hall)
      obtain ⟨s₀, hs₀⟩ := hex
      rw [Finset.prod_eq_zero (Finset.mem_univ s₀) (if_neg hs₀), mul_zero]
    · intro h; exact absurd (Finset.mem_univ _) h
  -- Identify `ftypeTensor K I_tgt c_tgt` with `diagObj (choose K_grid k) ⊗ kronPow (polyMulKObj Lext) k`
  have htgt_iso : MME.TensorObj.Isomorphic
      (MME.TensorObj.kron (MME.TensorObj.diagObj K (n + 1) (K_grid.choose k))
        (kronPow (polyMulKObj K (Fin.last n) Lext) k))
      (ftypeTensor K I_tgt c_tgt) := by
    have h1 := polyMulKObj_last_iso_ftypeTensor (K := K) hn L hL
    have hpow : MME.TensorObj.Isomorphic (kronPow (polyMulKObj K (Fin.last n) Lext) k)
        (ftypeTensor K (fun s => Fin k → Fin (Ldim s))
          (fun α => if ∀ a : Fin k, (α (Fin.last n) a).1 = ∑ i : Fin n, (α i.castSucc a).1 then 1 else 0)) := by
      have hp : ∀ q : ℕ, MME.TensorObj.Isomorphic (kronPow (polyMulKObj K (Fin.last n) Lext) q)
          (kronPow (ftypeTensor K (fun s => Fin (Ldim s))
            (fun x => if (x (Fin.last n)).1 = ∑ i : Fin n, (x i.castSucc).1 then 1 else 0)) q) := by
        intro q
        induction q with
        | zero => exact MME.TensorObj.Isomorphic.refl _
        | succ m ih => exact kron_iso_congr ih h1
      refine (hp k).trans ((ftypeTensor_kronPow_iso (by omega) _ k).trans ?_)
      refine ftypeTensor_iso_of_equiv (fun _ => Equiv.refl _) _ _ fun α => ?_
      dsimp only [Equiv.refl_apply]
      by_cases hm : ∀ a : Fin k, (α (Fin.last n) a).1 = ∑ i : Fin n, (α i.castSucc a).1
      · rw [if_pos hm]; exact Finset.prod_eq_one fun a _ => if_pos (hm a)
      · rw [if_neg hm]; push Not at hm; obtain ⟨a₀, ha₀⟩ := hm
        exact Finset.prod_eq_zero (Finset.mem_univ a₀) (if_neg ha₀)
    refine (kron_iso_congr (diagObj_iso_ftypeTensor (by omega) (K_grid.choose k)) hpow).trans ?_
    refine (ftypeTensor_kron_iso _ _).trans ?_
    let eS : Fin (K_grid.choose k) ≃ KSub :=
      (finCongr hcard_KSub.symm).trans (Fintype.equivFin KSub).symm
    refine ftypeTensor_iso_of_equiv (fun s => Equiv.prodCongr eS (Equiv.refl _)) _ _ fun x => ?_
    dsimp only [c_tgt, Equiv.prodCongr_apply, Prod.map_apply, Equiv.refl_apply]
    have hS_iff : (∀ s : Fin (n + 1), (x s).1 = (x ⟨0, by omega⟩).1) ↔
        (∀ s : Fin (n + 1), eS (x s).1 = eS (x (Fin.last n)).1) :=
      ⟨fun h s => by rw [h s, h (Fin.last n)], fun h s => eS.injective (by rw [h s, h ⟨0, by omega⟩])⟩
    by_cases h1' : ∀ s : Fin (n + 1), (x s).1 = (x ⟨0, by omega⟩).1
    · rw [if_pos h1', one_mul]
      by_cases h2' : ∀ a : Fin k, ((x (Fin.last n)).2 a).1 = ∑ i : Fin n, ((x i.castSucc).2 a).1
      · rw [if_pos h2', if_pos ⟨hS_iff.mp h1', h2'⟩]
      · rw [if_neg h2', if_neg (fun ⟨_, hh⟩ => h2' hh)]
    · rw [if_neg h1', zero_mul, if_neg (fun ⟨hh, _⟩ => h1' (hS_iff.mpr hh))]
  -- Apply `ftypeTensor_poly_degen` and read off the price inequality
  have hdegen := ftypeTensor_poly_degen P c_poly (homMulObj K (k + 1) (fun i => K_grid * L i))
    (homMulObj_ne_zero (by omega) _) h0_nz hε_rest
  have hc0_eq : ftypeTensor K I_tgt (fun x => (c_poly x).eval 0) = ftypeTensor K I_tgt c_tgt := by
    congr 1; funext x; exact hc0 x
  rw [hc0_eq] at hdegen
  have hLext_pos : ∀ j : Fin (n + 1), j ≠ Fin.last n → 0 < Lext j := fun j hj => by
    have hlt : j.1 < n := lt_of_le_of_ne (Nat.le_of_lt_succ j.2) (fun h => hj (Fin.ext h))
    simp only [Lext, dif_pos hlt]; exact hL ⟨j.1, hlt⟩
  have hpoly_ne : (polyMulKObj K (Fin.last n) Lext).t ≠ 0 :=
    polyMulKObj_ne_zero (by omega) (Fin.last n) Lext hLext_pos
  have htgt_ne : (ftypeTensor K I_tgt c_tgt).t ≠ 0 := by
    rw [← hc0_eq, ftypeTensor_ne_zero_iff]; exact h0_nz
  have hkron_ne : (MME.TensorObj.kron (MME.TensorObj.diagObj K (n + 1) (K_grid.choose k))
      (kronPow (polyMulKObj K (Fin.last n) Lext) k)).t ≠ 0 := by
    intro h0; obtain ⟨f, hf⟩ := htgt_iso.2; rw [h0, map_zero] at hf; exact htgt_ne hf.symm
  have hpow_ne : (kronPow (polyMulKObj K (Fin.last n) Lext) k).t ≠ 0 := by
    intro h0; apply hkron_ne
    change MME.interchange _ (kronPow (polyMulKObj K (Fin.last n) Lext) k).t = 0
    rw [h0, map_zero]
  rw [← pb_eval_iso P htgt_iso hkron_ne htgt_ne,
    pb_eval_kron P (diagObj_ne_zero (by omega) hchoose_pos) hpow_ne,
    pb_eval_diag P hchoose_pos,
    pb_eval_kronPow P k hpoly_ne] at hdegen
  exact hdegen

private lemma homB_grid_comb_bound {D ε : ℝ} (hD : 0 < D) (hε : 0 < ε) :
    ∃ (k K_grid : ℕ), 0 < k ∧ k ≤ K_grid ∧
      1 - ε / (4 * D) ≤
        Real.log ((K_grid.choose k : ℕ) : ℝ) / (k : ℝ) + Real.log (k : ℝ) - Real.log (K_grid : ℝ) := by
  let m : ℕ := max 2 (⌈16 * D / ε⌉₊ + 1)
  have hm2 : 2 ≤ m := le_max_left _ _
  have hm_r : (2 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm2
  have hm_big : 16 * D / ε < (m : ℝ) := by
    have h1 : ⌈16 * D / ε⌉₊ + 1 ≤ m := le_max_right _ _
    have h2 : 16 * D / ε ≤ (⌈16 * D / ε⌉₊ : ℝ) := Nat.le_ceil _
    have h3 : ((⌈16 * D / ε⌉₊ : ℝ) + 1) ≤ (m : ℝ) := by exact_mod_cast h1
    linarith
  let k : ℕ := m ^ 2
  let K_grid : ℕ := k ^ 2
  have hk_eq : k = m * m := by dsimp only [k]; ring
  have hk_ge4 : 4 ≤ k := by nlinarith
  have hk_pos : 0 < k := by omega
  have hK_eq : K_grid = k * k := by dsimp only [K_grid]; ring
  have hKk : k ≤ K_grid := by nlinarith
  have hKsub_pos : 0 < K_grid - k := by have : k < K_grid := (by nlinarith); omega
  have hk_r : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr hk_pos
  have hK_r : (0 : ℝ) < (K_grid : ℝ) := by positivity
  refine ⟨k, K_grid, hk_pos, hKk, ?_⟩
  have hdesc : (K_grid - k) ^ k ≤ K_grid.descFactorial k := by
    have hdesc_eq : ∀ j : ℕ, j ≤ k → (K_grid - k) ^ j ≤ K_grid.descFactorial j := by
      intro j hj
      induction j with
      | zero => simp
      | succ j ih =>
        rw [pow_succ', Nat.descFactorial_succ]
        exact Nat.mul_le_mul (by omega) (ih (by omega))
    exact hdesc_eq k (le_refl k)
  have hfac_mul : k.factorial * K_grid.choose k = K_grid.descFactorial k :=
    (Nat.descFactorial_eq_factorial_mul_choose K_grid k).symm
  have hpow_le : ((K_grid - k : ℕ) : ℝ) ^ k ≤ (k.factorial : ℝ) * ((K_grid.choose k : ℕ) : ℝ) := by
    exact_mod_cast (hdesc.trans_eq hfac_mul.symm)
  have hlog_choose : (k : ℝ) * Real.log ((K_grid - k : ℕ) : ℝ) - Real.log (k.factorial : ℝ) ≤
      Real.log ((K_grid.choose k : ℕ) : ℝ) := by
    have h1 := Real.log_le_log (pow_pos (Nat.cast_pos.mpr hKsub_pos) k) hpow_le
    rw [Real.log_pow, Real.log_mul (Nat.cast_pos.mpr (Nat.factorial_pos k)).ne'
      (Nat.cast_pos.mpr (Nat.choose_pos hKk)).ne'] at h1
    linarith
  have hfac_low := grid_log_factorial_lower k hk_pos
  have hlog_k : Real.log (k : ℝ) ≤ 2 * (m : ℝ) := by
    have hk_sq : (k : ℝ) = (m : ℝ) ^ 2 := by dsimp only [k]; push_cast; rfl
    rw [hk_sq, Real.log_pow]
    have := Real.log_le_sub_one_of_pos (by linarith : (0 : ℝ) < (m : ℝ))
    push_cast; linarith
  have hlog_ratio : -(1 / ((k : ℝ) - 1)) ≤ Real.log (((K_grid - k : ℕ) : ℝ) / (K_grid : ℝ)) := by
    have hrat_eq : ((K_grid - k : ℕ) : ℝ) / (K_grid : ℝ) = ((k : ℝ) - 1) / (k : ℝ) := by
      rw [Nat.cast_sub hKk]; dsimp only [K_grid]; push_cast; field_simp [hk_r.ne']
    rw [hrat_eq, ← neg_neg (Real.log _), ← Real.log_inv, inv_div]
    have hk4 : (4 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk_ge4
    have h1 := Real.log_le_sub_one_of_pos (div_pos hk_r (by linarith : (0 : ℝ) < (k : ℝ) - 1))
    have h2 : (k : ℝ) / ((k : ℝ) - 1) - 1 = 1 / ((k : ℝ) - 1) := by
      field_simp [(by linarith : (k : ℝ) - 1 ≠ 0)]; ring
    linarith
  have hlog_sub : Real.log ((K_grid - k : ℕ) : ℝ) - Real.log (K_grid : ℝ) =
      Real.log (((K_grid - k : ℕ) : ℝ) / (K_grid : ℝ)) :=
    (Real.log_div (Nat.cast_pos.mpr hKsub_pos).ne' hK_r.ne').symm
  have hstep : 1 - (1 + 2 * (m : ℝ)) / (k : ℝ) - 1 / ((k : ℝ) - 1) ≤
      Real.log ((K_grid.choose k : ℕ) : ℝ) / (k : ℝ) + Real.log (k : ℝ) - Real.log (K_grid : ℝ) := by
    have hdiv_choose := div_le_div_of_nonneg_right hlog_choose hk_r.le
    rw [sub_div, mul_div_cancel_left₀ _ hk_r.ne'] at hdiv_choose
    have hdiv_fac : ((k : ℝ) - 1 - Real.log (k : ℝ)) / (k : ℝ) ≤
        Real.log (k : ℝ) - Real.log (k.factorial : ℝ) / (k : ℝ) := by
      have h1 : (k : ℝ) - 1 - Real.log (k : ℝ) ≤ (k : ℝ) * Real.log (k : ℝ) - Real.log (k.factorial : ℝ) := by
        linarith
      have h2 := div_le_div_of_nonneg_right h1 hk_r.le
      have h3 : ((k : ℝ) * Real.log (k : ℝ) - Real.log (k.factorial : ℝ)) / (k : ℝ) =
          Real.log (k : ℝ) - Real.log (k.factorial : ℝ) / (k : ℝ) := by
        rw [sub_div, mul_div_cancel_left₀ _ hk_r.ne']
      exact h2.trans_eq h3
    have h3 : 1 - (1 + 2 * (m : ℝ)) / (k : ℝ) ≤ ((k : ℝ) - 1 - Real.log (k : ℝ)) / (k : ℝ) := by
      have h1eq : (1 : ℝ) - (1 + 2 * (m : ℝ)) / (k : ℝ) = ((k : ℝ) - 1 - 2 * (m : ℝ)) / (k : ℝ) := by
        field_simp [hk_r.ne']; ring
      rw [h1eq]
      exact div_le_div_of_nonneg_right (by linarith) hk_r.le
    linarith
  have herr : (1 + 2 * (m : ℝ)) / (k : ℝ) + 1 / ((k : ℝ) - 1) ≤ ε / (4 * D) := by
    have hk_sq : (k : ℝ) = (m : ℝ) ^ 2 := by dsimp only [k]; push_cast; rfl
    have h1 : (1 + 2 * (m : ℝ)) / (k : ℝ) ≤ 3 / (m : ℝ) := by
      rw [hk_sq, div_le_div_iff₀ (by positivity) (by positivity)]; nlinarith
    have h2 : 1 / ((k : ℝ) - 1) ≤ 1 / (m : ℝ) := by
      rw [hk_sq, div_le_div_iff₀ (by nlinarith) (by positivity)]; nlinarith
    have h3 : 4 / (m : ℝ) ≤ ε / (4 * D) := by
      rw [div_le_div_iff₀ (by positivity) (by positivity)]
      have := (div_lt_iff₀ hε).mp hm_big; linarith
    have h4 : 3 / (m : ℝ) + 1 / (m : ℝ) = 4 / (m : ℝ) := by ring
    linarith
  linarith

private lemma homB_tendsto_qProfile {K : Type} [Field K] [Infinite K] {n : ℕ} (hn : 0 < n)
    (P : Price K (n + 1) (by omega)) (hD : 0 < P.scale)
    {ℓ : Fin n → ℝ} (hℓ : ∀ i, 0 < ℓ i) :
    Tendsto (fun N : ℕ => homB hn P (fun i => ℓ i / (N : ℝ)) - P.scale * Real.log (N : ℝ))
      atTop (𝓝 (qProfile hn P ℓ)) := by
  have : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
  rw [Metric.tendsto_atTop]
  intro ε hε
  have hlt_sup : qProfile hn P ℓ - P.scale - ε / 4 <
      sSup { y : ℝ | ∃ t : Fin (n + 1) → ℝ, (∀ j, 0 < t j) ∧
        y = polyProfile P (Fin.last n) t - ∑ i : Fin n, ℓ i * t i.castSucc } := by
    unfold qProfile; linarith
  obtain ⟨y₀, ⟨t, ht_pos, rfl⟩, hy₀⟩ := exists_lt_of_lt_csSup (qProfile_set_nonempty hn P ℓ) hlt_sup
  obtain ⟨k, K_grid, hk_pos, hKk, hcomb_bound⟩ := homB_grid_comb_bound hD hε
  have hk_r : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr hk_pos
  have hK_r : (0 : ℝ) < (K_grid : ℝ) := by exact_mod_cast lt_of_lt_of_le hk_pos hKk
  -- Choose `N₀` large enough for both upper bound and lower bound
  have hP_lim := polyProfile_tendsto P (Fin.last n) (fun j _ => ht_pos j)
  rw [Metric.tendsto_atTop] at hP_lim
  obtain ⟨M₀, hM₀⟩ := hP_lim (ε / 4) (by positivity)
  let tmin : ℝ := Finset.univ.inf' Finset.univ_nonempty (fun i : Fin n => t i.castSucc)
  have htmin : 0 < tmin := by
    obtain ⟨i₀, _, hi₀⟩ := Finset.exists_mem_eq_inf' Finset.univ_nonempty (fun i : Fin n => t i.castSucc)
    dsimp only [tmin]; rw [hi₀]; exact ht_pos i₀.castSucc
  let N_up1 : ℕ := ⌈Real.exp (max 0 (-(qProfile hn P ℓ) / P.scale) + 1)⌉₊ + 1
  let N_up2 : ℕ := ⌈(∑ i : Fin n, ℓ i) / ε⌉₊ + 1
  let M_req : ℕ := max (max M₀ 2) (max (⌈1 / tmin⌉₊ + 2) (⌈8 * P.scale / ε⌉₊ + 2))
  let N_lo : ℕ := (M_req + 1) * K_grid / k + K_grid + 1
  refine ⟨max (max N_up1 N_up2) N_lo, fun N hN => ?_⟩
  have hN_up1 : N_up1 ≤ N := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hN
  have hN_up2 : N_up2 ≤ N := le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hN
  have hN_lo : N_lo ≤ N := le_trans (le_max_right _ _) hN
  have hN_pos : (0 : ℝ) < (N : ℝ) := by
    have : 1 ≤ N := by omega
    exact_mod_cast this
  rw [Real.dist_eq, abs_lt]
  constructor
  · let M_nat : ℕ := ⌊(N : ℝ) * (k : ℝ) / (K_grid : ℝ)⌋₊
    have hM_ge : M_req ≤ M_nat := by
      refine Nat.le_floor ?_
      have h1 : ((M_req + 1) * K_grid / k + K_grid + 1 : ℕ) ≤ N := hN_lo
      have h2 : (M_req : ℝ) * (K_grid : ℝ) ≤ (N : ℝ) * (k : ℝ) := by
        have hnat : M_req * K_grid ≤ N * k := by
          have hrem : (M_req + 1) * K_grid ≤ ((M_req + 1) * K_grid / k + 1) * k := by
            have := Nat.div_add_mod ((M_req + 1) * K_grid) k
            have := Nat.mod_lt ((M_req + 1) * K_grid) hk_pos
            nlinarith
          have : (M_req + 1) * K_grid / k + 1 ≤ N := by omega
          nlinarith
        exact_mod_cast hnat
      rwa [le_div_iff₀ hK_r]
    have hM_ge_M0 : M₀ ≤ M_nat := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hM_ge
    have hM_ge2 : 2 ≤ M_nat := le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hM_ge
    have hM_r : (0 : ℝ) < (M_nat : ℝ) := by exact_mod_cast (by omega : 0 < M_nat)
    let L : Fin n → ℕ := fun i => max 1 ⌊(M_nat : ℝ) * t i.castSucc⌋₊
    have hL_pos : ∀ i : Fin n, 0 < L i := fun i => Nat.lt_of_lt_of_le Nat.zero_lt_one (le_max_left _ _)
    have hL_eq_floor : ∀ i : Fin n, (L i : ℝ) ≤ (M_nat : ℝ) * t i.castSucc := by
      intro i
      have h1 : 1 ≤ (M_nat : ℝ) * t i.castSucc := by
        have hm_t : ⌈1 / tmin⌉₊ + 2 ≤ M_nat := le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hM_ge
        have h2 : 1 / tmin ≤ (M_nat : ℝ) := (Nat.le_ceil _).trans (by exact_mod_cast (by omega : ⌈1 / tmin⌉₊ ≤ M_nat))
        have h3 : tmin ≤ t i.castSucc := Finset.inf'_le (fun j : Fin n => t j.castSucc) (Finset.mem_univ i)
        have h4 : 1 ≤ (M_nat : ℝ) * tmin := by rwa [div_le_iff₀ htmin] at h2
        nlinarith
      have hfl : 1 ≤ ⌊(M_nat : ℝ) * t i.castSucc⌋₊ := Nat.le_floor (by simpa using h1)
      have hL_eq : L i = ⌊(M_nat : ℝ) * t i.castSucc⌋₊ := max_eq_right hfl
      rw [hL_eq]; exact Nat.floor_le (by positivity)
    have hM_le_ratio : (M_nat : ℝ) ≤ (N : ℝ) * (k : ℝ) / (K_grid : ℝ) := Nat.floor_le (by positivity)
    have hlin_le : (∑ i : Fin n, (ℓ i / (N : ℝ)) * ((K_grid * L i : ℕ) : ℝ)) / (k : ℝ) ≤
        ∑ i : Fin n, ℓ i * t i.castSucc := by
      rw [Finset.sum_div]
      refine Finset.sum_le_sum fun i _ => ?_
      have hLi := hL_eq_floor i
      push_cast
      have hmul : ((K_grid : ℝ) * (L i : ℝ)) / ((N : ℝ) * (k : ℝ)) ≤ t i.castSucc := by
        rw [div_le_iff₀ (mul_pos hN_pos hk_r)]
        have h1 : (K_grid : ℝ) * (M_nat : ℝ) ≤ (N : ℝ) * (k : ℝ) := by rwa [le_div_iff₀ hK_r, mul_comm] at hM_le_ratio
        calc (K_grid : ℝ) * (L i : ℝ) ≤ (K_grid : ℝ) * ((M_nat : ℝ) * t i.castSucc) :=
              mul_le_mul_of_nonneg_left hLi hK_r.le
          _ = ((K_grid : ℝ) * (M_nat : ℝ)) * t i.castSucc := by ring
          _ ≤ ((N : ℝ) * (k : ℝ)) * t i.castSucc := mul_le_mul_of_nonneg_right h1 (ht_pos i.castSucc).le
          _ = t i.castSucc * ((N : ℝ) * (k : ℝ)) := by ring
      have heq : ℓ i / (N : ℝ) * ((K_grid : ℝ) * (L i : ℝ)) / (k : ℝ) =
          ℓ i * (((K_grid : ℝ) * (L i : ℝ)) / ((N : ℝ) * (k : ℝ))) := by field_simp [hN_pos.ne', hk_r.ne']
      rw [heq]; exact mul_le_mul_of_nonneg_left hmul (hℓ i).le
    have hlog_M_diff : P.scale * (Real.log ((N : ℝ) * (k : ℝ) / (K_grid : ℝ)) - Real.log (M_nat : ℝ)) < ε / 4 := by
      have hlt_fl : (N : ℝ) * (k : ℝ) / (K_grid : ℝ) < (M_nat : ℝ) + 1 := Nat.lt_floor_add_one _
      have hdiv_lt : ((N : ℝ) * (k : ℝ) / (K_grid : ℝ)) / (M_nat : ℝ) < 1 + 1 / (M_nat : ℝ) := by
        rw [div_lt_iff₀ hM_r]
        have hrhs : (1 + 1 / (M_nat : ℝ)) * (M_nat : ℝ) = (M_nat : ℝ) + 1 := by field_simp [hM_r.ne']
        linarith
      have hlog_le : Real.log ((N : ℝ) * (k : ℝ) / (K_grid : ℝ)) - Real.log (M_nat : ℝ) ≤ 1 / (M_nat : ℝ) := by
        rw [← Real.log_div (by positivity) hM_r.ne']
        exact (Real.log_le_sub_one_of_pos (by positivity)).trans (by linarith)
      have hM_eps : 8 * P.scale / ε < (M_nat : ℝ) := by
        have h1 : ⌈8 * P.scale / ε⌉₊ + 2 ≤ M_nat := le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) hM_ge
        have h2 : 8 * P.scale / ε ≤ (⌈8 * P.scale / ε⌉₊ : ℝ) := Nat.le_ceil _
        have h3 : (⌈8 * P.scale / ε⌉₊ : ℝ) + 2 ≤ (M_nat : ℝ) := by exact_mod_cast h1
        linarith
      have hP_div : P.scale * (1 / (M_nat : ℝ)) < ε / 4 := by
        rw [mul_one_div, div_lt_iff₀ hM_r]
        have := (div_lt_iff₀ hε).mp hM_eps; linarith
      exact lt_of_le_of_lt (mul_le_mul_of_nonneg_left hlog_le hD.le) hP_div
    have hP_close := hM₀ M_nat hM_ge_M0
    rw [Real.dist_eq, abs_lt] at hP_close
    -- Compare `polyMulKObj (Fin.last n) Lext` with `polyMulKObj (Fin.last n) (fun j => max 1 ⌊M_nat * t j⌋₊)`
    let Lext : Fin (n + 1) → ℕ := fun s => if h : s.1 < n then L ⟨s.1, h⟩ else 1
    have hLext_iso : MME.TensorObj.Isomorphic (polyMulKObj K (Fin.last n) Lext)
        (polyMulKObj K (Fin.last n) (fun j => max 1 ⌊(M_nat : ℝ) * t j⌋₊)) := by
      refine polyMulKObj_congr_iso (by omega) (Fin.last n) (fun j hj => by
        have hlt : j.1 < n := lt_of_le_of_ne (Nat.le_of_lt_succ j.2) (fun h => hj (Fin.ext h))
        simp [Lext, hlt, hL_pos]) fun j hj => ?_
      have hlt : j.1 < n := lt_of_le_of_ne (Nat.le_of_lt_succ j.2) (fun h => hj (Fin.ext h))
      simp [Lext, hlt, L]
    have hP_eq : P.eval (polyMulKObj K (Fin.last n) Lext) =
        P.eval (polyMulKObj K (Fin.last n) (fun j => max 1 ⌊(M_nat : ℝ) * t j⌋₊)) :=
      pb_eval_iso P hLext_iso
        (polyMulKObj_ne_zero (by omega) (Fin.last n) _ fun j hj => by
          have hlt : j.1 < n := lt_of_le_of_ne (Nat.le_of_lt_succ j.2) (fun h => hj (Fin.ext h))
          simp [Lext, hlt, hL_pos])
        (polyMulKObj_ne_zero (by omega) (Fin.last n) _ fun _ _ => Nat.lt_of_lt_of_le Nat.zero_lt_one (le_max_left _ _))
    have hgrid := grid_cut_degen hn P hk_pos hKk L hL_pos
    have hB_ge := div_k_le_homB hn P hD (fun i => div_pos (hℓ i) hN_pos) hk_pos (fun i => K_grid * L i)
    have hgrid_div : P.scale * (Real.log ((K_grid.choose k : ℕ) : ℝ) / (k : ℝ)) +
        P.eval (polyMulKObj K (Fin.last n) Lext) ≤
        P.eval (homMulObj K (k + 1) (fun i => K_grid * L i)) / (k : ℝ) := by
      have := div_le_div_of_nonneg_right hgrid hk_r.le
      rw [add_div, mul_div_assoc, mul_div_cancel_left₀ _ hk_r.ne'] at this; exact this
    have hlog_split : Real.log ((N : ℝ) * (k : ℝ) / (K_grid : ℝ)) =
        Real.log (N : ℝ) + Real.log (k : ℝ) - Real.log (K_grid : ℝ) := by
      rw [Real.log_div (mul_pos hN_pos hk_r).ne' hK_r.ne', Real.log_mul hN_pos.ne' hk_r.ne']
    have hcomb_P : P.scale - ε / 4 ≤
        P.scale * (Real.log ((K_grid.choose k : ℕ) : ℝ) / (k : ℝ) + Real.log (k : ℝ) - Real.log (K_grid : ℝ)) := by
      have h1 := mul_le_mul_of_nonneg_left hcomb_bound hD.le
      have h2 : P.scale * (1 - ε / (4 * P.scale)) = P.scale - ε / 4 := by field_simp [hD.ne']
      linarith
    rw [sub_div] at hB_ge
    rw [hP_eq] at hgrid_div
    rw [hlog_split] at hlog_M_diff
    linarith
  · -- Upper bound: `homB P (ℓ / N) - P.scale * log N < qProfile P ℓ + ε`
    have hQnn : 0 ≤ P.scale * Real.log (N : ℝ) + qProfile hn P ℓ := by
      have h1 : Real.exp (max 0 (-(qProfile hn P ℓ) / P.scale) + 1) ≤ (N : ℝ) :=
        (Nat.le_ceil _).trans (by exact_mod_cast (by omega : ⌈Real.exp (max 0 (-(qProfile hn P ℓ) / P.scale) + 1)⌉₊ ≤ N))
      have h2 := Real.log_le_log (Real.exp_pos _) h1
      rw [Real.log_exp] at h2
      have h3 : -(qProfile hn P ℓ) / P.scale ≤ Real.log (N : ℝ) :=
        (le_max_right _ _).trans (by linarith)
      have h4 := mul_le_mul_of_nonneg_left h3 hD.le
      rw [mul_div_cancel₀ _ hD.ne'] at h4
      linarith
    have hup := homB_le_qProfile_upper hn P hD hℓ hN_pos hQnn
    have hrem : (∑ i : Fin n, ℓ i) / (N : ℝ) < ε := by
      rw [div_lt_iff₀ hN_pos]
      have h1 : (∑ i : Fin n, ℓ i) / ε < (N : ℝ) := by
        have h2 : (∑ i : Fin n, ℓ i) / ε ≤ (⌈(∑ i : Fin n, ℓ i) / ε⌉₊ : ℝ) := Nat.le_ceil _
        have h3 : (⌈(∑ i : Fin n, ℓ i) / ε⌉₊ : ℝ) + 1 ≤ (N : ℝ) := by exact_mod_cast hN_up2
        linarith
      have := (div_lt_iff₀ hε).mp h1; linarith
    linarith

/-! ### Section 3B: `u ↦ u + v` shift deletion, `[O, y_i]_θ` merge, radial contraction, and `HasDerivAt` of `Q_k^a` -/

private lemma homMulObj_kronPow_mul {K : Type} [Field K] {n : ℕ}
    {m q : ℕ} (hm : 0 < m) (hq : 0 < q) (r : Fin n → ℕ) :
    MME.TensorObj.Restrict
      (kronPow (homMulObj K m r) q)
      (homMulObj K (q * m) (fun i => q * r i)) := by
  have hdeg_mul : ∀ s : Fin (n + 1), homDegAt (fun i => q * r i) s = q * homDegAt r s := fun s => by
    dsimp only [homDegAt]; split_ifs
    · rfl
    · rw [Finset.mul_sum]
  refine MME.TensorObj.Restrict.trans (ftypeTensor_kronPow_iso (by omega) _ q).1 ?_
  unfold homMulObj
  rw [ftypeTensor_restrict_iff]
  let cat (s : Fin (n + 1)) (α : Fin q → HomDeg m (homDegAt r s)) :
      HomDeg (q * m) (homDegAt (fun i => q * r i) s) :=
    ⟨fun j =>
      let a : Fin q := ⟨j.1 / m, Nat.div_lt_of_lt_mul (lt_of_lt_of_eq j.2 (mul_comm q m))⟩
      let t : Fin m := ⟨j.1 % m, Nat.mod_lt j.1 hm⟩
      ⟨((α a).1 t).1, by
        rw [hdeg_mul s]
        have h1 : ((α a).1 t).1 ≤ homDegAt r s := by have := ((α a).1 t).2; omega
        nlinarith⟩, by
      refine Eq.trans ?_ (hdeg_mul s).symm
      rw [← Equiv.sum_comp finProdFinEquiv, Fintype.sum_prod_type]
      have hterm : ∀ (a : Fin q) (t : Fin m),
          ((α ⟨(finProdFinEquiv (a, t)).1 / m,
            Nat.div_lt_of_lt_mul (lt_of_lt_of_eq (finProdFinEquiv (a, t)).2 (mul_comm q m))⟩).1
            ⟨(finProdFinEquiv (a, t)).1 % m, Nat.mod_lt _ hm⟩).1 = ((α a).1 t).1 := by
        intro a t
        have hval : (finProdFinEquiv (a, t)).1 = m * a.1 + t.1 := by simp [finProdFinEquiv]; ring
        have ha : (⟨(finProdFinEquiv (a, t)).1 / m,
            Nat.div_lt_of_lt_mul (lt_of_lt_of_eq (finProdFinEquiv (a, t)).2 (mul_comm q m))⟩ : Fin q) = a := by
          apply Fin.ext; change (finProdFinEquiv (a, t)).1 / m = a.1
          rw [hval, Nat.mul_add_div hm, Nat.div_eq_of_lt t.2, add_zero]
        have ht : (⟨(finProdFinEquiv (a, t)).1 % m, Nat.mod_lt _ hm⟩ : Fin m) = t := by
          apply Fin.ext; change (finProdFinEquiv (a, t)).1 % m = t.1
          rw [hval, Nat.mul_add_mod, Nat.mod_eq_of_lt t.2]
        rw [ha, ht]
      change ∑ a : Fin q, ∑ t : Fin m,
          ((α ⟨(finProdFinEquiv (a, t)).1 / m,
            Nat.div_lt_of_lt_mul (lt_of_lt_of_eq (finProdFinEquiv (a, t)).2 (mul_comm q m))⟩).1
            ⟨(finProdFinEquiv (a, t)).1 % m, Nat.mod_lt _ hm⟩).1 = q * homDegAt r s
      simp_rw [hterm]
      have htot : ∀ a : Fin q, ∑ t : Fin m, ((α a).1 t).1 = homDegAt r s := fun a => (α a).2
      simp_rw [htot, Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul]⟩
  refine ⟨fun s α β => if β = cat s α then 1 else 0, fun x => ?_⟩
  rw [Finset.sum_eq_single (fun s => cat s (x s))]
  · simp only [↓reduceIte, Finset.prod_const_one, mul_one]
    have hiff : (∀ a : Fin q, ∀ t : Fin m, ((x (Fin.last n) a).1 t).1 = ∑ i : Fin n, ((x i.castSucc a).1 t).1) ↔
        (∀ j : Fin (q * m), ((cat (Fin.last n) (x (Fin.last n))).1 j).1 =
          ∑ i : Fin n, ((cat i.castSucc (x i.castSucc)).1 j).1) := by
      constructor
      · intro h j; exact h _ _
      · intro h a t
        let j0 : Fin (q * m) := finProdFinEquiv (a, t)
        have hstep := h j0
        have hval : j0.1 = m * a.1 + t.1 := by simp [j0, finProdFinEquiv]; ring
        have ha : (⟨j0.1 / m, Nat.div_lt_of_lt_mul (lt_of_lt_of_eq j0.2 (mul_comm q m))⟩ : Fin q) = a := by
          apply Fin.ext; change j0.1 / m = a.1
          rw [hval, Nat.mul_add_div hm, Nat.div_eq_of_lt t.2, add_zero]
        have ht : (⟨j0.1 % m, Nat.mod_lt _ hm⟩ : Fin m) = t := by
          apply Fin.ext; change j0.1 % m = t.1
          rw [hval, Nat.mul_add_mod, Nat.mod_eq_of_lt t.2]
        simpa [cat, ha, ht] using hstep
    by_cases hall : ∀ a : Fin q, ∀ t : Fin m, ((x (Fin.last n) a).1 t).1 = ∑ i : Fin n, ((x i.castSucc a).1 t).1
    · rw [if_pos (hiff.mp hall)]
      exact Finset.prod_eq_one fun a _ => if_pos (hall a)
    · rw [if_neg (fun h => hall (hiff.mpr h))]
      push Not at hall; obtain ⟨a₀, t₀, ht₀⟩ := hall
      exact Finset.prod_eq_zero (Finset.mem_univ a₀) (if_neg (fun h => ht₀ (h t₀)))
  · intro β _ hne
    have hex : ∃ s, β s ≠ cat s (x s) := by
      by_contra hall; push Not at hall; exact hne (funext hall)
    obtain ⟨s₀, hs₀⟩ := hex
    rw [Finset.prod_eq_zero (Finset.mem_univ s₀) (if_neg hs₀), mul_zero]
  · intro h; exact absurd (Finset.mem_univ _) h

private lemma homMulObj_kronPow_ne_zero {K : Type} [Field K] {n m : ℕ} (hm : 0 < m)
    (r : Fin n → ℕ) (q : ℕ) : (kronPow (homMulObj K m r) q).t ≠ 0 := by
  have hiso := ftypeTensor_kronPow_iso (by omega : 0 < n + 1)
    (I := fun s => HomDeg m (homDegAt r s))
    (fun α => if ∀ j : Fin m, ((α (Fin.last n)).1 j).1 = ∑ i : Fin n, ((α i.castSucc).1 j).1 then (1 : K) else 0) q
  intro h0; unfold homMulObj at h0; obtain ⟨g, hg⟩ := hiso.2
  rw [h0, map_zero] at hg
  have hnz : (ftypeTensor K (fun s => Fin q → HomDeg m (homDegAt r s))
      (fun x => ∏ a : Fin q, if ∀ j : Fin m, ((x (Fin.last n) a).1 j).1 = ∑ i : Fin n, ((x i.castSucc a).1 j).1 then (1 : K) else 0)).t ≠ 0 := by
    rw [ftypeTensor_ne_zero_iff]
    refine ⟨fun s _ => homDegZero hm (homDegAt r s), ?_⟩
    refine Finset.prod_ne_zero_iff.mpr fun _ _ => ?_
    rw [if_pos]
    · exact one_ne_zero
    · intro j; by_cases hj : j = ⟨0, hm⟩
      · subst hj; simp [homDegZero, homDegAt_last, homDegAt_castSucc]
      · simp [homDegZero, hj]
  exact hnz hg.symm

private lemma homVal_le_homVal_mul {K : Type} [Field K] {n : ℕ} (hn : 0 < n)
    (P : Price K (n + 1) (by omega)) {m q : ℕ} (hm : 0 < m) (hq : 0 < q)
    (r : Fin n → ℕ) (f : Fin n → ℝ) :
    homVal hn P m r f ≤ homVal hn P (q * m) (fun i => q * r i) f := by
  have hmono := pb_eval_mono P (homMulObj_kronPow_mul hm hq r) (homMulObj_kronPow_ne_zero hm r q)
  rw [pb_eval_kronPow P q (homMulObj_ne_zero hm r)] at hmono
  dsimp only [homVal]
  have hq_r : (0 : ℝ) < (q : ℝ) := Nat.cast_pos.mpr hq
  have hm_r : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr hm
  have hlin : ∑ i : Fin n, f i * ((q * r i : ℕ) : ℝ) = (q : ℝ) * ∑ i : Fin n, f i * (r i : ℝ) := by
    rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun i _ => by push_cast; ring
  rw [hlin, Nat.cast_mul, div_le_div_iff₀ hm_r (mul_pos hq_r hm_r)]
  nlinarith

private def delEmb (n : ℕ) : Fin (n + 1) → Fin (n + 2) :=
  fun s => if h : s.1 < n then ⟨s.1, by omega⟩ else Fin.last (n + 1)

private lemma delEmb_castSucc (n : ℕ) (i : Fin n) : delEmb n i.castSucc = i.castSucc.castSucc := by
  apply Fin.ext; simp [delEmb, i.2]

private lemma delEmb_last (n : ℕ) : delEmb n (Fin.last n) = Fin.last (n + 1) := by
  apply Fin.ext; simp [delEmb]

private lemma delEmb_injective (n : ℕ) : Function.Injective (delEmb n) := by
  intro a b h
  have hv := congrArg Fin.val h
  dsimp only [delEmb] at hv
  split_ifs at hv with ha hb hb
  · exact Fin.ext hv
  · simp at hv; omega
  · simp at hv; omega
  · exact Fin.ext (by omega)

private lemma delEmb_ne_penult (n : ℕ) (s : Fin (n + 1)) : delEmb n s ≠ (Fin.last n).castSucc := by
  intro h; have hv := congrArg Fin.val h; dsimp only [delEmb] at hv
  split_ifs at hv
  · simp at hv; omega
  · simp at hv

private lemma relabelObj_delEmb_homMul_iso {K : Type} [Field K] {n m : ℕ} (hm : 0 < m) (r' : Fin n → ℕ) :
    MME.TensorObj.Isomorphic
      (relabelObj K (delEmb n) (homMulObj K m r'))
      (homMulObj K m (Fin.snoc r' 0)) := by
  let I₁ (s : Fin (n + 1)) := HomDeg m (homDegAt r' s)
  let I₂ (t : Fin (n + 2)) := HomDeg m (homDegAt (Fin.snoc r' 0) t)
  have hdeg_eq : ∀ s : Fin (n + 1), homDegAt r' s = homDegAt (Fin.snoc r' 0) (delEmb n s) := by
    intro s; dsimp only [homDegAt, delEmb]
    by_cases hs : s.1 < n
    · have hcast : (⟨s.1, hs⟩ : Fin n).castSucc = ⟨s.1, by omega⟩ := Fin.ext rfl
      simp only [dif_pos hs, dif_pos (by omega : s.1 < n + 1)]
      rw [← hcast, Fin.snoc_castSucc]
    · simp only [dif_neg hs, Fin.val_last, lt_irrefl, ↓reduceDIte, Fin.sum_univ_castSucc,
        Fin.snoc_castSucc, Fin.snoc_last, add_zero]
  have hdeg_penult : homDegAt (Fin.snoc r' 0) (Fin.last n).castSucc = 0 := by
    dsimp only [homDegAt]; rw [dif_pos (by simp : (Fin.last n).castSucc.1 < n + 1)]
    have hlast : (⟨(Fin.last n).castSucc.1, by simp⟩ : Fin (n + 1)) = Fin.last n := Fin.ext rfl
    rw [hlast, Fin.snoc_last]
  have hcard_penult : Fintype.card (I₂ (Fin.last n).castSucc) = 1 := by
    rw [Fintype.card_eq_one_iff]
    refine ⟨homDegZero hm _, fun ⟨α, hα⟩ => Subtype.ext <| funext fun j => Fin.ext ?_⟩
    have h0 : ∑ i : Fin m, (α i).1 = 0 := hα.trans hdeg_penult
    have hj0 : (α j).1 = 0 := Nat.eq_zero_of_le_zero ((Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_univ j)).trans_eq h0)
    have hz0 : ((homDegZero hm (homDegAt (Fin.snoc r' 0) (Fin.last n).castSucc)).1 j).1 = 0 := by
      dsimp only [homDegZero]; split_ifs; exact hdeg_penult; rfl
    omega
  -- Fiber linear equivalences for `relabelObj K (delEmb n)`
  let e_fiber (t : Fin (n + 2)) :
      PiTensorProduct K (fun a : { s : Fin (n + 1) // delEmb n s = t } => Fin (Fintype.card (I₁ a.1)) → K) ≃ₗ[K]
        (Fin (Fintype.card (I₂ t)) → K) :=
    if ht : t = (Fin.last n).castSucc then
      haveI : IsEmpty { s : Fin (n + 1) // delEmb n s = t } := ⟨fun ⟨s, hs⟩ => delEmb_ne_penult n s (hs.trans ht)⟩
      let e0 : PiTensorProduct K (fun a : { s : Fin (n + 1) // delEmb n s = t } => Fin (Fintype.card (I₁ a.1)) → K) ≃ₗ[K] K :=
        PiTensorProduct.isEmptyEquiv _
      let e1 : K ≃ₗ[K] (Fin (Fintype.card (I₂ t)) → K) :=
        { toFun := fun c _ => c
          invFun := fun v => v ⟨0, by rw [ht, hcard_penult]; omega⟩
          map_add' := fun _ _ => rfl
          map_smul' := fun _ _ => rfl
          left_inv := fun _ => rfl
          right_inv := fun v => funext fun i => by
            have hlt : i.1 < 1 := lt_of_lt_of_eq i.2 (by rw [ht, hcard_penult])
            exact congrArg v (Fin.ext (by change 0 = i.1; omega)) }
      e0.trans e1
    else
      have hex : ∃ s : Fin (n + 1), delEmb n s = t := by
        by_cases hlast : t = Fin.last (n + 1)
        · exact ⟨Fin.last n, by rw [delEmb_last, hlast]⟩
        · have hlt : t.1 < n := by
            have h1 : t.1 < n + 1 := lt_of_le_of_ne (Nat.le_of_lt_succ t.2) (fun h => hlast (Fin.ext h))
            have h2 : t.1 ≠ n := fun h => ht (Fin.ext h)
            omega
          exact ⟨⟨t.1, by omega⟩, by apply Fin.ext; simp [delEmb, hlt]⟩
      let s0 : Fin (n + 1) := Classical.choose hex
      have hs0 : delEmb n s0 = t := Classical.choose_spec hex
      haveI : Unique { s : Fin (n + 1) // delEmb n s = t } :=
        { default := ⟨s0, hs0⟩
          uniq := fun ⟨s, hs⟩ => Subtype.ext (delEmb_injective n (hs.trans hs0.symm)) }
      let eSub : PiTensorProduct K (fun a : { s : Fin (n + 1) // delEmb n s = t } => Fin (Fintype.card (I₁ a.1)) → K) ≃ₗ[K]
          (Fin (Fintype.card (I₁ s0)) → K) :=
        PiTensorProduct.subsingletonEquiv (⟨s0, hs0⟩ : { s : Fin (n + 1) // delEmb n s = t })
      have hcard_eq : Fintype.card (I₁ s0) = Fintype.card (I₂ t) := by
        dsimp only [I₁, I₂]; rw [← hs0, ← hdeg_eq s0]
      let eCongr : (Fin (Fintype.card (I₁ s0)) → K) ≃ₗ[K] (Fin (Fintype.card (I₂ t)) → K) :=
        LinearEquiv.funCongrLeft K K (finCongr hcard_eq).symm
      eSub.trans eCongr
  -- Compare images of basis tensors and conclude via `iso_of_linearEquivs` + `ftypeTensor_iso_of_equiv`
  let eqI (s : Fin (n + 1)) : I₁ s ≃ I₂ (delEmb n s) :=
    Equiv.cast (by dsimp only [I₁, I₂]; rw [hdeg_eq s])
  let e_fin (s : Fin (n + 1)) : Fin (Fintype.card (I₁ s)) ≃ Fin (Fintype.card (I₂ (delEmb n s))) :=
    (Fintype.equivFin (I₁ s)).symm.trans ((eqI s).trans (Fintype.equivFin (I₂ (delEmb n s))))
  -- Actually even simpler: directly use `iso_of_linearEquivs` with `e_fiber` into a `coordTensor`, then `ftypeTensor_iso_of_equiv`!
  -- Build target `e_map` sending `Fin (Fintype.card (I₁ s0)) → K` via `e_fin s0`
  let e_fiber' (t : Fin (n + 2)) :
      PiTensorProduct K (fun a : { s : Fin (n + 1) // delEmb n s = t } => Fin (Fintype.card (I₁ a.1)) → K) ≃ₗ[K]
        (Fin (Fintype.card (I₂ t)) → K) :=
    if ht : t = (Fin.last n).castSucc then e_fiber t
    else
      have hex : ∃ s : Fin (n + 1), delEmb n s = t := by
        by_cases hlast : t = Fin.last (n + 1)
        · exact ⟨Fin.last n, by rw [delEmb_last, hlast]⟩
        · have hlt : t.1 < n := by
            have h1 : t.1 < n + 1 := lt_of_le_of_ne (Nat.le_of_lt_succ t.2) (fun h => hlast (Fin.ext h))
            have h2 : t.1 ≠ n := fun h => ht (Fin.ext h)
            omega
          exact ⟨⟨t.1, by omega⟩, by apply Fin.ext; simp [delEmb, hlt]⟩
      let s0 : Fin (n + 1) := Classical.choose hex
      have hs0 : delEmb n s0 = t := Classical.choose_spec hex
      haveI : Unique { s : Fin (n + 1) // delEmb n s = t } :=
        { default := ⟨s0, hs0⟩
          uniq := fun ⟨s, hs⟩ => Subtype.ext (delEmb_injective n (hs.trans hs0.symm)) }
      let eSub : PiTensorProduct K (fun a : { s : Fin (n + 1) // delEmb n s = t } => Fin (Fintype.card (I₁ a.1)) → K) ≃ₗ[K]
          (Fin (Fintype.card (I₁ s0)) → K) :=
        PiTensorProduct.subsingletonEquiv (⟨s0, hs0⟩ : { s : Fin (n + 1) // delEmb n s = t })
      let eMap : Fin (Fintype.card (I₁ s0)) ≃ Fin (Fintype.card (I₂ t)) :=
        (e_fin s0).trans (Equiv.cast (by rw [hs0]))
      eSub.trans (LinearEquiv.funCongrLeft K K eMap.symm)
  refine iso_of_linearEquivs (X := relabelObj K (delEmb n) (homMulObj K m r'))
    (Y := homMulObj K m (Fin.snoc r' 0)) e_fiber' ?_
  let L := PiTensorProduct.lift (relabelMultilinear K (delEmb n) (homMulObj K m r'))
  have hcomp_tprod : ∀ (idx : ∀ s : Fin (n + 1), Fin (Fintype.card (I₁ s))),
      PiTensorProduct.map (fun t => (e_fiber' t).toLinearMap)
        (L (tprod K (s := (homMulObj K m r').V) (fun s => (Pi.single (idx s) (1 : K) : Fin (Fintype.card (I₁ s)) → K)))) =
      tprod K (s := finSpace K (fun t => Fintype.card (I₂ t))) fun t =>
        Pi.single ((if ht : t = (Fin.last n).castSucc then ⟨0, by rw [ht, hcard_penult]; omega⟩
          else
            let s0 : Fin (n + 1) := if hlt : t.1 < n then ⟨t.1, by omega⟩ else Fin.last n
            have hs0 : delEmb n s0 = t := by
              by_cases hlt : t.1 < n
              · apply Fin.ext; simp [s0, hlt, delEmb]
              · have hlast : t = Fin.last (n + 1) := Fin.ext (by
                  have hne : t.1 ≠ n := fun h => ht (Fin.ext h); have := t.2; simp only [Fin.val_last]; omega)
                dsimp only [s0]; rw [dif_neg hlt, delEmb_last, hlast]
            (Equiv.cast (congrArg (fun u => Fin (Fintype.card (I₂ u))) hs0)) (e_fin s0 (idx s0))) : Fin (Fintype.card (I₂ t))) (1 : K) := by
    intro idx
    let v : ∀ s : Fin (n + 1), (homMulObj K m r').V s := fun s => Pi.single (idx s) (1 : K)
    have hl : L (tprod K v) = relabelMultilinear K (delEmb n) (homMulObj K m r') v := PiTensorProduct.lift.tprod v
    erw [hl]
    change PiTensorProduct.map (fun t => (e_fiber' t).toLinearMap)
        (tprod K fun t : Fin (n + 2) => tprod K (fun a : { s : Fin (n + 1) // delEmb n s = t } => v a.1)) = _
    rw [PiTensorProduct.map_tprod]
    congr 1; funext t
    dsimp only [e_fiber']
    by_cases ht : t = (Fin.last n).castSucc
    · subst ht
      dsimp only [e_fiber]; simp only [↓reduceDIte]
      ext i
      have hlt : i.1 < 1 := lt_of_lt_of_eq i.2 hcard_penult
      have hi0 : i = ⟨0, by rw [hcard_penult]; omega⟩ := Fin.ext (by change i.1 = 0; omega)
      rw [hi0, Pi.single_eq_same]
      have : IsEmpty { s : Fin (n + 1) // delEmb n s = (Fin.last n).castSucc } := ⟨fun ⟨s, hs⟩ => delEmb_ne_penult n s hs⟩
      change (PiTensorProduct.isEmptyEquiv _ (tprod K fun a : { s : Fin (n + 1) // delEmb n s = (Fin.last n).castSucc } => v a.1)) = 1
      exact PiTensorProduct.isEmptyEquiv_apply_tprod _ _
    · simp only [ht, ↓reduceDIte]
      ext i
      have hex : ∃ s : Fin (n + 1), delEmb n s = t := by
        by_cases hlast : t = Fin.last (n + 1)
        · exact ⟨Fin.last n, by rw [delEmb_last, hlast]⟩
        · have hlt : t.1 < n := by
            have h1 : t.1 < n + 1 := lt_of_le_of_ne (Nat.le_of_lt_succ t.2) (fun h => hlast (Fin.ext h))
            have h2 : t.1 ≠ n := fun h => ht (Fin.ext h)
            omega
          exact ⟨⟨t.1, by omega⟩, by apply Fin.ext; simp [delEmb, hlt]⟩
      let s0 := Classical.choose hex
      have hs0 : delEmb n s0 = t := Classical.choose_spec hex
      let s1 : Fin (n + 1) := if hlt : t.1 < n then ⟨t.1, by omega⟩ else Fin.last n
      have hs1 : delEmb n s1 = t := by
        by_cases hlt : t.1 < n
        · apply Fin.ext; simp [s1, hlt, delEmb]
        · have hlast : t = Fin.last (n + 1) := Fin.ext (by
            have hne : t.1 ≠ n := fun h => ht (Fin.ext h); have := t.2; simp only [Fin.val_last]; omega)
          dsimp only [s1]; rw [dif_neg hlt, delEmb_last, hlast]
      have hs01 : s0 = s1 := delEmb_injective n (hs0.trans hs1.symm)
      have : Subsingleton { s : Fin (n + 1) // delEmb n s = t } :=
        ⟨fun ⟨a, ha⟩ ⟨b, hb⟩ => Subtype.ext (delEmb_injective n (ha.trans hb.symm))⟩
      rw [LinearEquiv.coe_toLinearMap, LinearEquiv.trans_apply, PiTensorProduct.subsingletonEquiv_apply_tprod]
      change v s0 (((e_fin s0).trans (Equiv.cast (congrArg (fun u => Fin (Fintype.card (I₂ u))) hs0))).symm i) =
        (Pi.single ((Equiv.cast (congrArg (fun u => Fin (Fintype.card (I₂ u))) hs1)) (e_fin s1 (idx s1))) (1 : K) :
          Fin (Fintype.card (I₂ t)) → K) i
      simp only [v, Pi.single_apply]
      refine if_congr ?_ rfl rfl
      rw [Equiv.symm_apply_eq]
      have harg : ((e_fin s0).trans (Equiv.cast (congrArg (fun u => Fin (Fintype.card (I₂ u))) hs0))) (idx s0) =
          (Equiv.cast (congrArg (fun u => Fin (Fintype.card (I₂ u))) hs1)) (e_fin s1 (idx s1)) := by
        have hgen : ∀ (a b : Fin (n + 1)) (hab : a = b) (ha : delEmb n a = t) (hb : delEmb n b = t),
            Equiv.cast (congrArg (fun u => Fin (Fintype.card (I₂ u))) ha) (e_fin a (idx a)) =
            Equiv.cast (congrArg (fun u => Fin (Fintype.card (I₂ u))) hb) (e_fin b (idx b)) := by
          rintro a _ rfl ha hb; rfl
        exact hgen s0 s1 hs01 hs0 hs1
      rw [harg]
  -- Now match coordinate sums via the bijection between `∀ s : Fin (n + 1), Fin (card (I₁ s))` and `∀ t : Fin (n + 2), Fin (card (I₂ t))`
  let eqIdx : (∀ s : Fin (n + 1), Fin (Fintype.card (I₁ s))) ≃ (∀ t : Fin (n + 2), Fin (Fintype.card (I₂ t))) :=
    { toFun := fun idx t =>
        if ht : t = (Fin.last n).castSucc then ⟨0, by rw [ht, hcard_penult]; omega⟩
        else
          let s0 : Fin (n + 1) := if hlt : t.1 < n then ⟨t.1, by omega⟩ else Fin.last n
          have hs0 : delEmb n s0 = t := by
            by_cases hlt : t.1 < n
            · apply Fin.ext; simp [s0, hlt, delEmb]
            · have hlast : t = Fin.last (n + 1) := Fin.ext (by
                have hne : t.1 ≠ n := fun h => ht (Fin.ext h); have := t.2; simp only [Fin.val_last]; omega)
              dsimp only [s0]; rw [dif_neg hlt, delEmb_last, hlast]
          (Equiv.cast (congrArg (fun u => Fin (Fintype.card (I₂ u))) hs0)) (e_fin s0 (idx s0))
      invFun := fun idx₂ s => (e_fin s).symm (idx₂ (delEmb n s))
      left_inv := fun idx => funext fun s => by
        dsimp only
        rw [dif_neg (delEmb_ne_penult n s)]
        have hs0 : (if hlt : (delEmb n s).1 < n then (⟨(delEmb n s).1, by omega⟩ : Fin (n + 1)) else Fin.last n) = s := by
          by_cases h1 : s.1 < n
          · have hd : (delEmb n s).1 = s.1 := by unfold delEmb; rw [dif_pos h1]
            rw [dif_pos (show (delEmb n s).1 < n by omega)]
            exact Fin.ext hd
          · have hd : (delEmb n s).1 = n + 1 := by unfold delEmb; rw [dif_neg h1]; simp
            rw [dif_neg (show ¬ (delEmb n s).1 < n by omega)]
            exact Fin.ext (by have := s.2; simp only [Fin.val_last]; omega)
        have hcast_eq : ∀ (s₁ s₂ : Fin (n + 1)) (h : s₁ = s₂) (hpf : delEmb n s₁ = delEmb n s₂),
            Equiv.cast (congrArg (fun u => Fin (Fintype.card (I₂ u))) hpf) (e_fin s₁ (idx s₁)) = e_fin s₂ (idx s₂) := by
          intro s₁ s₂ h hpf; subst h; rfl
        rw [hcast_eq _ s hs0 (congrArg (delEmb n) hs0), Equiv.symm_apply_apply]
      right_inv := fun idx₂ => funext fun t => by
        dsimp only
        by_cases ht : t = (Fin.last n).castSucc
        · rw [dif_pos ht]
          have hlt : (idx₂ t).1 < 1 := lt_of_lt_of_eq (idx₂ t).2 (by rw [ht, hcard_penult])
          exact Fin.ext (by change 0 = (idx₂ t).1; omega)
        · rw [dif_neg ht]
          let s0 : Fin (n + 1) := if hlt : t.1 < n then ⟨t.1, by omega⟩ else Fin.last n
          have hs0 : delEmb n s0 = t := by
            by_cases hlt : t.1 < n
            · apply Fin.ext; simp [s0, hlt, delEmb]
            · have hlast : t = Fin.last (n + 1) := Fin.ext (by
                have hne : t.1 ≠ n := fun h => ht (Fin.ext h); have := t.2; simp only [Fin.val_last]; omega)
              dsimp only [s0]; rw [dif_neg hlt, delEmb_last, hlast]
          have hcast_id : ∀ (t₁ t₂ : Fin (n + 2)) (ht' : t₁ = t₂),
              Equiv.cast (congrArg (fun u => Fin (Fintype.card (I₂ u))) ht') (idx₂ t₁) = idx₂ t₂ := by
            rintro t₁ _ rfl; rfl
          change Equiv.cast (congrArg (fun u => Fin (Fintype.card (I₂ u))) hs0) (e_fin s0 ((e_fin s0).symm (idx₂ (delEmb n s0)))) = idx₂ t
          rw [Equiv.apply_symm_apply]
          exact hcast_id (delEmb n s0) t hs0 }
  have hsumL : L (homMulObj K m r').t =
      ∑ idx : ∀ s : Fin (n + 1), Fin (Fintype.card (I₁ s)),
        (if ∀ j : Fin m, (((Fintype.equivFin (I₁ (Fin.last n))).symm (idx (Fin.last n))).1 j).1 =
            ∑ i : Fin n, (((Fintype.equivFin (I₁ i.castSucc)).symm (idx i.castSucc)).1 j).1 then (1 : K) else 0) •
          L (tprod K (s := (homMulObj K m r').V) (fun s => (Pi.single (idx s) (1 : K) : Fin (Fintype.card (I₁ s)) → K))) := by
    show L (∑ idx, _ • tprod K (s := (homMulObj K m r').V) _) = _
    rw [map_sum]; exact Finset.sum_congr rfl fun idx _ => map_smul L _ _
  change PiTensorProduct.map (fun t => (e_fiber' t).toLinearMap) (L (homMulObj K m r').t) =
    ∑ idx₂ : ∀ t : Fin (n + 2), Fin (Fintype.card (I₂ t)),
      (if ∀ j : Fin m, (((Fintype.equivFin (I₂ (Fin.last (n + 1)))).symm (idx₂ (Fin.last (n + 1)))).1 j).1 =
          ∑ i : Fin (n + 1), (((Fintype.equivFin (I₂ i.castSucc)).symm (idx₂ i.castSucc)).1 j).1 then (1 : K) else 0) •
        tprod K (s := finSpace K (fun t => Fintype.card (I₂ t))) (fun t => Pi.single (idx₂ t) (1 : K))
  erw [hsumL, map_sum]
  have hsum2 : (∑ idx : ∀ s : Fin (n + 1), Fin (Fintype.card (I₁ s)),
      PiTensorProduct.map (fun t => (e_fiber' t).toLinearMap)
        ((if ∀ j : Fin m, (((Fintype.equivFin (I₁ (Fin.last n))).symm (idx (Fin.last n))).1 j).1 =
            ∑ i : Fin n, (((Fintype.equivFin (I₁ i.castSucc)).symm (idx i.castSucc)).1 j).1 then (1 : K) else 0) •
          L (tprod K (s := (homMulObj K m r').V) (fun s => (Pi.single (idx s) (1 : K) : Fin (Fintype.card (I₁ s)) → K))))) =
      ∑ idx : ∀ s : Fin (n + 1), Fin (Fintype.card (I₁ s)),
        (if ∀ j : Fin m, (((Fintype.equivFin (I₁ (Fin.last n))).symm (idx (Fin.last n))).1 j).1 =
            ∑ i : Fin n, (((Fintype.equivFin (I₁ i.castSucc)).symm (idx i.castSucc)).1 j).1 then (1 : K) else 0) •
          tprod K (s := finSpace K (fun t => Fintype.card (I₂ t))) (fun t => Pi.single (eqIdx idx t) (1 : K)) := by
    refine Finset.sum_congr rfl fun idx _ => ?_
    erw [map_smul]; congr 1; exact hcomp_tprod idx
  rw [hsum2, ← Equiv.sum_comp eqIdx.symm]
  refine Finset.sum_congr rfl fun idx₂ _ => ?_
  rw [Equiv.apply_symm_apply]
  congr 1
  -- Show coefficient equality at `idx₂`
  have hval_eq : ∀ (s : Fin (n + 1)) (j : Fin m),
      (((Fintype.equivFin (I₁ s)).symm (eqIdx.symm idx₂ s)).1 j).1 =
      (((Fintype.equivFin (I₂ (delEmb n s))).symm (idx₂ (delEmb n s))).1 j).1 := by
    intro s j
    change (((Fintype.equivFin (I₁ s)).symm ((Fintype.equivFin (I₁ s))
      ((eqI s).symm ((Fintype.equivFin (I₂ (delEmb n s))).symm (idx₂ (delEmb n s)))))).1 j).1 = _
    rw [Equiv.symm_apply_apply]
    have hcast_val : ∀ {d₁ d₂ : ℕ} (hd : d₁ = d₂) (α : HomDeg m d₂),
        (((Equiv.cast (congrArg (HomDeg m) hd)).symm α).1 j).1 = (α.1 j).1 := by
      intro d₁ d₂ hd α; subst hd; rfl
    exact hcast_val (hdeg_eq s) _
  have hpenult_zero : ∀ j : Fin m, (((Fintype.equivFin (I₂ (Fin.last n).castSucc)).symm (idx₂ (Fin.last n).castSucc)).1 j).1 = 0 := by
    intro j
    have h0 := ((Fintype.equivFin (I₂ (Fin.last n).castSucc)).symm (idx₂ (Fin.last n).castSucc)).2.trans hdeg_penult
    exact Nat.eq_zero_of_le_zero ((Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_univ j)).trans_eq h0)
  refine if_congr (forall_congr' fun j => ?_) rfl rfl
  rw [hval_eq (Fin.last n) j, delEmb_last, Fin.sum_univ_castSucc, hpenult_zero j, add_zero]
  have hsum_cast : (∑ i : Fin n, (((Fintype.equivFin (I₁ i.castSucc)).symm (eqIdx.symm idx₂ i.castSucc)).1 j).1) =
      ∑ i : Fin n, (((Fintype.equivFin (I₂ i.castSucc.castSucc)).symm (idx₂ i.castSucc.castSucc)).1 j).1 := by
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [hval_eq i.castSucc j, delEmb_castSucc]
  rw [hsum_cast]

/-! ### `MvPolynomial (Fin m ⊕ Fin m) K` shift toolkit for `homB_delete_last` -/

private def mvMonoU (K : Type) [Field K] {m : ℕ} (α : Fin m → ℕ) : MvPolynomial (Fin m ⊕ Fin m) K :=
  ∏ j : Fin m, (MvPolynomial.X (Sum.inl j)) ^ (α j)

private def mvMonoV (K : Type) [Field K] {m : ℕ} (β : Fin m → ℕ) : MvPolynomial (Fin m ⊕ Fin m) K :=
  ∏ j : Fin m, (MvPolynomial.X (Sum.inr j)) ^ (β j)

private def mvDiffPow (K : Type) [Field K] {m : ℕ} (α : Fin m → ℕ) : MvPolynomial (Fin m ⊕ Fin m) K :=
  ∏ j : Fin m, (MvPolynomial.X (Sum.inl j) - MvPolynomial.X (Sum.inr j)) ^ (α j)

private def mvShift (K : Type) [Field K] (m : ℕ) :
    MvPolynomial (Fin m ⊕ Fin m) K →+* MvPolynomial (Fin m ⊕ Fin m) K :=
  MvPolynomial.eval₂Hom MvPolynomial.C
    (Sum.elim (fun j => MvPolynomial.X (Sum.inl j) + MvPolynomial.X (Sum.inr j))
      (fun j => MvPolynomial.X (Sum.inr j)))

private def mvCoeff {K : Type} [Field K] {m : ℕ} (α β : Fin m → ℕ)
    (p : MvPolynomial (Fin m ⊕ Fin m) K) : K :=
  p.coeff (Finsupp.equivFunOnFinite.symm (Sum.elim α β))

private lemma mvMono_eq_monomial {K : Type} [Field K] {m : ℕ} (α β : Fin m → ℕ) :
    mvMonoU K α * mvMonoV K β = MvPolynomial.monomial (Finsupp.equivFunOnFinite.symm (Sum.elim α β)) (1 : K) := by
  rw [MvPolynomial.monomial_eq, map_one, one_mul, Finsupp.prod_fintype _ _ (fun _ => pow_zero _),
    Fintype.prod_sum_type]
  rfl

private lemma mvCoeff_mvMono {K : Type} [Field K] {m : ℕ} (α β α' β' : Fin m → ℕ) :
    mvCoeff α β (mvMonoU K α' * mvMonoV K β') = if α = α' ∧ β = β' then 1 else 0 := by
  rw [mvMono_eq_monomial, mvCoeff, MvPolynomial.coeff_monomial]
  refine if_congr ⟨fun h => ?_, fun ⟨h1, h2⟩ => by rw [h1, h2]⟩ rfl rfl
  have heq := Finsupp.equivFunOnFinite.symm.injective h
  exact ⟨funext fun j => (congrFun heq (Sum.inl j)).symm, funext fun j => (congrFun heq (Sum.inr j)).symm⟩

private lemma mvShift_mvDiffPow {K : Type} [Field K] {m : ℕ} (α : Fin m → ℕ) :
    mvShift K m (mvDiffPow K α) = mvMonoU K α := by
  dsimp only [mvShift, mvDiffPow, mvMonoU]
  rw [map_prod]
  refine Finset.prod_congr rfl fun j _ => ?_
  rw [map_pow, map_sub, MvPolynomial.eval₂Hom_X', MvPolynomial.eval₂Hom_X']
  simp

private lemma mvShift_mvMonoV {K : Type} [Field K] {m : ℕ} (β : Fin m → ℕ) :
    mvShift K m (mvMonoV K β) = mvMonoV K β := by
  dsimp only [mvShift, mvMonoV]
  rw [map_prod]
  refine Finset.prod_congr rfl fun j _ => ?_
  rw [map_pow, MvPolynomial.eval₂Hom_X']; rfl

private lemma mvLinear_prod_support {K : Type} [Field K] {m : ℕ}
    (c : K) (α β : Fin m → ℕ) (s : (Fin m ⊕ Fin m) →₀ ℕ)
    (hs : s ∈ (∏ j : Fin m, (MvPolynomial.X (R := K) (Sum.inl j) + c • MvPolynomial.X (R := K) (Sum.inr j)) ^ (α j) *
        (MvPolynomial.X (R := K) (Sum.inr j)) ^ (β j)).support) :
    ∀ j : Fin m, s (Sum.inl j) ≤ α j ∧ s (Sum.inl j) + s (Sum.inr j) = α j + β j := by
  suffices h : ∀ (S : Finset (Fin m)) (μ : (Fin m ⊕ Fin m) →₀ ℕ),
      μ ∈ (∏ j ∈ S, (MvPolynomial.X (R := K) (Sum.inl j) + c • MvPolynomial.X (R := K) (Sum.inr j)) ^ (α j) *
        (MvPolynomial.X (R := K) (Sum.inr j)) ^ (β j)).support →
      (∀ j ∈ S, μ (Sum.inl j) ≤ α j ∧ μ (Sum.inl j) + μ (Sum.inr j) = α j + β j) ∧
      (∀ j ∉ S, μ (Sum.inl j) = 0 ∧ μ (Sum.inr j) = 0) by
    exact fun j => (h Finset.univ s hs).1 j (Finset.mem_univ j)
  intro S
  induction S using Finset.cons_induction with
  | empty =>
    intro μ hμ; rw [Finset.prod_empty] at hμ
    have h0 : μ = 0 := by
      rw [← MvPolynomial.C_1, MvPolynomial.support_C] at hμ
      split_ifs at hμ <;> simp at hμ
      exact hμ
    subst h0; exact ⟨fun _ h => absurd h (Finset.notMem_empty _), fun _ _ => ⟨rfl, rfl⟩⟩
  | cons j₀ S hj₀ ih =>
    intro μ hμ; rw [Finset.prod_cons] at hμ
    obtain ⟨μ₁, hμ₁, μ₂, hμ₂, rfl⟩ := Finset.mem_add.mp (MvPolynomial.support_mul _ _ hμ)
    have h2 := ih μ₂ hμ₂
    -- Analyze `μ₁ ∈ ((X (inl j₀) + c • X (inr j₀)) ^ (α j₀) * X (inr j₀) ^ (β j₀)).support`
    have hpow : ∀ (d : ℕ) (ν : (Fin m ⊕ Fin m) →₀ ℕ),
        ν ∈ ((MvPolynomial.X (Sum.inl j₀) + c • MvPolynomial.X (Sum.inr j₀)) ^ d : MvPolynomial (Fin m ⊕ Fin m) K).support →
        ν (Sum.inl j₀) + ν (Sum.inr j₀) = d ∧ ∀ j, j ≠ j₀ → ν (Sum.inl j) = 0 ∧ ν (Sum.inr j) = 0 := by
      intro d
      induction d with
      | zero =>
        intro ν hν; rw [pow_zero, ← MvPolynomial.C_1, MvPolynomial.support_C] at hν
        split_ifs at hν <;> simp at hν; subst hν; simp
      | succ d ihd =>
        intro ν hν; rw [pow_succ] at hν
        obtain ⟨ν₁, hν₁, ν₂, hν₂, rfl⟩ := Finset.mem_add.mp (MvPolynomial.support_mul _ _ hν)
        have h1 := ihd ν₁ hν₁
        have hstep := MvPolynomial.support_add hν₂
        rw [Finset.mem_union] at hstep
        rcases hstep with hl | hr
        · rw [MvPolynomial.support_X, Finset.mem_singleton] at hl; subst hl
          refine ⟨by simp; omega, fun j hj => ?_⟩
          have hjj := h1.2 j hj; simp [Finsupp.single_eq_of_ne, hj, hjj.1, hjj.2]
        · have hsub : (c • (MvPolynomial.X (Sum.inr j₀) : MvPolynomial (Fin m ⊕ Fin m) K)).support ⊆ {Finsupp.single (Sum.inr j₀) 1} :=
            (MvPolynomial.support_smul).trans (by rw [MvPolynomial.support_X])
          have hr' := Finset.mem_singleton.mp (hsub hr); subst hr'
          refine ⟨by simp; omega, fun j hj => ?_⟩
          have hjj := h1.2 j hj; simp [Finsupp.single_eq_of_ne, hj, hjj.1, hjj.2]
    obtain ⟨ν₁, hν₁, ν₂, hν₂, rfl⟩ := Finset.mem_add.mp (MvPolynomial.support_mul _ _ hμ₁)
    have hν₁' := hpow (α j₀) ν₁ hν₁
    have hν₂' : ν₂ = Finsupp.single (Sum.inr j₀) (β j₀) := by
      rw [MvPolynomial.X_pow_eq_monomial] at hν₂
      have hsub : (MvPolynomial.monomial (Finsupp.single (Sum.inr j₀) (β j₀)) (1 : K) : MvPolynomial (Fin m ⊕ Fin m) K).support ⊆
          {Finsupp.single (Sum.inr j₀) (β j₀)} :=
        MvPolynomial.support_monomial_subset
      exact Finset.mem_singleton.mp (hsub hν₂)
    subst hν₂'
    constructor
    · intro j hj
      rw [Finset.mem_cons] at hj
      rcases hj with rfl | hjS
      · have h0 := h2.2 j hj₀
        simp only [Finsupp.add_apply, Finsupp.single_eq_same, Finsupp.single_eq_of_ne (Sum.inl_ne_inr), h0.1, h0.2, add_zero]
        omega
      · have hjne : j ≠ j₀ := fun h => by subst h; exact hj₀ hjS
        have h1 := hν₁'.2 j hjne
        have hS := h2.1 j hjS
        have hne_inr : (Sum.inr j : Fin m ⊕ Fin m) ≠ Sum.inr j₀ := fun h => hjne (Sum.inr.inj h)
        simp only [Finsupp.add_apply, Finsupp.single_eq_of_ne (Sum.inl_ne_inr),
          Finsupp.single_eq_of_ne hne_inr, h1.1, h1.2, zero_add]
        exact hS
    · intro j hj
      rw [Finset.mem_cons, not_or] at hj
      have h1 := hν₁'.2 j hj.1
      have h0 := h2.2 j hj.2
      have hne_inr : (Sum.inr j : Fin m ⊕ Fin m) ≠ Sum.inr j₀ := fun h => hj.1 (Sum.inr.inj h)
      simp only [Finsupp.add_apply, Finsupp.single_eq_of_ne (Sum.inl_ne_inr),
        Finsupp.single_eq_of_ne hne_inr, h1.1, h1.2, h0.1, h0.2, add_zero]
      exact ⟨trivial, trivial⟩

private lemma mvDiffPow_expand {K : Type} [Field K] {m d₁ d₂ : ℕ}
    (α : HomDeg m d₁) (β : HomDeg m d₂) :
    mvDiffPow K (fun j => (α.1 j).1) * mvMonoV K (fun j => (β.1 j).1) =
      ∑ k : Fin (d₁ + 1), ∑ γ : HomDeg m (d₁ - k.1), ∑ η : HomDeg m (d₂ + k.1),
        mvCoeff (fun j => (γ.1 j).1) (fun j => (η.1 j).1)
          (mvDiffPow K (fun j => (α.1 j).1) * mvMonoV K (fun j => (β.1 j).1)) •
          (mvMonoU K (fun j => (γ.1 j).1) * mvMonoV K (fun j => (η.1 j).1)) := by
  have hprod_eq : mvDiffPow K (fun j => (α.1 j).1) * mvMonoV K (fun j => (β.1 j).1) =
      ∏ j : Fin m, (MvPolynomial.X (Sum.inl j) + (-1 : K) • MvPolynomial.X (Sum.inr j)) ^ (α.1 j).1 *
        (MvPolynomial.X (Sum.inr j)) ^ (β.1 j).1 := by
    dsimp only [mvDiffPow, mvMonoV]; rw [← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun j _ => ?_; simp [sub_eq_add_neg]
  apply MvPolynomial.ext; intro s
  let a : Fin m → ℕ := fun j => s (Sum.inl j)
  let b : Fin m → ℕ := fun j => s (Sum.inr j)
  have hs_eq : s = Finsupp.equivFunOnFinite.symm (Sum.elim a b) := by
    ext x; cases x <;> simp [a, b]
  rw [hs_eq]
  simp only [MvPolynomial.coeff_sum, MvPolynomial.coeff_smul, smul_eq_mul]
  change mvCoeff a b (mvDiffPow K (fun j => (α.1 j).1) * mvMonoV K (fun j => (β.1 j).1)) =
    ∑ k : Fin (d₁ + 1), ∑ γ : HomDeg m (d₁ - k.1), ∑ η : HomDeg m (d₂ + k.1),
      mvCoeff (fun j => (γ.1 j).1) (fun j => (η.1 j).1)
        (mvDiffPow K (fun j => (α.1 j).1) * mvMonoV K (fun j => (β.1 j).1)) *
        mvCoeff a b (mvMonoU K (fun j => (γ.1 j).1) * mvMonoV K (fun j => (η.1 j).1))
  -- Expand RHS coeff via `mvCoeff_mvMono`
  by_cases hvalid : (∑ j : Fin m, a j) ≤ d₁ ∧ (∑ j : Fin m, a j) + (∑ j : Fin m, b j) = d₁ + d₂
  · let k₀ : Fin (d₁ + 1) := ⟨d₁ - ∑ j : Fin m, a j, by omega⟩
    let γ₀ : HomDeg m (d₁ - k₀.1) := ⟨fun j => ⟨a j, by
        have := Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_univ j) (f := a)
        dsimp only [k₀]; omega⟩, by dsimp only [k₀]; omega⟩
    let η₀ : HomDeg m (d₂ + k₀.1) := ⟨fun j => ⟨b j, by
        have := Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_univ j) (f := b)
        dsimp only [k₀]; omega⟩, by dsimp only [k₀]; omega⟩
    symm
    rw [Finset.sum_eq_single k₀]
    · rw [Finset.sum_eq_single γ₀]
      · rw [Finset.sum_eq_single η₀]
        · rw [mvCoeff_mvMono, if_pos ⟨rfl, rfl⟩, mul_one]
        · intro η _ hη; rw [mvCoeff_mvMono, if_neg (fun ⟨_, hb⟩ => hη (Subtype.ext (funext fun j => Fin.ext (congrFun hb j).symm))), mul_zero]
        · intro h; exact absurd (Finset.mem_univ _) h
      · intro γ _ hγ; refine Finset.sum_eq_zero fun η _ => ?_
        rw [mvCoeff_mvMono, if_neg (fun ⟨ha, _⟩ => hγ (Subtype.ext (funext fun j => Fin.ext (congrFun ha j).symm))), mul_zero]
      · intro h; exact absurd (Finset.mem_univ _) h
    · intro k _ hk; refine Finset.sum_eq_zero fun γ _ => Finset.sum_eq_zero fun η _ => ?_
      rw [mvCoeff_mvMono, if_neg, mul_zero]
      rintro ⟨ha, _⟩; apply hk; apply Fin.ext
      have hsum_a : ∑ j : Fin m, a j = d₁ - k.1 := by rw [ha]; exact γ.2
      dsimp only [k₀]; omega
    · intro h; exact absurd (Finset.mem_univ _) h
  · -- Outside `hvalid`: both sides vanish!
    have hlhs : mvCoeff a b (mvDiffPow K (fun j => (α.1 j).1) * mvMonoV K (fun j => (β.1 j).1)) = 0 := by
      by_contra hnz
      have hmem : Finsupp.equivFunOnFinite.symm (Sum.elim a b) ∈
          (mvDiffPow K (fun j => (α.1 j).1) * mvMonoV K (fun j => (β.1 j).1)).support :=
        MvPolynomial.mem_support_iff.mpr hnz
      rw [hprod_eq] at hmem
      have hsupp := mvLinear_prod_support (-1 : K) (fun j => (α.1 j).1) (fun j => (β.1 j).1) _ hmem
      have hsum1 : ∑ j : Fin m, a j ≤ d₁ := by
        rw [← α.2]; exact Finset.sum_le_sum fun j _ => (hsupp j).1
      have hsum2 : (∑ j : Fin m, a j) + (∑ j : Fin m, b j) = d₁ + d₂ := by
        rw [← α.2, ← β.2, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
        exact Finset.sum_congr rfl fun j _ => (hsupp j).2
      exact hvalid ⟨hsum1, hsum2⟩
    rw [hlhs]; symm
    refine Finset.sum_eq_zero fun k _ => Finset.sum_eq_zero fun γ _ => Finset.sum_eq_zero fun η _ => ?_
    rw [mvCoeff_mvMono, if_neg, mul_zero]
    rintro ⟨ha, hb⟩; apply hvalid
    have h1 : ∑ j : Fin m, a j = d₁ - k.1 := by rw [ha]; exact γ.2
    have h2 : ∑ j : Fin m, b j = d₂ + k.1 := by rw [hb]; exact η.2
    exact ⟨by omega, by omega⟩

private lemma mvCoeff_shift_zero_of_lt {K : Type} [Field K] {m : ℕ}
    (a b γ η : Fin m → ℕ) (hlt : ∑ j : Fin m, γ j < ∑ j : Fin m, a j) :
    mvCoeff a b (mvShift K m (mvMonoU K γ * mvMonoV K η)) = 0 := by
  by_contra hnz
  have hmem : Finsupp.equivFunOnFinite.symm (Sum.elim a b) ∈
      (mvShift K m (mvMonoU K γ * mvMonoV K η)).support := MvPolynomial.mem_support_iff.mpr hnz
  have hprod : mvShift K m (mvMonoU K γ * mvMonoV K η) =
      ∏ j : Fin m, (MvPolynomial.X (Sum.inl j) + (1 : K) • MvPolynomial.X (Sum.inr j)) ^ (γ j) *
        (MvPolynomial.X (Sum.inr j)) ^ (η j) := by
    rw [map_mul, mvShift_mvMonoV, mvMonoU, mvMonoV, map_prod, ← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun j _ => ?_
    rw [map_pow, mvShift, MvPolynomial.eval₂Hom_X']; simp
  rw [hprod] at hmem
  have hsupp := mvLinear_prod_support (1 : K) γ η _ hmem
  have hle : ∑ j : Fin m, a j ≤ ∑ j : Fin m, γ j := Finset.sum_le_sum fun j _ => (hsupp j).1
  omega

private lemma mvCoeff_target_shift {K : Type} [Field K] {m : ℕ}
    (a b A B βe : Fin m → ℕ) (hdeg : ∑ j : Fin m, a j = ∑ j : Fin m, A j) :
    mvCoeff a b (mvMonoU K A * mvMonoV K B * mvShift K m (mvMonoU K βe)) =
      if a = A ∧ b = fun j => B j + βe j then 1 else 0 := by
  have hprod : mvShift K m (mvMonoU K βe) =
      ∏ j : Fin m, (MvPolynomial.X (Sum.inl j) + (1 : K) • MvPolynomial.X (Sum.inr j)) ^ (βe j) *
        (MvPolynomial.X (Sum.inr j)) ^ (0 : ℕ) := by
    rw [mvMonoU, map_prod]; refine Finset.prod_congr rfl fun j _ => ?_
    rw [map_pow, mvShift, MvPolynomial.eval₂Hom_X']; simp
  -- Rewrite `mvMonoU A * mvMonoV B * q` via `MvPolynomial.monomial_mul`
  let sAB : (Fin m ⊕ Fin m) →₀ ℕ := Finsupp.equivFunOnFinite.symm (Sum.elim A B)
  let sab : (Fin m ⊕ Fin m) →₀ ℕ := Finsupp.equivFunOnFinite.symm (Sum.elim a b)
  rw [mvMono_eq_monomial, mvCoeff]
  have hcoeff_mul : ∀ q : MvPolynomial (Fin m ⊕ Fin m) K,
      (MvPolynomial.monomial sAB (1 : K) * q).coeff sab =
        if sAB ≤ sab then q.coeff (sab - sAB) else 0 := by
    intro q
    rw [MvPolynomial.coeff_mul]
    by_cases hle : sAB ≤ sab
    · rw [if_pos hle, Finset.sum_eq_single (sAB, sab - sAB)]
      · rw [MvPolynomial.coeff_monomial, if_pos rfl, one_mul]
      · intro ⟨u, v⟩ hmem hne
        by_cases hu : u = sAB
        · subst hu; exfalso; apply hne; congr 1
          rw [Finset.mem_antidiagonal] at hmem
          ext x
          have hx := congrArg (fun f => f x) hmem
          simp only [Finsupp.add_apply, Finsupp.tsub_apply] at hx ⊢
          omega
        · rw [MvPolynomial.coeff_monomial, if_neg (Ne.symm hu), zero_mul]
      · intro hnot; exfalso; apply hnot
        rw [Finset.mem_antidiagonal]; exact add_tsub_cancel_of_le hle
    · rw [if_neg hle]
      refine Finset.sum_eq_zero fun ⟨u, v⟩ hmem => ?_
      by_cases hu : u = sAB
      · subst hu; exfalso; apply hle
        rw [Finset.mem_antidiagonal] at hmem; rw [← hmem]; exact le_self_add
      · rw [MvPolynomial.coeff_monomial, if_neg (Ne.symm hu), zero_mul]
  rw [hcoeff_mul]
  -- Evaluate `q.coeff (0, d)` via `zeroU : X (inl j) ↦ 0, X (inr j) ↦ X (inr j)`
  have hzeroU : ∀ (d : Fin m → ℕ),
      (mvShift K m (mvMonoU K βe)).coeff (Finsupp.equivFunOnFinite.symm (Sum.elim (fun _ => 0) d)) =
        if d = βe then 1 else 0 := by
    intro d
    let zeroU : MvPolynomial (Fin m ⊕ Fin m) K →+* MvPolynomial (Fin m ⊕ Fin m) K :=
      MvPolynomial.eval₂Hom MvPolynomial.C (Sum.elim (fun _ => 0) (fun j => MvPolynomial.X (Sum.inr j)))
    have hz_coeff : ∀ (p : MvPolynomial (Fin m ⊕ Fin m) K),
        (zeroU p).coeff (Finsupp.equivFunOnFinite.symm (Sum.elim (fun _ => 0) d)) =
          p.coeff (Finsupp.equivFunOnFinite.symm (Sum.elim (fun _ => 0) d)) := by
      intro p
      induction p using MvPolynomial.induction_on' with
      | monomial s c =>
        have hzero_mon : zeroU (MvPolynomial.monomial s c) =
            if ∀ j : Fin m, s (Sum.inl j) = 0 then MvPolynomial.monomial s c else 0 := by
          rw [MvPolynomial.monomial_eq, map_mul, MvPolynomial.eval₂Hom_C, map_finsuppProd]
          by_cases hall : ∀ j : Fin m, s (Sum.inl j) = 0
          · rw [if_pos hall]; congr 1
            refine Finsupp.prod_congr fun x _ => ?_
            cases x with
            | inl j => rw [hall j, pow_zero, map_one]
            | inr j => rw [map_pow, MvPolynomial.eval₂Hom_X']; rfl
          · rw [if_neg hall]; push Not at hall; obtain ⟨j₀, hj₀⟩ := hall
            have hmem : Sum.inl j₀ ∈ s.support := Finsupp.mem_support_iff.mpr hj₀
            have h0 : s.prod (fun x e => zeroU (MvPolynomial.X x ^ e)) = 0 := by
              rw [Finsupp.prod]
              refine Finset.prod_eq_zero hmem ?_
              rw [map_pow, MvPolynomial.eval₂Hom_X']; exact zero_pow hj₀
            rw [h0, mul_zero]
        rw [hzero_mon]
        by_cases hall : ∀ j : Fin m, s (Sum.inl j) = 0
        · rw [if_pos hall]
        · rw [if_neg hall, MvPolynomial.coeff_zero, MvPolynomial.coeff_monomial, if_neg]
          intro heq; apply hall; intro j
          have := congrArg (fun f : (Fin m ⊕ Fin m) →₀ ℕ => f (Sum.inl j)) heq
          simpa using this
      | add p q ihp ihq => rw [map_add, MvPolynomial.coeff_add, MvPolynomial.coeff_add, ihp, ihq]
    rw [← hz_coeff]
    have hzp : zeroU (mvShift K m (mvMonoU K βe)) = mvMonoU K (fun _ => 0) * mvMonoV K βe := by
      rw [mvMonoU, mvMonoU, mvMonoV, map_prod, map_prod]
      have h1 : (∏ j : Fin m, (MvPolynomial.X (Sum.inl j) : MvPolynomial (Fin m ⊕ Fin m) K) ^ 0) = 1 := by simp
      rw [h1, one_mul]
      refine Finset.prod_congr rfl fun j _ => ?_
      rw [map_pow, mvShift, MvPolynomial.eval₂Hom_X', Sum.elim_inl, map_pow, map_add,
        MvPolynomial.eval₂Hom_X', MvPolynomial.eval₂Hom_X']; simp
    rw [hzp]
    have hcm := mvCoeff_mvMono (K := K) (fun _ => 0) d (fun _ => 0) βe
    simpa [mvCoeff] using hcm
  by_cases hle : sAB ≤ sab
  · rw [if_pos hle]
    have hA_le : ∀ j : Fin m, A j ≤ a j := fun j => by simpa [sAB, sab] using hle (Sum.inl j)
    have hB_le : ∀ j : Fin m, B j ≤ b j := fun j => by simpa [sAB, sab] using hle (Sum.inr j)
    have haA : a = A := funext fun j => by
      have hsum_eq := (Finset.sum_eq_sum_iff_of_le (fun i _ => hA_le i)).mp hdeg.symm j (Finset.mem_univ j)
      exact hsum_eq.symm
    have hsub_eq : sab - sAB = Finsupp.equivFunOnFinite.symm (Sum.elim (fun _ => 0) (fun j => b j - B j)) := by
      ext x; cases x with
      | inl j => simp [sab, sAB, haA]
      | inr j => simp [sab, sAB]
    rw [hsub_eq, hzeroU]
    refine if_congr ⟨fun h => ⟨haA, funext fun j => by have := congrFun h j; have := hB_le j; omega⟩,
      fun ⟨_, hb⟩ => funext fun j => by have := congrFun hb j; omega⟩ rfl rfl
  · rw [if_neg hle, if_neg]
    rintro ⟨rfl, rfl⟩; apply hle; intro x; cases x <;> simp [sAB, sab]

private lemma homB_delete_last_finite {K : Type} [Field K] {n : ℕ} (hn : 0 < n)
    (P : Price K (n + 2) (by omega)) {m : ℕ} (hm : 0 < m)
    (r' : Fin n → ℕ) (r'' : Fin (n + 1) → ℕ) :
    let Kset := Finset.univ.filter (fun k : Fin n → Fin (r'' (Fin.last n) + 1) =>
      (∀ i : Fin n, (k i).1 ≤ r' i) ∧ ∑ i : Fin n, (k i).1 ≤ r'' (Fin.last n))
    ∃ k ∈ Kset,
      P.eval (homMulObj K m (Fin.snoc r' 0)) + P.eval (homMulObj K m r'') ≤
        P.eval (homMulObj K m (Fin.snoc (fun i => r' i - (k i).1) (r'' (Fin.last n)))) +
        P.eval (homMulObj K m (Fin.snoc (fun i => r'' i.castSucc + (k i).1) 0)) +
        P.scale * Real.log (Kset.card : ℝ) := by
  intro Kset
  let r'0 : Fin (n + 1) → ℕ := Fin.snoc r' 0
  let I_tgt (s : Fin (n + 2)) := HomDeg m (homDegAt r'0 s) × HomDeg m (homDegAt r'' s)
  let c_tgt (x : ∀ s : Fin (n + 2), I_tgt s) : K :=
    (if ∀ j : Fin m, (((x (Fin.last (n + 1))).1).1 j).1 = ∑ i : Fin (n + 1), (((x i.castSucc).1).1 j).1 then 1 else 0) *
    (if ∀ j : Fin m, (((x (Fin.last (n + 1))).2).1 j).1 = ∑ i : Fin (n + 1), (((x i.castSucc).2).1 j).1 then 1 else 0)
  let rA (k : Fin n → ℕ) : Fin (n + 1) → ℕ := Fin.snoc (fun i => r' i - k i) (r'' (Fin.last n))
  let rB (k : Fin n → ℕ) : Fin (n + 1) → ℕ := Fin.snoc (fun i => r'' i.castSucc + k i) 0
  -- Explicit restriction matrix `M k` from `kron (homMulObj m (rA k)) (homMulObj m (rB k))` into `I_tgt`
  let M_mat (k : Fin n → ℕ) (s : Fin (n + 2)) (x : I_tgt s)
      (y : HomDeg m (homDegAt (rA k) s) × HomDeg m (homDegAt (rB k) s)) : K :=
    if s.1 < n then
      mvCoeff (fun j => (y.1.1 j).1) (fun j => (y.2.1 j).1)
        (mvDiffPow K (fun j => (x.1.1 j).1) * mvMonoV K (fun j => (x.2.1 j).1))
    else if s = (Fin.last n).castSucc then
      if (fun j => (x.2.1 j).1) = (fun j => (y.1.1 j).1) then 1 else 0
    else
      mvCoeff (fun j => (x.1.1 j).1) (fun j => (x.2.1 j).1)
        (mvShift K m (mvMonoU K (fun j => (y.1.1 j).1) * mvMonoV K (fun j => (y.2.1 j).1)))
  let c_k (k : Fin n → ℕ) (x : ∀ s : Fin (n + 2), I_tgt s) : K :=
    ∑ y : ∀ s : Fin (n + 2), HomDeg m (homDegAt (rA k) s) × HomDeg m (homDegAt (rB k) s),
      ((if ∀ j : Fin m, (((y (Fin.last (n + 1))).1).1 j).1 = ∑ i : Fin (n + 1), (((y i.castSucc).1).1 j).1 then 1 else 0) *
       (if ∀ j : Fin m, (((y (Fin.last (n + 1))).2).1 j).1 = ∑ i : Fin (n + 1), (((y i.castSucc).2).1 j).1 then 1 else 0)) *
      ∏ s : Fin (n + 2), M_mat k s (x s) (y s)
  -- Each `ftypeTensor K I_tgt (c_k k)` restricts from `kron (homMulObj m (rA k)) (homMulObj m (rB k))`
  have hrest_k : ∀ k : Fin n → ℕ,
      MME.TensorObj.Restrict (ftypeTensor K I_tgt (c_k k))
        (MME.TensorObj.kron (homMulObj K m (rA k)) (homMulObj K m (rB k))) := by
    intro k
    refine MME.TensorObj.Restrict.trans ?_ (ftypeTensor_kron_iso _ _).2
    rw [ftypeTensor_restrict_iff]
    exact ⟨M_mat k, fun x => rfl⟩
  -- Key polynomial evaluation of `c_k k x` for any `k : ∀ i : Fin n, Fin (r' i + 1)`
  have hck_eval : ∀ (k : Fin n → ℕ) (_hk : ∀ i, k i ≤ r' i) (x : ∀ s : Fin (n + 2), I_tgt s),
      c_k k x = mvCoeff (fun j => ((x (Fin.last (n + 1))).1.1 j).1) (fun j => ((x (Fin.last (n + 1))).2.1 j).1)
        (mvShift K m ((∏ i : Fin n,
          ∑ γ : HomDeg m (homDegAt (rA k) i.castSucc.castSucc),
          ∑ η : HomDeg m (homDegAt (rB k) i.castSucc.castSucc),
            mvCoeff (fun j => (γ.1 j).1) (fun j => (η.1 j).1)
              (mvDiffPow K (fun j => ((x i.castSucc.castSucc).1.1 j).1) *
               mvMonoV K (fun j => ((x i.castSucc.castSucc).2.1 j).1)) •
              (mvMonoU K (fun j => (γ.1 j).1) * mvMonoV K (fun j => (η.1 j).1))) *
          mvMonoU K (fun j => ((x (Fin.last n).castSucc).2.1 j).1))) := by
    intro k hk x
    -- Every `y` in the sum with nonzero multiplication indicator is uniquely determined by `(y i.castSucc.castSucc)` (`i : Fin n`)
    -- and `y_e.1 = x_e.2` (since `y_e.2` has degree 0, unique!).
    have hdeg_e2 : homDegAt (rB k) (Fin.last n).castSucc = 0 := by
      dsimp only [homDegAt]; rw [dif_pos (by simp : (Fin.last n).castSucc.1 < n + 1)]
      have hlast : (⟨(Fin.last n).castSucc.1, by simp⟩ : Fin (n + 1)) = Fin.last n := Fin.ext rfl
      rw [hlast]; simp [rB]
    have hdeg_e1 : homDegAt (rA k) (Fin.last n).castSucc = homDegAt r'' (Fin.last n).castSucc := by
      dsimp only [homDegAt]
      rw [dif_pos (by simp : (Fin.last n).castSucc.1 < n + 1), dif_pos (by simp : (Fin.last n).castSucc.1 < n + 1)]
      have hlast : (⟨(Fin.last n).castSucc.1, by simp⟩ : Fin (n + 1)) = Fin.last n := Fin.ext rfl
      rw [hlast]; simp [rA]
    -- Expand RHS product of sums via `Fintype.prod_sum` and `map_sum`
    have hrhs_expand :
        mvCoeff (fun j => ((x (Fin.last (n + 1))).1.1 j).1) (fun j => ((x (Fin.last (n + 1))).2.1 j).1)
          (mvShift K m ((∏ i : Fin n,
            ∑ p : HomDeg m (homDegAt (rA k) i.castSucc.castSucc) × HomDeg m (homDegAt (rB k) i.castSucc.castSucc),
              mvCoeff (fun j => (p.1.1 j).1) (fun j => (p.2.1 j).1)
                (mvDiffPow K (fun j => ((x i.castSucc.castSucc).1.1 j).1) *
                 mvMonoV K (fun j => ((x i.castSucc.castSucc).2.1 j).1)) •
                (mvMonoU K (fun j => (p.1.1 j).1) * mvMonoV K (fun j => (p.2.1 j).1))) *
            mvMonoU K (fun j => ((x (Fin.last n).castSucc).2.1 j).1))) =
        ∑ f : ∀ i : Fin n, HomDeg m (homDegAt (rA k) i.castSucc.castSucc) × HomDeg m (homDegAt (rB k) i.castSucc.castSucc),
          (∏ i : Fin n, mvCoeff (fun j => ((f i).1.1 j).1) (fun j => ((f i).2.1 j).1)
            (mvDiffPow K (fun j => ((x i.castSucc.castSucc).1.1 j).1) *
             mvMonoV K (fun j => ((x i.castSucc.castSucc).2.1 j).1))) *
          mvCoeff (fun j => ((x (Fin.last (n + 1))).1.1 j).1) (fun j => ((x (Fin.last (n + 1))).2.1 j).1)
            (mvShift K m (mvMonoU K (fun j => (∑ i : Fin n, ((f i).1.1 j).1) + ((x (Fin.last n).castSucc).2.1 j).1) *
              mvMonoV K (fun j => ∑ i : Fin n, ((f i).2.1 j).1))) := by
      rw [Fintype.prod_sum, Finset.sum_mul, map_sum, mvCoeff, MvPolynomial.coeff_sum]
      refine Finset.sum_congr rfl fun f _ => ?_
      have hprod_smul : ∀ (S : Finset (Fin n)) (c : Fin n → K) (p : Fin n → MvPolynomial (Fin m ⊕ Fin m) K),
          (∏ i ∈ S, c i • p i) = (∏ i ∈ S, c i) • ∏ i ∈ S, p i := by
        intro S c p; classical
        induction S using Finset.induction_on with
        | empty => simp
        | insert a S ha ih => rw [Finset.prod_insert ha, Finset.prod_insert ha, Finset.prod_insert ha, ih, smul_mul_smul_comm]
      have hshift_smul : ∀ (c : K) (p : MvPolynomial (Fin m ⊕ Fin m) K),
          mvShift K m (c • p) = c • mvShift K m p := fun c p => by
        rw [Algebra.smul_def, Algebra.smul_def, map_mul, MvPolynomial.algebraMap_eq, mvShift, MvPolynomial.eval₂Hom_C]
      rw [hprod_smul, smul_mul_assoc, hshift_smul, MvPolynomial.coeff_smul, smul_eq_mul]
      congr 1
      have hprod_uv : (∏ i : Fin n, mvMonoU K (fun j => ((f i).1.1 j).1) * mvMonoV K (fun j => ((f i).2.1 j).1)) *
          mvMonoU K (fun j => ((x (Fin.last n).castSucc).2.1 j).1) =
          mvMonoU K (fun j => (∑ i : Fin n, ((f i).1.1 j).1) + ((x (Fin.last n).castSucc).2.1 j).1) *
          mvMonoV K (fun j => ∑ i : Fin n, ((f i).2.1 j).1) := by
        rw [Finset.prod_mul_distrib, mul_right_comm]
        congr 1
        · dsimp only [mvMonoU]; rw [Finset.prod_comm, ← Finset.prod_mul_distrib]
          refine Finset.prod_congr rfl fun j _ => by rw [Finset.prod_pow_eq_pow_sum, pow_add]
        · dsimp only [mvMonoV]; rw [Finset.prod_comm]
          exact Finset.prod_congr rfl fun j _ => Finset.prod_pow_eq_pow_sum _ _ _
      rw [hprod_uv]; rfl
    have hprod_sum_eq : (∏ i : Fin n,
          ∑ γ : HomDeg m (homDegAt (rA k) i.castSucc.castSucc),
          ∑ η : HomDeg m (homDegAt (rB k) i.castSucc.castSucc),
            mvCoeff (fun j => (γ.1 j).1) (fun j => (η.1 j).1)
              (mvDiffPow K (fun j => ((x i.castSucc.castSucc).1.1 j).1) *
               mvMonoV K (fun j => ((x i.castSucc.castSucc).2.1 j).1)) •
              (mvMonoU K (fun j => (γ.1 j).1) * mvMonoV K (fun j => (η.1 j).1))) =
        ∏ i : Fin n,
          ∑ p : HomDeg m (homDegAt (rA k) i.castSucc.castSucc) × HomDeg m (homDegAt (rB k) i.castSucc.castSucc),
            mvCoeff (fun j => (p.1.1 j).1) (fun j => (p.2.1 j).1)
              (mvDiffPow K (fun j => ((x i.castSucc.castSucc).1.1 j).1) *
               mvMonoV K (fun j => ((x i.castSucc.castSucc).2.1 j).1)) •
              (mvMonoU K (fun j => (p.1.1 j).1) * mvMonoV K (fun j => (p.2.1 j).1)) :=
      Finset.prod_congr rfl fun i _ =>
        (Fintype.sum_prod_type (fun p : HomDeg m (homDegAt (rA k) i.castSucc.castSucc) × HomDeg m (homDegAt (rB k) i.castSucc.castSucc) =>
          mvCoeff (fun j => (p.1.1 j).1) (fun j => (p.2.1 j).1)
            (mvDiffPow K (fun j => ((x i.castSucc.castSucc).1.1 j).1) *
             mvMonoV K (fun j => ((x i.castSucc.castSucc).2.1 j).1)) •
            (mvMonoU K (fun j => (p.1.1 j).1) * mvMonoV K (fun j => (p.2.1 j).1)))).symm
    rw [hprod_sum_eq, hrhs_expand]
    -- Match `c_k k x` with the sum over `f` by collapsing `y (Fin.last n).castSucc` and `y (Fin.last (n + 1))`
    let mkY (f : ∀ i : Fin n, HomDeg m (homDegAt (rA k) i.castSucc.castSucc) × HomDeg m (homDegAt (rB k) i.castSucc.castSucc)) :
        ∀ s : Fin (n + 2), HomDeg m (homDegAt (rA k) s) × HomDeg m (homDegAt (rB k) s) := fun s =>
      if hs : s.1 < n then
        have hcs : (⟨s.1, hs⟩ : Fin n).castSucc.castSucc = s := Fin.ext rfl
        hcs ▸ f ⟨s.1, hs⟩
      else if hs2 : s = (Fin.last n).castSucc then
        (hs2.symm ▸ (Equiv.cast (congrArg (HomDeg m) hdeg_e1.symm) (x (Fin.last n).castSucc).2),
         homDegZero hm _)
      else
        have hs_last : s = Fin.last (n + 1) := Fin.ext (by
          have hne : s.1 ≠ n := fun h => hs2 (Fin.ext h); have := s.2; simp only [Fin.val_last]; omega)
        let yA_last : HomDeg m (homDegAt (rA k) (Fin.last (n + 1))) :=
          ⟨fun j => ⟨(∑ i : Fin n, ((f i).1.1 j).1) + ((x (Fin.last n).castSucc).2.1 j).1, by
              have hsum_deg : homDegAt (rA k) (Fin.last (n + 1)) =
                  (∑ i : Fin n, homDegAt (rA k) i.castSucc.castSucc) + homDegAt r'' (Fin.last n).castSucc := by
                rw [homDegAt_last, Fin.sum_univ_castSucc]
                congr 1
                · exact Finset.sum_congr rfl fun i _ => (homDegAt_castSucc (rA k) i.castSucc).symm
                · rw [homDegAt_castSucc]; simp [rA]
              have h1 : (∑ i : Fin n, ((f i).1.1 j).1) ≤ ∑ i : Fin n, homDegAt (rA k) i.castSucc.castSucc :=
                Finset.sum_le_sum fun i _ => le_trans (Finset.single_le_sum (f := fun t => ((f i).1.1 t).1) (fun _ _ => Nat.zero_le _) (Finset.mem_univ j)) (le_of_eq (f i).1.2)
              have h2 : ((x (Fin.last n).castSucc).2.1 j).1 ≤ homDegAt r'' (Fin.last n).castSucc :=
                le_trans (Finset.single_le_sum (f := fun t => ((x (Fin.last n).castSucc).2.1 t).1) (fun _ _ => Nat.zero_le _) (Finset.mem_univ j)) (le_of_eq (x (Fin.last n).castSucc).2.2)
              omega⟩, by
            rw [Finset.sum_add_distrib, Finset.sum_comm, homDegAt_last, Fin.sum_univ_castSucc]
            congr 1
            · exact Finset.sum_congr rfl fun i _ => (f i).1.2.trans (homDegAt_castSucc (rA k) i.castSucc)
            · exact (x (Fin.last n).castSucc).2.2.trans ((homDegAt_castSucc r'' (Fin.last n)).trans (by simp [rA]))⟩
        let yB_last : HomDeg m (homDegAt (rB k) (Fin.last (n + 1))) :=
          ⟨fun j => ⟨∑ i : Fin n, ((f i).2.1 j).1, by
              have hsum_deg : homDegAt (rB k) (Fin.last (n + 1)) = ∑ i : Fin n, homDegAt (rB k) i.castSucc.castSucc := by
                rw [homDegAt_last, Fin.sum_univ_castSucc]
                simp only [rB, Fin.snoc_last, add_zero]
                exact Finset.sum_congr rfl fun i _ => (homDegAt_castSucc _ i.castSucc).symm
              have h1 : (∑ i : Fin n, ((f i).2.1 j).1) ≤ ∑ i : Fin n, homDegAt (rB k) i.castSucc.castSucc :=
                Finset.sum_le_sum fun i _ => le_trans (Finset.single_le_sum (f := fun t => ((f i).2.1 t).1) (fun _ _ => Nat.zero_le _) (Finset.mem_univ j)) (le_of_eq (f i).2.2)
              omega⟩, by
            rw [Finset.sum_comm, homDegAt_last, Fin.sum_univ_castSucc]
            simp only [rB, Fin.snoc_last, add_zero]
            exact Finset.sum_congr rfl fun i _ => (f i).2.2.trans (homDegAt_castSucc (rB k) i.castSucc)⟩
        hs_last.symm ▸ (yA_last, yB_last)
    -- Show `mkY` is injective and every nonzero term of `c_k k x` has `y = mkY f`
    dsimp only [c_k]
    symm
    refine Finset.sum_bij_ne_zero (fun f _ _ => mkY f) ?_ ?_ ?_ ?_
    · intro f _ _; exact Finset.mem_univ _
    · intro f₁ _ _ f₂ _ _ heq
      funext i
      have hi := congrFun heq i.castSucc.castSucc
      simpa [mkY, i.2] using hi
    · intro y _ hnz
      have hmul_ne : (if ∀ j : Fin m, (((y (Fin.last (n + 1))).1).1 j).1 = ∑ i : Fin (n + 1), (((y i.castSucc).1).1 j).1 then (1 : K) else 0) ≠ 0 ∧
          (if ∀ j : Fin m, (((y (Fin.last (n + 1))).2).1 j).1 = ∑ i : Fin (n + 1), (((y i.castSucc).2).1 j).1 then (1 : K) else 0) ≠ 0 ∧
          M_mat k (Fin.last n).castSucc (x (Fin.last n).castSucc) (y (Fin.last n).castSucc) ≠ 0 := by
        refine ⟨fun h => hnz (by rw [h, zero_mul, zero_mul]),
          fun h => hnz (by rw [h, mul_zero, zero_mul]),
          fun h => hnz (mul_eq_zero_of_right _ (Finset.prod_eq_zero (Finset.mem_univ (Fin.last n).castSucc) h))⟩
      have hA_eq : ∀ j : Fin m, (((y (Fin.last (n + 1))).1).1 j).1 = ∑ i : Fin (n + 1), (((y i.castSucc).1).1 j).1 := by
        by_contra h; exact hmul_ne.1 (if_neg h)
      have hB_eq : ∀ j : Fin m, (((y (Fin.last (n + 1))).2).1 j).1 = ∑ i : Fin (n + 1), (((y i.castSucc).2).1 j).1 := by
        by_contra h; exact hmul_ne.2.1 (if_neg h)
      have he1_eq : (fun j => ((x (Fin.last n).castSucc).2.1 j).1) = (fun j => ((y (Fin.last n).castSucc).1.1 j).1) := by
        have h3 := hmul_ne.2.2; dsimp only [M_mat] at h3
        rw [if_neg (by simp : ¬ (Fin.last n).castSucc.1 < n), if_pos rfl] at h3
        by_contra h; exact h3 (if_neg h)
      have he2_zero : ∀ j : Fin m, ((y (Fin.last n).castSucc).2.1 j).1 = 0 := fun j => by
        have h0 := (y (Fin.last n).castSucc).2.2.trans hdeg_e2
        exact Nat.eq_zero_of_le_zero ((Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_univ j)).trans_eq h0)
      let f : ∀ i : Fin n, HomDeg m (homDegAt (rA k) i.castSucc.castSucc) × HomDeg m (homDegAt (rB k) i.castSucc.castSucc) :=
        fun i => y i.castSucc.castSucc
      have hy_eq : mkY f = y := by
        have hlast_ne_pen : Fin.last (n + 1) ≠ (Fin.last n).castSucc := fun h => by
          have := congrArg Fin.val h; simp at this
        funext s
        by_cases hs : s.1 < n
        · dsimp only [mkY]; rw [dif_pos hs]
          have hcs : (⟨s.1, hs⟩ : Fin n).castSucc.castSucc = s := Fin.ext rfl
          have htr : ∀ (s₁ s₂ : Fin (n + 2)) (h : s₁ = s₂), h ▸ y s₁ = y s₂ := by rintro s₁ _ rfl; rfl
          exact htr _ s hcs
        · by_cases hs2 : s = (Fin.last n).castSucc
          · subst hs2; dsimp only [mkY]; rw [dif_neg (by simp), dif_pos rfl]
            refine Prod.ext (Subtype.ext <| funext fun j => Fin.ext ?_) (Subtype.ext <| funext fun j => Fin.ext ?_)
            · have hcast_val : ∀ {d₁ d₂ : ℕ} (hd : d₁ = d₂) (α : HomDeg m d₁),
                  (((Equiv.cast (congrArg (HomDeg m) hd)) α).1 j).1 = (α.1 j).1 := by
                intro d₁ d₂ hd α; subst hd; rfl
              exact (hcast_val hdeg_e1.symm _).trans (congrFun he1_eq j)
            · rw [he2_zero j]; dsimp only [homDegZero]; split_ifs; exact hdeg_e2; rfl
          · have hs_last : s = Fin.last (n + 1) := Fin.ext (by
              have hne : s.1 ≠ n := fun h => hs2 (Fin.ext h); have := s.2; simp only [Fin.val_last]; omega)
            subst hs_last; dsimp only [mkY]; rw [dif_neg (by simp), dif_neg hlast_ne_pen]
            refine Prod.ext (Subtype.ext <| funext fun j => Fin.ext ?_) (Subtype.ext <| funext fun j => Fin.ext ?_)
            · change (∑ i : Fin n, ((y i.castSucc.castSucc).1.1 j).1) + ((x (Fin.last n).castSucc).2.1 j).1 = _
              rw [hA_eq j, Fin.sum_univ_castSucc, congrFun he1_eq j]
            · change (∑ i : Fin n, ((y i.castSucc.castSucc).2.1 j).1) = _
              rw [hB_eq j, Fin.sum_univ_castSucc, he2_zero j, add_zero]
      refine ⟨f, Finset.mem_univ f, ?_, hy_eq⟩
      -- If `mkY f = y` and `y` term is nonzero, the `f` term is also nonzero!
      intro hf0; apply hnz
      have hlast_ne_pen : Fin.last (n + 1) ≠ (Fin.last n).castSucc := fun h => by
        have := congrArg Fin.val h; simp at this
      have hterm_eq : (∏ i : Fin n, mvCoeff (fun j => ((f i).1.1 j).1) (fun j => ((f i).2.1 j).1)
              (mvDiffPow K (fun j => ((x i.castSucc.castSucc).1.1 j).1) *
               mvMonoV K (fun j => ((x i.castSucc.castSucc).2.1 j).1))) *
            mvCoeff (fun j => ((x (Fin.last (n + 1))).1.1 j).1) (fun j => ((x (Fin.last (n + 1))).2.1 j).1)
              (mvShift K m (mvMonoU K (fun j => (∑ i : Fin n, ((f i).1.1 j).1) + ((x (Fin.last n).castSucc).2.1 j).1) *
                mvMonoV K (fun j => ∑ i : Fin n, ((f i).2.1 j).1))) =
          ((if ∀ j : Fin m, (((y (Fin.last (n + 1))).1).1 j).1 = ∑ i : Fin (n + 1), (((y i.castSucc).1).1 j).1 then 1 else 0) *
           (if ∀ j : Fin m, (((y (Fin.last (n + 1))).2).1 j).1 = ∑ i : Fin (n + 1), (((y i.castSucc).2).1 j).1 then 1 else 0)) *
          ∏ s : Fin (n + 2), M_mat k s (x s) (y s) := by
        rw [if_pos hA_eq, if_pos hB_eq, mul_one, one_mul, Fin.prod_univ_castSucc, Fin.prod_univ_castSucc]
        have hM_last : M_mat k (Fin.last (n + 1)) (x (Fin.last (n + 1))) (y (Fin.last (n + 1))) =
            mvCoeff (fun j => ((x (Fin.last (n + 1))).1.1 j).1) (fun j => ((x (Fin.last (n + 1))).2.1 j).1)
              (mvShift K m (mvMonoU K (fun j => (∑ i : Fin n, ((f i).1.1 j).1) + ((x (Fin.last n).castSucc).2.1 j).1) *
                mvMonoV K (fun j => ∑ i : Fin n, ((f i).2.1 j).1))) := by
          dsimp only [M_mat]; rw [if_neg (by simp), if_neg hlast_ne_pen]
          congr 2; congr 1
          · congr 1; funext j; rw [hA_eq j, Fin.sum_univ_castSucc, congrFun he1_eq j]
          · congr 1; funext j; rw [hB_eq j, Fin.sum_univ_castSucc, he2_zero j, add_zero]
        have hM_e : M_mat k (Fin.last n).castSucc (x (Fin.last n).castSucc) (y (Fin.last n).castSucc) = 1 := by
          dsimp only [M_mat]; rw [if_neg (by simp), if_pos rfl, if_pos he1_eq]
        have hM_i : ∀ i : Fin n, M_mat k i.castSucc.castSucc (x i.castSucc.castSucc) (y i.castSucc.castSucc) =
            mvCoeff (fun j => ((f i).1.1 j).1) (fun j => ((f i).2.1 j).1)
              (mvDiffPow K (fun j => ((x i.castSucc.castSucc).1.1 j).1) *
               mvMonoV K (fun j => ((x i.castSucc.castSucc).2.1 j).1)) := fun i => by
          dsimp only [M_mat]; rw [if_pos (by simp : i.castSucc.castSucc.1 < n)]
        simp_rw [hM_i, hM_e, hM_last, mul_one]
      rw [← hterm_eq]; exact hf0
    · intro f _ _
      have hlast_ne_pen : Fin.last (n + 1) ≠ (Fin.last n).castSucc := fun h => by
        have := congrArg Fin.val h; simp at this
      -- Show the `f` term equals the `mkY f` term
      have hA_mk : ∀ j : Fin m, (((mkY f (Fin.last (n + 1))).1).1 j).1 = ∑ i : Fin (n + 1), (((mkY f i.castSucc).1).1 j).1 := by
        intro j; rw [Fin.sum_univ_castSucc]
        have h1 : (((mkY f (Fin.last (n + 1))).1).1 j).1 = (∑ i : Fin n, ((f i).1.1 j).1) + ((x (Fin.last n).castSucc).2.1 j).1 := by
          dsimp only [mkY]; rw [dif_neg (by simp), dif_neg hlast_ne_pen]
        have h2 : ∀ i : Fin n, (((mkY f i.castSucc.castSucc).1).1 j).1 = ((f i).1.1 j).1 := fun i => by
          dsimp only [mkY]; rw [dif_pos (by simp : i.castSucc.castSucc.1 < n)]; rfl
        have h3 : (((mkY f (Fin.last n).castSucc).1).1 j).1 = ((x (Fin.last n).castSucc).2.1 j).1 := by
          dsimp only [mkY]; rw [dif_neg (by simp), dif_pos rfl]
          have hcast_val : ∀ {d₁ d₂ : ℕ} (hd : d₁ = d₂) (α : HomDeg m d₁),
              (((Equiv.cast (congrArg (HomDeg m) hd)) α).1 j).1 = (α.1 j).1 := by
            intro d₁ d₂ hd α; subst hd; rfl
          exact hcast_val hdeg_e1.symm _
        rw [h1, h3]; simp_rw [h2]
      have hB_mk : ∀ j : Fin m, (((mkY f (Fin.last (n + 1))).2).1 j).1 = ∑ i : Fin (n + 1), (((mkY f i.castSucc).2).1 j).1 := by
        intro j; rw [Fin.sum_univ_castSucc]
        have h1 : (((mkY f (Fin.last (n + 1))).2).1 j).1 = ∑ i : Fin n, ((f i).2.1 j).1 := by
          dsimp only [mkY]; rw [dif_neg (by simp), dif_neg hlast_ne_pen]
        have h2 : ∀ i : Fin n, (((mkY f i.castSucc.castSucc).2).1 j).1 = ((f i).2.1 j).1 := fun i => by
          dsimp only [mkY]; rw [dif_pos (by simp : i.castSucc.castSucc.1 < n)]; rfl
        have h3 : (((mkY f (Fin.last n).castSucc).2).1 j).1 = 0 := by
          dsimp only [mkY]; rw [dif_neg (by simp), dif_pos rfl]
          dsimp only [homDegZero]; split_ifs; exact hdeg_e2; rfl
        rw [h1, h3, add_zero]; simp_rw [h2]
      rw [if_pos hA_mk, if_pos hB_mk, mul_one, one_mul, Fin.prod_univ_castSucc, Fin.prod_univ_castSucc]
      have hM_e : M_mat k (Fin.last n).castSucc (x (Fin.last n).castSucc) (mkY f (Fin.last n).castSucc) = 1 := by
        dsimp only [M_mat]; rw [if_neg (by simp), if_pos rfl, if_pos]
        funext j; dsimp only [mkY]; rw [dif_neg (by simp), dif_pos rfl]
        have hcast_val : ∀ {d₁ d₂ : ℕ} (hd : d₁ = d₂) (α : HomDeg m d₁),
            (((Equiv.cast (congrArg (HomDeg m) hd)) α).1 j).1 = (α.1 j).1 := by
          intro d₁ d₂ hd α; subst hd; rfl
        exact (hcast_val hdeg_e1.symm _).symm
      have hM_last : M_mat k (Fin.last (n + 1)) (x (Fin.last (n + 1))) (mkY f (Fin.last (n + 1))) =
          mvCoeff (fun j => ((x (Fin.last (n + 1))).1.1 j).1) (fun j => ((x (Fin.last (n + 1))).2.1 j).1)
            (mvShift K m (mvMonoU K (fun j => (∑ i : Fin n, ((f i).1.1 j).1) + ((x (Fin.last n).castSucc).2.1 j).1) *
              mvMonoV K (fun j => ∑ i : Fin n, ((f i).2.1 j).1))) := by
        dsimp only [M_mat, mkY]; rw [if_neg (by simp), if_neg hlast_ne_pen, dif_neg (by simp), dif_neg hlast_ne_pen]
      have hM_i : ∀ i : Fin n, M_mat k i.castSucc.castSucc (x i.castSucc.castSucc) (mkY f i.castSucc.castSucc) =
          mvCoeff (fun j => ((f i).1.1 j).1) (fun j => ((f i).2.1 j).1)
            (mvDiffPow K (fun j => ((x i.castSucc.castSucc).1.1 j).1) *
             mvMonoV K (fun j => ((x i.castSucc.castSucc).2.1 j).1)) := fun i => by
        dsimp only [M_mat, mkY]; rw [if_pos (by simp : i.castSucc.castSucc.1 < n), dif_pos (by simp : i.castSucc.castSucc.1 < n)]; rfl
      simp_rw [hM_i, hM_e, hM_last, mul_one]
  -- Sum `c_k k x` over `k ∈ Kset` and prove it equals `c_tgt x`
  have hsum_ck : ∀ x : ∀ s : Fin (n + 2), I_tgt s, (∑ k ∈ Kset, c_k (fun i => (k i).1) x) = c_tgt x := by
    intro x
    -- First sum over ALL `k : ∀ i : Fin n, Fin (r' i + 1)`; terms with `∑ k i > r'' (Fin.last n)` vanish by `mvCoeff_shift_zero_of_lt`
    have hsum_all : (∑ k : ∀ i : Fin n, Fin (r' i + 1), c_k (fun i => (k i).1) x) = c_tgt x := by
      have h1 : (∑ k : ∀ i : Fin n, Fin (r' i + 1), c_k (fun i => (k i).1) x) =
          mvCoeff (fun j => ((x (Fin.last (n + 1))).1.1 j).1) (fun j => ((x (Fin.last (n + 1))).2.1 j).1)
            (mvShift K m ((∏ i : Fin n,
              (mvDiffPow K (fun j => ((x i.castSucc.castSucc).1.1 j).1) *
               mvMonoV K (fun j => ((x i.castSucc.castSucc).2.1 j).1))) *
              mvMonoU K (fun j => ((x (Fin.last n).castSucc).2.1 j).1))) := by
        -- Expand each factor in the product using `mvDiffPow_expand`
        have hexp : ∀ i : Fin n,
            mvDiffPow K (fun j => ((x i.castSucc.castSucc).1.1 j).1) *
            mvMonoV K (fun j => ((x i.castSucc.castSucc).2.1 j).1) =
            ∑ ki : Fin (r' i + 1),
              ∑ γ : HomDeg m (r' i - ki.1), ∑ η : HomDeg m (r'' i.castSucc + ki.1),
                mvCoeff (fun j => (γ.1 j).1) (fun j => (η.1 j).1)
                  (mvDiffPow K (fun j => ((x i.castSucc.castSucc).1.1 j).1) *
                   mvMonoV K (fun j => ((x i.castSucc.castSucc).2.1 j).1)) •
                  (mvMonoU K (fun j => (γ.1 j).1) * mvMonoV K (fun j => (η.1 j).1)) := by
          intro i
          have hd1 : homDegAt r'0 i.castSucc.castSucc = r' i :=
            (homDegAt_castSucc r'0 i.castSucc).trans (by simp [r'0])
          have hd2 : homDegAt r'' i.castSucc.castSucc = r'' i.castSucc :=
            homDegAt_castSucc r'' i.castSucc
          let αi : HomDeg m (r' i) := Equiv.cast (congrArg (HomDeg m) hd1) (x i.castSucc.castSucc).1
          let βi : HomDeg m (r'' i.castSucc) := Equiv.cast (congrArg (HomDeg m) hd2) (x i.castSucc.castSucc).2
          have hαi : (fun j => (αi.1 j).1) = (fun j => ((x i.castSucc.castSucc).1.1 j).1) := funext fun j => by
            have hcast_val : ∀ {d₁ d₂ : ℕ} (hd : d₁ = d₂) (α : HomDeg m d₁),
                (((Equiv.cast (congrArg (HomDeg m) hd)) α).1 j).1 = (α.1 j).1 := by intro d₁ d₂ hd α; subst hd; rfl
            exact hcast_val hd1 _
          have hβi : (fun j => (βi.1 j).1) = (fun j => ((x i.castSucc.castSucc).2.1 j).1) := funext fun j => by
            have hcast_val : ∀ {d₁ d₂ : ℕ} (hd : d₁ = d₂) (α : HomDeg m d₁),
                (((Equiv.cast (congrArg (HomDeg m) hd)) α).1 j).1 = (α.1 j).1 := by intro d₁ d₂ hd α; subst hd; rfl
            exact hcast_val hd2 _
          simpa [hαi, hβi] using mvDiffPow_expand αi βi
        have hprod_exp : (∏ i : Fin n,
              mvDiffPow K (fun j => ((x i.castSucc.castSucc).1.1 j).1) *
              mvMonoV K (fun j => ((x i.castSucc.castSucc).2.1 j).1)) =
            ∏ i : Fin n, ∑ ki : Fin (r' i + 1),
              ∑ γ : HomDeg m (r' i - ki.1), ∑ η : HomDeg m (r'' i.castSucc + ki.1),
                mvCoeff (fun j => (γ.1 j).1) (fun j => (η.1 j).1)
                  (mvDiffPow K (fun j => ((x i.castSucc.castSucc).1.1 j).1) *
                   mvMonoV K (fun j => ((x i.castSucc.castSucc).2.1 j).1)) •
                  (mvMonoU K (fun j => (γ.1 j).1) * mvMonoV K (fun j => (η.1 j).1)) :=
          Finset.prod_congr rfl fun i _ => hexp i
        rw [hprod_exp, Fintype.prod_sum, Finset.sum_mul, map_sum, mvCoeff, MvPolynomial.coeff_sum]
        refine Finset.sum_congr rfl fun k _ => ?_
        rw [hck_eval (fun i => (k i).1) (fun i => by omega) x]
        congr 2; congr 1
        refine Finset.prod_congr rfl fun i _ => ?_
        have hdA : homDegAt (rA (fun j => (k j).1)) i.castSucc.castSucc = r' i - (k i).1 :=
          (homDegAt_castSucc _ i.castSucc).trans (by simp [rA])
        have hdB : homDegAt (rB (fun j => (k j).1)) i.castSucc.castSucc = r'' i.castSucc + (k i).1 :=
          (homDegAt_castSucc _ i.castSucc).trans (by simp [rB])
        let eA : HomDeg m (homDegAt (rA (fun j => (k j).1)) i.castSucc.castSucc) ≃ HomDeg m (r' i - (k i).1) :=
          Equiv.cast (congrArg (HomDeg m) hdA)
        let eB : HomDeg m (homDegAt (rB (fun j => (k j).1)) i.castSucc.castSucc) ≃ HomDeg m (r'' i.castSucc + (k i).1) :=
          Equiv.cast (congrArg (HomDeg m) hdB)
        rw [← Equiv.sum_comp eA.symm]
        refine Finset.sum_congr rfl fun γ _ => ?_
        rw [← Equiv.sum_comp eB.symm]
        refine Finset.sum_congr rfl fun η _ => ?_
        have hcast_val : ∀ {d₁ d₂ : ℕ} (hd : d₁ = d₂) (α : HomDeg m d₂) (j : Fin m),
            (((Equiv.cast (congrArg (HomDeg m) hd)).symm α).1 j).1 = (α.1 j).1 := by
          intro d₁ d₂ hd α j; subst hd; rfl
        have hγ : (fun j => ((eA.symm γ).1 j).1) = (fun j => (γ.1 j).1) := funext (hcast_val hdA γ)
        have hη : (fun j => ((eB.symm η).1 j).1) = (fun j => (η.1 j).1) := funext (hcast_val hdB η)
        simp only [hγ, hη]
      rw [h1, map_mul, map_prod]
      have hshift_prod : (∏ i : Fin n, mvShift K m (mvDiffPow K (fun j => ((x i.castSucc.castSucc).1.1 j).1) *
            mvMonoV K (fun j => ((x i.castSucc.castSucc).2.1 j).1))) =
          mvMonoU K (fun j => ∑ i : Fin n, ((x i.castSucc.castSucc).1.1 j).1) *
          mvMonoV K (fun j => ∑ i : Fin n, ((x i.castSucc.castSucc).2.1 j).1) := by
        have hstep : ∀ i : Fin n, mvShift K m (mvDiffPow K (fun j => ((x i.castSucc.castSucc).1.1 j).1) *
            mvMonoV K (fun j => ((x i.castSucc.castSucc).2.1 j).1)) =
            mvMonoU K (fun j => ((x i.castSucc.castSucc).1.1 j).1) *
            mvMonoV K (fun j => ((x i.castSucc.castSucc).2.1 j).1) := fun i => by
          rw [map_mul, mvShift_mvDiffPow, mvShift_mvMonoV]
        simp_rw [hstep, Finset.prod_mul_distrib]
        congr 1
        · dsimp only [mvMonoU]; rw [Finset.prod_comm]
          exact Finset.prod_congr rfl fun j _ => Finset.prod_pow_eq_pow_sum _ _ _
        · dsimp only [mvMonoV]; rw [Finset.prod_comm]
          exact Finset.prod_congr rfl fun j _ => Finset.prod_pow_eq_pow_sum _ _ _
      rw [hshift_prod]
      have hdeg_eq : (∑ j : Fin m, ((x (Fin.last (n + 1))).1.1 j).1) =
          ∑ j : Fin m, ∑ i : Fin n, ((x i.castSucc.castSucc).1.1 j).1 := by
        rw [Finset.sum_comm]
        have hl := (x (Fin.last (n + 1))).1.2.trans (homDegAt_last r'0)
        rw [hl, Fin.sum_univ_castSucc]; simp only [r'0, Fin.snoc_castSucc, Fin.snoc_last, add_zero]
        exact Finset.sum_congr rfl fun i _ => ((x i.castSucc.castSucc).1.2.trans
          ((homDegAt_castSucc r'0 i.castSucc).trans (by simp [r'0]))).symm
      rw [mvCoeff_target_shift _ _ _ _ _ hdeg_eq]
      -- Match with `c_tgt x` (note `x (Fin.last n).castSucc .1` has degree 0!)
      have hpen0 : ∀ j : Fin m, ((x (Fin.last n).castSucc).1.1 j).1 = 0 := fun j => by
        have h0 : ∑ t : Fin m, ((x (Fin.last n).castSucc).1.1 t).1 = 0 :=
          (x (Fin.last n).castSucc).1.2.trans (by
            dsimp only [homDegAt]; rw [dif_pos (by simp : (Fin.last n).castSucc.1 < n + 1)]
            have hlast : (⟨(Fin.last n).castSucc.1, by simp⟩ : Fin (n + 1)) = Fin.last n := Fin.ext rfl
            rw [hlast]; simp [r'0])
        exact Nat.eq_zero_of_le_zero ((Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_univ j)).trans_eq h0)
      dsimp only [c_tgt]
      have hiff1 : ((fun j => ((x (Fin.last (n + 1))).1.1 j).1) = fun j => ∑ i : Fin n, ((x i.castSucc.castSucc).1.1 j).1) ↔
          (∀ j : Fin m, ((x (Fin.last (n + 1))).1.1 j).1 = ∑ i : Fin (n + 1), ((x i.castSucc).1.1 j).1) := by
        constructor
        · intro h j; rw [Fin.sum_univ_castSucc, hpen0 j, add_zero]; exact congrFun h j
        · intro h; funext j; have := h j; rw [Fin.sum_univ_castSucc, hpen0 j, add_zero] at this; exact this
      have hiff2 : ((fun j => ((x (Fin.last (n + 1))).2.1 j).1) = fun j => (∑ i : Fin n, ((x i.castSucc.castSucc).2.1 j).1) + ((x (Fin.last n).castSucc).2.1 j).1) ↔
          (∀ j : Fin m, ((x (Fin.last (n + 1))).2.1 j).1 = ∑ i : Fin (n + 1), ((x i.castSucc).2.1 j).1) := by
        constructor
        · intro h j; rw [Fin.sum_univ_castSucc]; exact congrFun h j
        · intro h; funext j; have := h j; rw [Fin.sum_univ_castSucc] at this; exact this
      by_cases h1' : ∀ j : Fin m, ((x (Fin.last (n + 1))).1.1 j).1 = ∑ i : Fin (n + 1), ((x i.castSucc).1.1 j).1
      · by_cases h2' : ∀ j : Fin m, ((x (Fin.last (n + 1))).2.1 j).1 = ∑ i : Fin (n + 1), ((x i.castSucc).2.1 j).1
        · rw [if_pos h1', if_pos h2', mul_one, if_pos ⟨hiff1.mpr h1', hiff2.mpr h2'⟩]
        · rw [if_pos h1', if_neg h2', mul_zero, if_neg (fun ⟨_, hh⟩ => h2' (hiff2.mp hh))]
      · rw [if_neg h1', zero_mul, if_neg (fun ⟨hh, _⟩ => h1' (hiff1.mp hh))]
    -- Now restrict the sum over `k : ∀ i, Fin (r' i + 1)` to `k ∈ Kset` using `mvCoeff_shift_zero_of_lt`
    rw [← hsum_all]
    refine Finset.sum_bij_ne_zero (fun k hk _ => fun i => ⟨(k i).1, by have := (Finset.mem_filter.mp hk).2.1 i; omega⟩) ?_ ?_ ?_ ?_
    · intro _ _ _; exact Finset.mem_univ _
    · intro k₁ _ _ k₂ _ _ h; funext i; exact Fin.ext (by have := congrArg Fin.val (congrFun h i); simpa using this)
    · intro k _ hnz
      have hlast_ne_pen : Fin.last (n + 1) ≠ (Fin.last n).castSucc := fun h => by
        have := congrArg Fin.val h; simp at this
      have hsum_le : ∑ i : Fin n, (k i).1 ≤ r'' (Fin.last n) := by
        by_contra hgt; push Not at hgt; apply hnz
        dsimp only [c_k]
        refine Finset.sum_eq_zero fun y _ => ?_
        by_cases hA_ok : ∀ j : Fin m, (((y (Fin.last (n + 1))).1).1 j).1 = ∑ i : Fin (n + 1), (((y i.castSucc).1).1 j).1
        · refine mul_eq_zero_of_right _ (Finset.prod_eq_zero (Finset.mem_univ (Fin.last (n + 1))) ?_)
          dsimp only [M_mat]; rw [if_neg (by simp), if_neg hlast_ne_pen]
          refine mvCoeff_shift_zero_of_lt _ _ _ _ ?_
          have hy_deg : (∑ j : Fin m, ((y (Fin.last (n + 1))).1.1 j).1) = (∑ i : Fin n, (r' i - (k i).1)) + r'' (Fin.last n) := by
            exact (y (Fin.last (n + 1))).1.2.trans (by rw [homDegAt_last, Fin.sum_univ_castSucc]; simp [rA])
          have hx_deg : (∑ j : Fin m, ((x (Fin.last (n + 1))).1.1 j).1) = ∑ i : Fin n, r' i := by
            exact (x (Fin.last (n + 1))).1.2.trans (by rw [homDegAt_last, Fin.sum_univ_castSucc]; simp [r'0])
          have hsub_add : (∑ i : Fin n, (r' i - (k i).1)) + (∑ i : Fin n, (k i).1) = ∑ i : Fin n, r' i := by
            rw [← Finset.sum_add_distrib]
            exact Finset.sum_congr rfl fun i _ => Nat.sub_add_cancel (by have := (k i).2; omega)
          omega
        · rw [if_neg hA_ok, zero_mul, zero_mul]
      refine ⟨fun i => ⟨(k i).1, by have := Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_univ i) (f := fun j => (k j).1); omega⟩,
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun i => by dsimp only; have := (k i).2; omega, hsum_le⟩, hnz, funext fun i => Fin.ext rfl⟩
    · intro _ _ _; rfl
  -- Apply `pb_eval_sum` over `Kset`
  have hKset_ne : Kset.Nonempty := ⟨fun _ => ⟨0, by omega⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun _ => by simp, by simp⟩⟩
  have hKset_pos : 0 < Kset.card := Finset.card_pos.mpr hKset_ne
  let eK : Fin Kset.card ≃ { k // k ∈ Kset } :=
    (finCongr (Fintype.card_coe Kset).symm).trans (Fintype.equivFin { k // k ∈ Kset }).symm
  let dims : Fin (n + 2) → ℕ := fun s => Fintype.card (I_tgt s)
  let fT (a : Fin Kset.card) : PiTensorProduct K (finSpace K dims) :=
    (ftypeTensor K I_tgt (c_k (fun i => ((eK a).1 i).1))).t
  have hsum_T : (∑ a : Fin Kset.card, fT a) = (ftypeTensor K I_tgt c_tgt).t := by
    apply coordTensor_ext_t; intro idx
    rw [map_sum, map_sum]
    have hterm : ∀ a : Fin Kset.card, (constantBaseRingEquiv (Fin (n + 2)) K)
        (PiTensorProduct.map (fun s => LinearMap.proj (idx s)) (fT a)) =
        c_k (fun i => ((eK a).1 i).1) (fun s => (Fintype.equivFin (I_tgt s)).symm (idx s)) := fun a =>
      tprod_basis_coord _ idx
    simp_rw [hterm]
    change (∑ a : Fin Kset.card, c_k (fun i => ((eK a).1 i).1) (fun s => (Fintype.equivFin (I_tgt s)).symm (idx s))) =
      (constantBaseRingEquiv (Fin (n + 2)) K) (PiTensorProduct.map (fun s => LinearMap.proj (idx s))
        (coordTensor K dims (fun idx' => c_tgt (fun s => (Fintype.equivFin (I_tgt s)).symm (idx' s)))).t)
    rw [tprod_basis_coord, Equiv.sum_comp eK (fun x : { k // k ∈ Kset } => c_k (fun i => (x.1 i).1) (fun s => (Fintype.equivFin (I_tgt s)).symm (idx s)))]
    change (∑ x : Kset, c_k (fun i => (x.1 i).1) (fun s => (Fintype.equivFin (I_tgt s)).symm (idx s))) = _
    rw [Finset.sum_coe_sort Kset (fun k => c_k (fun i => (k i).1) (fun s => (Fintype.equivFin (I_tgt s)).symm (idx s)))]
    exact hsum_ck _
  -- Maximize `P.eval (homMulObj (rA k)) + P.eval (homMulObj (rB k))` over `k ∈ Kset`
  let valK (k : Fin n → Fin (r'' (Fin.last n) + 1)) : ℝ :=
    P.eval (homMulObj K m (rA (fun i => (k i).1))) + P.eval (homMulObj K m (rB (fun i => (k i).1)))
  obtain ⟨k₀, hk₀, hk₀_max⟩ := Kset.exists_max_image valK hKset_ne
  refine ⟨k₀, hk₀, ?_⟩
  have hkron_iso : MME.TensorObj.Isomorphic (MME.TensorObj.kron (homMulObj K m r'0) (homMulObj K m r''))
      (ftypeTensor K I_tgt c_tgt) := ftypeTensor_kron_iso _ _
  have htgt_ne : (ftypeTensor K I_tgt c_tgt).t ≠ 0 := by
    rw [ftypeTensor_ne_zero_iff]
    refine ⟨fun s => (homDegZero hm _, homDegZero hm _), ?_⟩
    dsimp only [c_tgt]; rw [if_pos, if_pos, mul_one]
    · exact one_ne_zero
    · intro j; by_cases hj : j = ⟨0, hm⟩
      · subst hj; simp [homDegZero, homDegAt_last, homDegAt_castSucc]
      · simp [homDegZero, hj]
    · intro j; by_cases hj : j = ⟨0, hm⟩
      · subst hj; simp [homDegZero, homDegAt_last, homDegAt_castSucc]
      · simp [homDegZero, hj]
  have hkron_ne : (MME.TensorObj.kron (homMulObj K m r'0) (homMulObj K m r'')).t ≠ 0 := by
    intro h0; obtain ⟨g, hg⟩ := hkron_iso.2; rw [h0, map_zero] at hg; exact htgt_ne hg.symm
  have hsum_ne : (∑ a : Fin Kset.card, fT a) ≠ 0 := by rw [hsum_T]; exact htgt_ne
  have hB_each : ∀ a : Fin Kset.card, fT a ≠ 0 → P.eval (mkFinObj K dims (fT a)) ≤ valK (eK a).1 := by
    intro a ha
    have hle := pb_eval_mono P (hrest_k (fun i => ((eK a).1 i).1)) ha
    rw [pb_eval_kron P (homMulObj_ne_zero hm _) (homMulObj_ne_zero hm _)] at hle
    exact hle
  have hsum_bd := pb_eval_sum P dims hKset_pos fT (valK k₀) hsum_ne
    (fun a ha => (hB_each a ha).trans (hk₀_max (eK a).1 (eK a).2))
  have hobj_eq : mkFinObj K dims (∑ a : Fin Kset.card, fT a) = ftypeTensor K I_tgt c_tgt :=
    mkFinObj_eq_of_t_eq hsum_T
  rw [hobj_eq, ← pb_eval_iso P hkron_iso hkron_ne htgt_ne,
    pb_eval_kron P (homMulObj_ne_zero hm _) (homMulObj_ne_zero hm _)] at hsum_bd
  exact hsum_bd

private lemma homB_delete_last {K : Type} [Field K] [Infinite K] {n : ℕ} (hn : 0 < n)
    (X : SpectralSpace K) (x : Fin (n + 2) → X.carrier)
    (hD : 0 < (X.price (by omega : 1 < n + 2) x).scale)
    (hD' : 0 < (X.price (by omega : 1 < n + 1) (x ∘ delEmb n)).scale)
    {f : Fin (n + 1) → ℝ} (hf : ∀ i, 0 < f i) {s : ℝ} (hs : 0 < s) :
    let P := X.price (by omega : 1 < n + 2) x
    let P' := X.price (by omega : 1 < n + 1) (x ∘ delEmb n)
    homB hn P' (fun i => f i.castSucc) - homB hn P' (fun i => f i.castSucc + s) ≤
      homB (by omega : 0 < n + 1) P f - homB (by omega : 0 < n + 1) P (fun i => f i + s) := by
  intro P P'
  have hf'_pos : ∀ i : Fin n, 0 < f i.castSucc := fun i => hf i.castSucc
  have hfs_pos : ∀ i : Fin (n + 1), 0 < f i + s := fun i => by linarith [hf i]
  have hf's_pos : ∀ i : Fin n, 0 < f i.castSucc + s := fun i => by linarith [hf i.castSucc]
  suffices h : homB hn P' (fun i => f i.castSucc) + homB (by omega : 0 < n + 1) P (fun i => f i + s) ≤
      homB (by omega : 0 < n + 1) P f + homB hn P' (fun i => f i.castSucc + s) by linarith
  have hrel_eval : ∀ (m : ℕ) (hm : 0 < m) (r' : Fin n → ℕ),
      P'.eval (homMulObj K m r') = P.eval (homMulObj K m (Fin.snoc r' 0)) := by
    intro m hm r'
    rw [X.price_relabel (by omega) (by omega) (delEmb n) x _ (homMulObj_ne_zero hm r')]
    have hiso := relabelObj_delEmb_homMul_iso (K := K) hm r'
    have hne : (relabelObj K (delEmb n) (homMulObj K m r')).t ≠ 0 := by
      intro h0; obtain ⟨g, hg⟩ := hiso.2; rw [h0, map_zero] at hg
      exact homMulObj_ne_zero hm _ hg.symm
    exact pb_eval_iso P hiso hne (homMulObj_ne_zero hm _)
  -- Reduce to `homVal P' m' r' f' + homVal P m'' r'' (f + s) ≤ RHS` for any `m', r', m'', r''`
  have hpair : ∀ (m' : ℕ) (hm' : 0 < m') (r' : Fin n → ℕ) (m'' : ℕ) (hm'' : 0 < m'') (r'' : Fin (n + 1) → ℕ),
      homVal hn P' m' r' (fun i => f i.castSucc) + homVal (by omega : 0 < n + 1) P m'' r'' (fun i => f i + s) ≤
        homB (by omega : 0 < n + 1) P f + homB hn P' (fun i => f i.castSucc + s) := by
    intro m' hm' r' m'' hm'' r''
    -- First equalize to `m := m' * m''`
    have hm_pos : 0 < m' * m'' := Nat.mul_pos hm' hm''
    have h1 := homVal_le_homVal_mul hn P' hm' hm'' r' (fun i => f i.castSucc)
    have h2 := homVal_le_homVal_mul (by omega : 0 < n + 1) P hm'' hm' r'' (fun i => f i + s)
    rw [mul_comm m'' m'] at h1
    set m := m' * m''
    set R' : Fin n → ℕ := fun i => m'' * r' i
    set R'' : Fin (n + 1) → ℕ := fun i => m' * r'' i
    suffices hsame : homVal hn P' m R' (fun i => f i.castSucc) +
        homVal (by omega : 0 < n + 1) P m R'' (fun i => f i + s) ≤
        homB (by omega : 0 < n + 1) P f + homB hn P' (fun i => f i.castSucc + s) by linarith
    -- For any `q ≥ 1`, pass to `(q * m, q • R', q • R'')` and send `q → ∞`
    have hlim : Tendsto (fun q : ℕ => homB (by omega : 0 < n + 1) P f + homB hn P' (fun i => f i.castSucc + s) +
        P.scale * (n : ℝ) * Real.log ((q : ℝ) * (R'' (Fin.last n) : ℝ) + 1) / ((q : ℝ) * (m : ℝ)))
        atTop (𝓝 (homB (by omega : 0 < n + 1) P f + homB hn P' (fun i => f i.castSucc + s) + 0)) := by
      refine tendsto_const_nhds.add ?_
      -- Use `log (q * R + 1) ≤ (2 * √q) ...`, or simply `log x ≤ x` on `(q * R + 1) ^ (1/2)` — even simpler:
      -- `log (q * R + 1) / q → 0` via `Real.isLittleO_log_rpow_atTop` or elementary `log u ≤ 2 * (u^(1/2))`!
      have hlog0 : Tendsto (fun q : ℕ => Real.log ((q : ℝ) * (R'' (Fin.last n) : ℝ) + 1) / (q : ℝ)) atTop (𝓝 0) := by
        rw [Metric.tendsto_atTop]; intro ε hε
        let C : ℝ := (R'' (Fin.last n) : ℝ) + 1
        have hC : 0 < C := by positivity
        let Q₀ : ℕ := max 1 (⌈(2 * Real.sqrt C / ε) ^ 2⌉₊ + 1)
        refine ⟨Q₀, fun q hq => ?_⟩
        have hq1 : 1 ≤ q := le_trans (le_max_left _ _) hq
        have hq_r : (0 : ℝ) < (q : ℝ) := Nat.cast_pos.mpr hq1
        have harg_ge1 : 1 ≤ (q : ℝ) * (R'' (Fin.last n) : ℝ) + 1 := by
          have : 0 ≤ (q : ℝ) * (R'' (Fin.last n) : ℝ) := by positivity
          linarith
        have harg_le : (q : ℝ) * (R'' (Fin.last n) : ℝ) + 1 ≤ C * (q : ℝ) := by
          have hq1r : (1 : ℝ) ≤ (q : ℝ) := by exact_mod_cast hq1
          dsimp only [C]; nlinarith
        have hlog_nn : 0 ≤ Real.log ((q : ℝ) * (R'' (Fin.last n) : ℝ) + 1) := Real.log_nonneg harg_ge1
        have hlog_le : Real.log ((q : ℝ) * (R'' (Fin.last n) : ℝ) + 1) ≤ 2 * Real.sqrt (C * (q : ℝ)) := by
          have h1 := Real.log_le_log (by linarith) harg_le
          have hsq : Real.log (C * (q : ℝ)) = 2 * Real.log (Real.sqrt (C * (q : ℝ))) := by
            rw [Real.log_sqrt (by positivity)]; ring
          have h2 := Real.log_le_sub_one_of_pos (Real.sqrt_pos.mpr (mul_pos hC hq_r))
          linarith
        rw [Real.dist_eq, sub_zero, abs_of_nonneg (div_nonneg hlog_nn hq_r.le)]
        have hsqrt : 2 * Real.sqrt (C * (q : ℝ)) / (q : ℝ) = 2 * Real.sqrt C / Real.sqrt (q : ℝ) := by
          have hq_rt : Real.sqrt (q : ℝ) ≠ 0 := (Real.sqrt_pos.mpr hq_r).ne'
          rw [Real.sqrt_mul hC.le]
          field_simp [hq_r.ne', hq_rt]
          rw [Real.sq_sqrt hq_r.le]
        have hq_big : (2 * Real.sqrt C / ε) ^ 2 < (q : ℝ) := by
          have h1 : ⌈(2 * Real.sqrt C / ε) ^ 2⌉₊ + 1 ≤ q := le_trans (le_max_right _ _) hq
          have h2 : (2 * Real.sqrt C / ε) ^ 2 ≤ (⌈(2 * Real.sqrt C / ε) ^ 2⌉₊ : ℝ) := Nat.le_ceil _
          have h3 : (⌈(2 * Real.sqrt C / ε) ^ 2⌉₊ : ℝ) + 1 ≤ (q : ℝ) := by exact_mod_cast h1
          linarith
        have hrt_big : 2 * Real.sqrt C / ε < Real.sqrt (q : ℝ) := by
          have h := Real.sqrt_lt_sqrt (sq_nonneg _) hq_big
          rwa [Real.sqrt_sq (by positivity)] at h
        have hdiv_lt : 2 * Real.sqrt C / Real.sqrt (q : ℝ) < ε := by
          rw [div_lt_iff₀ (Real.sqrt_pos.mpr hq_r)]
          have := (div_lt_iff₀ hε).mp hrt_big; linarith
        exact lt_of_le_of_lt ((div_le_div_of_nonneg_right hlog_le hq_r.le).trans_eq hsqrt) hdiv_lt
      have hscaled := (hlog0.const_mul (P.scale * (n : ℝ) / (m : ℝ)))
      rw [mul_zero] at hscaled
      refine hscaled.congr fun q => by ring
    rw [add_zero] at hlim
    refine ge_of_tendsto hlim ?_
    filter_upwards [eventually_ge_atTop 1] with q hq
    have hq_pos : 0 < q := hq
    have hqm : 0 < q * m := Nat.mul_pos hq_pos hm_pos
    have h1' := homVal_le_homVal_mul hn P' hm_pos hq_pos R' (fun i => f i.castSucc)
    have h2' := homVal_le_homVal_mul (by omega : 0 < n + 1) P hm_pos hq_pos R'' (fun i => f i + s)
    obtain ⟨k, hk_mem, hfin⟩ := homB_delete_last_finite hn P hqm (fun i => q * R' i) (fun i => q * R'' i)
    have hk_le : ∀ i : Fin n, (k i).1 ≤ q * R' i := (Finset.mem_filter.mp hk_mem).2.1
    have hk_sum : ∑ i : Fin n, (k i).1 ≤ q * R'' (Fin.last n) := (Finset.mem_filter.mp hk_mem).2.2
    have hcard_le : ((Finset.univ.filter (fun k : Fin n → Fin (q * R'' (Fin.last n) + 1) =>
        (∀ i : Fin n, (k i).1 ≤ q * R' i) ∧ ∑ i : Fin n, (k i).1 ≤ q * R'' (Fin.last n))).card : ℝ) ≤
        ((q * R'' (Fin.last n) + 1 : ℕ) : ℝ) ^ n := by
      have hnat : (Finset.univ.filter (fun k : Fin n → Fin (q * R'' (Fin.last n) + 1) =>
          (∀ i : Fin n, (k i).1 ≤ q * R' i) ∧ ∑ i : Fin n, (k i).1 ≤ q * R'' (Fin.last n))).card ≤
          (q * R'' (Fin.last n) + 1) ^ n := by
        calc _ ≤ (Finset.univ : Finset (Fin n → Fin (q * R'' (Fin.last n) + 1))).card := Finset.card_filter_le _ _
          _ = (q * R'' (Fin.last n) + 1) ^ n := by simp
      exact_mod_cast hnat
    have hcard_pos : 0 < (Finset.univ.filter (fun k : Fin n → Fin (q * R'' (Fin.last n) + 1) =>
        (∀ i : Fin n, (k i).1 ≤ q * R' i) ∧ ∑ i : Fin n, (k i).1 ≤ q * R'' (Fin.last n))).card :=
      Finset.card_pos.mpr ⟨k, hk_mem⟩
    have hlog_card : Real.log ((Finset.univ.filter (fun k : Fin n → Fin (q * R'' (Fin.last n) + 1) =>
        (∀ i : Fin n, (k i).1 ≤ q * R' i) ∧ ∑ i : Fin n, (k i).1 ≤ q * R'' (Fin.last n))).card : ℝ) ≤
        (n : ℝ) * Real.log ((q : ℝ) * (R'' (Fin.last n) : ℝ) + 1) := by
      have h := Real.log_le_log (Nat.cast_pos.mpr hcard_pos) hcard_le
      rw [Real.log_pow] at h; push_cast at h; exact h
    rw [← hrel_eval (q * m) hqm (fun i => q * R' i),
      ← hrel_eval (q * m) hqm (fun i => q * R'' i.castSucc + (k i).1)] at hfin
    have hB1 := homVal_le_homB (by omega : 0 < n + 1) P hD hf hqm
      (Fin.snoc (fun i => q * R' i - (k i).1) (q * R'' (Fin.last n)))
    have hB2 := homVal_le_homB hn P' hD' hf's_pos hqm (fun i => q * R'' i.castSucc + (k i).1)
    dsimp only [homVal] at h1' h2' hB1 hB2
    have hqm_r : (0 : ℝ) < ((q * m : ℕ) : ℝ) := Nat.cast_pos.mpr hqm
    have hcost : (∑ i : Fin (n + 1), f i * ((Fin.snoc (α := fun _ => ℕ) (fun i => q * R' i - (k i).1) (q * R'' (Fin.last n)) i) : ℝ)) +
        (∑ i : Fin n, (f i.castSucc + s) * ((q * R'' i.castSucc + (k i).1 : ℕ) : ℝ)) ≤
        (∑ i : Fin n, f i.castSucc * ((q * R' i : ℕ) : ℝ)) +
        (∑ i : Fin (n + 1), (f i + s) * ((q * R'' i : ℕ) : ℝ)) := by
      rw [Fin.sum_univ_castSucc, Fin.sum_univ_castSucc (f := fun i => (f i + s) * ((q * R'' i : ℕ) : ℝ))]
      simp only [Fin.snoc_castSucc, Fin.snoc_last]
      have hterm_eq : ∀ i : Fin n,
          f i.castSucc * ((q * R' i - (k i).1 : ℕ) : ℝ) + (f i.castSucc + s) * ((q * R'' i.castSucc + (k i).1 : ℕ) : ℝ) =
          f i.castSucc * ((q * R' i : ℕ) : ℝ) + (f i.castSucc + s) * ((q * R'' i.castSucc : ℕ) : ℝ) + s * ((k i).1 : ℝ) := by
        intro i; rw [Nat.cast_sub (hk_le i), Nat.cast_add]; ring
      have hsum_comb : (∑ i : Fin n, f i.castSucc * ((q * R' i - (k i).1 : ℕ) : ℝ)) +
          (∑ i : Fin n, (f i.castSucc + s) * ((q * R'' i.castSucc + (k i).1 : ℕ) : ℝ)) =
          (∑ i : Fin n, f i.castSucc * ((q * R' i : ℕ) : ℝ)) +
          (∑ i : Fin n, (f i.castSucc + s) * ((q * R'' i.castSucc : ℕ) : ℝ)) +
          s * (∑ i : Fin n, ((k i).1 : ℝ)) := by
        rw [← Finset.sum_add_distrib]; simp_rw [hterm_eq, Finset.sum_add_distrib, ← Finset.mul_sum]
      have hks : (∑ i : Fin n, ((k i).1 : ℝ)) ≤ ((q * R'' (Fin.last n) : ℕ) : ℝ) := by exact_mod_cast hk_sum
      have hks_mul := mul_le_mul_of_nonneg_left hks hs.le
      linarith
    have hB1' := (div_le_iff₀ hqm_r).mp hB1
    have hB2' := (div_le_iff₀ hqm_r).mp hB2
    have htot_num : (P'.eval (homMulObj K (q * m) (fun i => q * R' i)) - ∑ i : Fin n, f i.castSucc * ((q * R' i : ℕ) : ℝ)) +
        (P.eval (homMulObj K (q * m) (fun i => q * R'' i)) - ∑ i : Fin (n + 1), (f i + s) * ((q * R'' i : ℕ) : ℝ)) ≤
        (homB (by omega : 0 < n + 1) P f + homB hn P' (fun i => f i.castSucc + s)) * ((q * m : ℕ) : ℝ) +
        P.scale * (n : ℝ) * Real.log ((q : ℝ) * (R'' (Fin.last n) : ℝ) + 1) := by
      have hlog_sc := mul_le_mul_of_nonneg_left hlog_card hD.le
      linarith
    have hdiv := div_le_div_of_nonneg_right htot_num hqm_r.le
    rw [add_div, add_div, mul_div_cancel_right₀ _ hqm_r.ne', Nat.cast_mul q m] at hdiv
    rw [Nat.cast_mul q m] at h1' h2'
    dsimp only [homVal]
    linarith
  -- Take sup over `(m', r')` and `(m'', r'')`
  have h1 : homB hn P' (fun i => f i.castSucc) ≤
      homB (by omega : 0 < n + 1) P f + homB hn P' (fun i => f i.castSucc + s) -
      homB (by omega : 0 < n + 1) P (fun i => f i + s) := by
    refine homB_le hn P' _ _ fun m' hm' r' => ?_
    have h2 : homB (by omega : 0 < n + 1) P (fun i => f i + s) ≤
        homB (by omega : 0 < n + 1) P f + homB hn P' (fun i => f i.castSucc + s) -
        homVal hn P' m' r' (fun i => f i.castSucc) := by
      refine homB_le (by omega : 0 < n + 1) P _ _ fun m'' hm'' r'' => ?_
      linarith [hpair m' hm' r' m'' hm'' r'']
    linarith
  linarith

private lemma homB_perm_inputs {K : Type} [Field K] [Infinite K] {n : ℕ} (hn : 0 < n)
    (X : SpectralSpace K) (x : Fin (n + 1) → X.carrier)
    (σ : Equiv.Perm (Fin n)) (f : Fin n → ℝ) :
    let σ_ext : Equiv.Perm (Fin (n + 1)) :=
      { toFun := Fin.lastCases (Fin.last n) (fun i => (σ i).castSucc)
        invFun := Fin.lastCases (Fin.last n) (fun i => (σ.symm i).castSucc)
        left_inv := Fin.lastCases (by dsimp only; rw [Fin.lastCases_last, Fin.lastCases_last]) (fun i => by simp)
        right_inv := Fin.lastCases (by dsimp only; rw [Fin.lastCases_last, Fin.lastCases_last]) (fun i => by simp) }
    homB hn (X.price (by omega : 1 < n + 1) (x ∘ σ_ext)) (f ∘ σ) =
      homB hn (X.price (by omega : 1 < n + 1) x) f := by
  intro σ_ext
  have heval_eq : ∀ (m : ℕ) (hm : 0 < m) (r : Fin n → ℕ),
      (X.price (by omega : 1 < n + 1) (x ∘ σ_ext)).eval (homMulObj K m r) =
      (X.price (by omega : 1 < n + 1) x).eval (homMulObj K m (r ∘ σ.symm)) := by
    intro m hm r
    rw [X.price_relabel (by omega) (by omega) σ_ext x _ (homMulObj_ne_zero hm r)]
    have hdeg : ∀ t : Fin (n + 1), homDegAt r (σ_ext.symm t) = homDegAt (r ∘ σ.symm) t := fun t => by
      refine Fin.lastCases ?_ (fun i => ?_) t
      · simp only [σ_ext, Equiv.coe_fn_symm_mk, Fin.lastCases_last, homDegAt_last]
        exact (Equiv.sum_comp σ.symm r).symm
      · simp only [σ_ext, Equiv.coe_fn_symm_mk, Fin.lastCases_castSucc, homDegAt_castSucc, Function.comp_apply]
    have hiso : MME.TensorObj.Isomorphic (relabelObj K σ_ext (homMulObj K m r)) (homMulObj K m (r ∘ σ.symm)) := by
      unfold homMulObj ftypeTensor
      refine (relabelObj_coordTensor_perm_iso σ_ext _ _).trans ?_
      let e (t : Fin (n + 1)) : Fin (Fintype.card (HomDeg m (homDegAt r (σ_ext.symm t)))) ≃
          Fin (Fintype.card (HomDeg m (homDegAt (r ∘ σ.symm) t))) :=
        (Fintype.equivFin _).symm.trans ((Equiv.cast (congrArg (HomDeg m) (hdeg t))).trans (Fintype.equivFin _))
      refine coordTensor_iso_of_equiv e _ _ fun idx => ?_
      have hcast_val : ∀ {d₁ d₂ : ℕ} (hd : d₁ = d₂) (α : HomDeg m d₁) (j : Fin m),
          (((Equiv.cast (congrArg (HomDeg m) hd)) α).1 j).1 = (α.1 j).1 := by
        intro d₁ d₂ hd α j; subst hd; rfl
      have hval : ∀ (t : Fin (n + 1)) (j : Fin m),
          (((Fintype.equivFin (HomDeg m (homDegAt (r ∘ σ.symm) t))).symm (e t (idx t))).1 j).1 =
          (((Fintype.equivFin (HomDeg m (homDegAt r (σ_ext.symm t)))).symm (idx t)).1 j).1 := fun t j => by
        dsimp only [e]; simp only [Equiv.trans_apply, Equiv.symm_apply_apply]
        exact hcast_val (hdeg t) _ j
      refine if_congr (forall_congr' fun j => ?_) rfl rfl
      have hlast : (σ_ext (Fin.last n)) = Fin.last n := by simp [σ_ext]
      have hcast : ∀ i : Fin n, σ_ext i.castSucc = (σ i).castSucc := fun i => by simp [σ_ext]
      have hidx_finCongr : ∀ (u v : Fin (n + 1)) (huv : σ_ext.symm v = u)
          (hpf : Fintype.card (HomDeg m (homDegAt r (σ_ext.symm v))) = Fintype.card (HomDeg m (homDegAt r u))),
          (((Fintype.equivFin (HomDeg m (homDegAt r u))).symm (finCongr hpf (idx v))).1 j).1 =
          (((Fintype.equivFin (HomDeg m (homDegAt r (σ_ext.symm v)))).symm (idx v)).1 j).1 := by
        intro u v huv hpf; subst huv; rfl
      have hidx_congr : ∀ a b : Fin (n + 1), a = b →
          (((Fintype.equivFin (HomDeg m (homDegAt r (σ_ext.symm a)))).symm (idx a)).1 j).1 =
          (((Fintype.equivFin (HomDeg m (homDegAt r (σ_ext.symm b)))).symm (idx b)).1 j).1 := by
        rintro a _ rfl; rfl
      have h1 : (((Fintype.equivFin (HomDeg m (homDegAt r (Fin.last n)))).symm
            (finCongr (by simp) (idx (σ_ext (Fin.last n))))).1 j).1 =
          (((Fintype.equivFin (HomDeg m (homDegAt (r ∘ σ.symm) (Fin.last n)))).symm (e (Fin.last n) (idx (Fin.last n)))).1 j).1 := by
        rw [hval (Fin.last n) j, hidx_finCongr (Fin.last n) (σ_ext (Fin.last n)) (Equiv.symm_apply_apply σ_ext _)]
        exact hidx_congr _ _ hlast
      have h2 : (∑ i : Fin n, (((Fintype.equivFin (HomDeg m (homDegAt r i.castSucc))).symm
            (finCongr (by simp) (idx (σ_ext i.castSucc)))).1 j).1) =
          ∑ i : Fin n, (((Fintype.equivFin (HomDeg m (homDegAt (r ∘ σ.symm) i.castSucc))).symm (e i.castSucc (idx i.castSucc))).1 j).1 := by
        rw [← Equiv.sum_comp σ.symm]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [hval i.castSucc j, hidx_finCongr ((σ.symm i).castSucc) (σ_ext (σ.symm i).castSucc) (Equiv.symm_apply_apply σ_ext _)]
        exact hidx_congr _ _ (by simp [σ_ext])
      rw [h1, h2]
    have hne : (relabelObj K σ_ext (homMulObj K m r)).t ≠ 0 := by
      intro h0; obtain ⟨g, hg⟩ := hiso.2; rw [h0, map_zero] at hg
      exact homMulObj_ne_zero hm _ hg.symm
    exact pb_eval_iso (X.price (by omega : 1 < n + 1) x) hiso hne (homMulObj_ne_zero hm _)
  unfold homB
  congr 1; ext y
  constructor
  · rintro ⟨m, hm, r, rfl⟩
    refine ⟨m, hm, r ∘ σ.symm, ?_⟩
    dsimp only [homVal]; rw [heval_eq m hm r]
    congr 2; rw [← Equiv.sum_comp σ.symm]
    exact Finset.sum_congr rfl fun i _ => by simp
  · rintro ⟨m, hm, r, rfl⟩
    refine ⟨m, hm, r ∘ σ, ?_⟩
    dsimp only [homVal]
    have hback : (r ∘ σ) ∘ σ.symm = r := by funext i; simp
    rw [heval_eq m hm (r ∘ σ), hback]
    congr 2; rw [← Equiv.sum_comp σ]
    exact Finset.sum_congr rfl fun i _ => by simp

private def homDegCast {m d₁ d₂ : ℕ} (h : d₁ = d₂) (a : HomDeg m d₁) : HomDeg m d₂ :=
  Equiv.cast (congrArg (HomDeg m) h) a

private lemma homDegCast_val {m d₁ d₂ : ℕ} (h : d₁ = d₂) (a : HomDeg m d₁) (j : Fin m) :
    ((homDegCast h a).1 j).1 = (a.1 j).1 := by
  subst h; rfl

private def homDegAdd {m d₁ d₂ : ℕ} (a : HomDeg m d₁) (b : HomDeg m d₂) : HomDeg m (d₁ + d₂) :=
  ⟨fun j => ⟨(a.1 j).1 + (b.1 j).1, by
      have h1 : (a.1 j).1 ≤ d₁ :=
        le_trans (Finset.single_le_sum (f := fun u => (a.1 u).1) (fun _ _ => Nat.zero_le _) (Finset.mem_univ j)) (le_of_eq a.2)
      have h2 : (b.1 j).1 ≤ d₂ :=
        le_trans (Finset.single_le_sum (f := fun u => (b.1 u).1) (fun _ _ => Nat.zero_le _) (Finset.mem_univ j)) (le_of_eq b.2)
      omega⟩, by rw [Finset.sum_add_distrib, a.2, b.2]⟩

private lemma relabelObj_homMul_ne_zero {K : Type} [Field K] {n m k : ℕ} (hm : 0 < m)
    (r : Fin n → ℕ) (g : Fin (n + 1) → Fin k) :
    (relabelObj K g (homMulObj K m r)).t ≠ 0 := by
  intro h0
  let I_r (s : Fin (n + 1)) := HomDeg m (homDegAt r s)
  let ev (t : Fin k) :
      PiTensorProduct K (fun a : { s : Fin (n + 1) // g s = t } => Fin (Fintype.card (I_r a.1)) → K) →ₗ[K] K :=
    PiTensorProduct.lift
      { toFun := fun v => ∏ a : { s : Fin (n + 1) // g s = t }, v a (Fintype.equivFin (I_r a.1) (homDegZero hm _))
        map_update_add' := fun v a₀ x y => by
          rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ a₀),
            ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ a₀),
            ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ a₀)]
          simp only [Function.update_self, Pi.add_apply]
          have hrest : ∀ z, (∏ a ∈ Finset.univ.erase a₀, Function.update v a₀ z a (Fintype.equivFin (I_r a.1) (homDegZero hm _))) =
              ∏ a ∈ Finset.univ.erase a₀, v a (Fintype.equivFin (I_r a.1) (homDegZero hm _)) := fun z =>
            Finset.prod_congr rfl fun a ha => by rw [Function.update_of_ne (Finset.ne_of_mem_erase ha)]
          rw [hrest (x + y), hrest x, hrest y, add_mul]
        map_update_smul' := fun v a₀ c x => by
          rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ a₀),
            ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ a₀)]
          simp only [Function.update_self, Pi.smul_apply, smul_eq_mul]
          have hrest : ∀ z, (∏ a ∈ Finset.univ.erase a₀, Function.update v a₀ z a (Fintype.equivFin (I_r a.1) (homDegZero hm _))) =
              ∏ a ∈ Finset.univ.erase a₀, v a (Fintype.equivFin (I_r a.1) (homDegZero hm _)) := fun z =>
            Finset.prod_congr rfl fun a ha => by rw [Function.update_of_ne (Finset.ne_of_mem_erase ha)]
          rw [hrest (c • x), hrest x, mul_assoc] }
  have hval0 : (constantBaseRingEquiv (Fin k) K) (PiTensorProduct.map ev (relabelObj K g (homMulObj K m r)).t) = 0 := by
    erw [h0, map_zero]
  have hval1 : (constantBaseRingEquiv (Fin k) K) (PiTensorProduct.map ev (relabelObj K g (homMulObj K m r)).t) = 1 := by
    let Lr := PiTensorProduct.lift (relabelMultilinear K g (homMulObj K m r))
    have hsum : Lr (homMulObj K m r).t =
        ∑ idx : ∀ s : Fin (n + 1), Fin (Fintype.card (I_r s)),
          (if ∀ j : Fin m, (((Fintype.equivFin (I_r (Fin.last n))).symm (idx (Fin.last n))).1 j).1 =
              ∑ i : Fin n, (((Fintype.equivFin (I_r i.castSucc)).symm (idx i.castSucc)).1 j).1 then (1 : K) else 0) •
            Lr (tprod K (s := (homMulObj K m r).V) (fun s => (Pi.single (idx s) (1 : K) : Fin (Fintype.card (I_r s)) → K))) := by
      show Lr (∑ idx, _ • tprod K (s := (homMulObj K m r).V) _) = _
      rw [map_sum]; exact Finset.sum_congr rfl fun idx _ => map_smul Lr _ _
    change (constantBaseRingEquiv (Fin k) K) (PiTensorProduct.map ev (Lr (homMulObj K m r).t)) = 1
    erw [hsum, map_sum, map_sum]
    rw [Finset.sum_eq_single (fun s => Fintype.equivFin (I_r s) (homDegZero hm _))]
    · erw [map_smul, map_smul]
      have hcond : ∀ j : Fin m, ((homDegZero hm (homDegAt r (Fin.last n))).1 j).1 =
          ∑ i : Fin n, ((homDegZero hm (homDegAt r i.castSucc)).1 j).1 := fun j => by
        by_cases hj : j = ⟨0, hm⟩
        · subst hj; simp [homDegZero, homDegAt_last, homDegAt_castSucc]
        · simp [homDegZero, hj]
      simp only [Equiv.symm_apply_apply, if_pos hcond, one_smul]
      let v0 : ∀ s : Fin (n + 1), (homMulObj K m r).V s := fun s => Pi.single (Fintype.equivFin (I_r s) (homDegZero hm _)) (1 : K)
      have hl : Lr (tprod K v0) = relabelMultilinear K g (homMulObj K m r) v0 := PiTensorProduct.lift.tprod v0
      erw [hl]
      change (constantBaseRingEquiv (Fin k) K)
        (PiTensorProduct.map ev (tprod K fun t : Fin k => tprod K (fun a : { s : Fin (n + 1) // g s = t } => (v0 a.1 : Fin (Fintype.card (I_r a.1)) → K)))) = 1
      rw [PiTensorProduct.map_tprod, constantBaseRingEquiv_tprod]
      refine Finset.prod_eq_one fun t _ => ?_
      dsimp only [ev]; erw [PiTensorProduct.lift.tprod]
      change (∏ a : { s : Fin (n + 1) // g s = t },
        (Pi.single (Fintype.equivFin (I_r a.1) (homDegZero hm _)) (1 : K) : Fin (Fintype.card (I_r a.1)) → K)
          (Fintype.equivFin (I_r a.1) (homDegZero hm _))) = 1
      exact Finset.prod_eq_one fun a _ => Pi.single_eq_same _ _
    · intro idx _ hne
      erw [map_smul, map_smul]
      have hex : ∃ s : Fin (n + 1), idx s ≠ Fintype.equivFin (I_r s) (homDegZero hm _) := by
        by_contra hall; push Not at hall; exact hne (funext hall)
      obtain ⟨s₀, hs₀⟩ := hex
      let v : ∀ s : Fin (n + 1), (homMulObj K m r).V s := fun s => Pi.single (idx s) (1 : K)
      have hl : Lr (tprod K v) = relabelMultilinear K g (homMulObj K m r) v := PiTensorProduct.lift.tprod v
      erw [hl]
      change _ • (constantBaseRingEquiv (Fin k) K)
        (PiTensorProduct.map ev (tprod K fun t : Fin k => tprod K (fun a : { s : Fin (n + 1) // g s = t } => (v a.1 : Fin (Fintype.card (I_r a.1)) → K)))) = 0
      rw [PiTensorProduct.map_tprod, constantBaseRingEquiv_tprod]
      refine smul_eq_zero_of_right _ (Finset.prod_eq_zero (Finset.mem_univ (g s₀)) ?_)
      dsimp only [ev]; erw [PiTensorProduct.lift.tprod]
      change (∏ a : { s : Fin (n + 1) // g s = g s₀ },
        (Pi.single (idx a.1) (1 : K) : Fin (Fintype.card (I_r a.1)) → K)
          (Fintype.equivFin (I_r a.1) (homDegZero hm _))) = 0
      exact Finset.prod_eq_zero (Finset.mem_univ (⟨s₀, rfl⟩ : { s : Fin (n + 1) // g s = g s₀ }))
        (Pi.single_eq_of_ne (Ne.symm hs₀) _)
    · intro h; exact absurd (Finset.mem_univ _) h
  rw [hval1] at hval0; exact one_ne_zero hval0

private lemma relabel_g0_homMul_restrict {K : Type} [Field K] {n m : ℕ} (_hm : 0 < m)
    (r : Fin (n + 1) → ℕ) :
    let g0 : Fin (n + 2) → Fin (n + 1) := fun s => if h : s.1 < n then ⟨s.1, by omega⟩ else Fin.last n
    MME.TensorObj.Restrict (relabelObj K g0 (homMulObj K m r)) (homMulObj K m (Fin.init r)) := by
  intro g0
  let r_init : Fin n → ℕ := Fin.init r
  let I_r (s : Fin (n + 2)) := HomDeg m (homDegAt r s)
  let I_0 (t : Fin (n + 1)) := HomDeg m (homDegAt r_init t)
  have hlast_ne_pen : Fin.last (n + 1) ≠ (Fin.last n).castSucc := fun h => by
    have := congrArg Fin.val h; simp at this
  have hdeg_i : ∀ i : Fin n, homDegAt r i.castSucc.castSucc = homDegAt r_init i.castSucc := fun i =>
    (homDegAt_castSucc r i.castSucc).trans (homDegAt_castSucc r_init i).symm
  have hdeg_sum : homDegAt r_init (Fin.last n) + homDegAt r (Fin.last n).castSucc = homDegAt r (Fin.last (n + 1)) := by
    rw [homDegAt_last, homDegAt_last, Fin.sum_univ_castSucc, homDegAt_castSucc]; rfl
  let mkLast (γ : I_0 (Fin.last n)) (βe : I_r (Fin.last n).castSucc)
      (a : { s : Fin (n + 2) // g0 s = Fin.last n }) : I_r a.1 :=
    if ha : a.1 = (Fin.last n).castSucc then ha.symm ▸ βe
    else
      have ha_last : a.1 = Fin.last (n + 1) := Fin.ext (by
        have hga := a.2; dsimp only [g0] at hga
        split_ifs at hga with hlt
        · have := congrArg Fin.val hga; simp at this; omega
        · have hne : a.1.1 ≠ n := fun h => ha (Fin.ext h); have := a.1.2; simp only [Fin.val_last]; omega)
      ha_last.symm ▸ homDegCast hdeg_sum (homDegAdd γ βe)
  let mkOther (t : Fin (n + 1)) (ht : t ≠ Fin.last n) (γ : I_0 t)
      (a : { s : Fin (n + 2) // g0 s = t }) : I_r a.1 :=
    have hlt : t.1 < n := lt_of_le_of_ne (Nat.le_of_lt_succ t.2) (fun h => ht (Fin.ext h))
    have ha_eq : a.1 = (⟨t.1, hlt⟩ : Fin n).castSucc.castSucc := Fin.ext (by
      have hga := a.2; dsimp only [g0] at hga
      split_ifs at hga with h1
      · have := congrArg Fin.val hga; simpa using this
      · exfalso; exact ht hga.symm)
    have hd : homDegAt r_init t = homDegAt r a.1 := by
      have hit : (⟨t.1, hlt⟩ : Fin n).castSucc = t := Fin.ext rfl
      rw [ha_eq, hdeg_i ⟨t.1, hlt⟩, hit]
    homDegCast hd γ
  let phi (t : Fin (n + 1)) : (Fin (Fintype.card (I_0 t)) → K) →ₗ[K]
      PiTensorProduct K (fun a : { s : Fin (n + 2) // g0 s = t } => Fin (Fintype.card (I_r a.1)) → K) :=
    if ht : t = Fin.last n then
      { toFun := fun v =>
          ∑ γ : I_0 t, v (Fintype.equivFin (I_0 t) γ) •
            ∑ βe : I_r (Fin.last n).castSucc,
              tprod K (s := fun a : { s : Fin (n + 2) // g0 s = t } => Fin (Fintype.card (I_r a.1)) → K) fun a =>
                Pi.single (Fintype.equivFin (I_r a.1) (mkLast (ht ▸ γ) βe ⟨a.1, a.2.trans ht⟩)) (1 : K)
        map_add' := fun u v => by simp_rw [Pi.add_apply, add_smul]; rw [Finset.sum_add_distrib]
        map_smul' := fun c v => by simp_rw [Pi.smul_apply, smul_eq_mul, mul_smul]; rw [← Finset.smul_sum]; rfl }
    else
      { toFun := fun v =>
          ∑ γ : I_0 t, v (Fintype.equivFin (I_0 t) γ) •
            tprod K (s := fun a : { s : Fin (n + 2) // g0 s = t } => Fin (Fintype.card (I_r a.1)) → K) fun a =>
              Pi.single (Fintype.equivFin (I_r a.1) (mkOther t ht γ a)) (1 : K)
        map_add' := fun u v => by simp_rw [Pi.add_apply, add_smul]; rw [Finset.sum_add_distrib]
        map_smul' := fun c v => by simp_rw [Pi.smul_apply, smul_eq_mul, mul_smul]; rw [← Finset.smul_sum]; rfl }
  refine ⟨phi, ?_⟩
  let Lr := PiTensorProduct.lift (relabelMultilinear K g0 (homMulObj K m r))
  change PiTensorProduct.map phi (homMulObj K m r_init).t = Lr (homMulObj K m r).t
  have hphi_tprod : ∀ (γs : ∀ t : Fin (n + 1), I_0 t),
      PiTensorProduct.map phi (tprod K (s := (homMulObj K m r_init).V)
        (fun t => (Pi.single (Fintype.equivFin (I_0 t) (γs t)) (1 : K) : Fin (Fintype.card (I_0 t)) → K))) =
      ∑ βe : I_r (Fin.last n).castSucc,
        tprod K (fun t : Fin (n + 1) =>
          tprod K (s := fun a : { s : Fin (n + 2) // g0 s = t } => Fin (Fintype.card (I_r a.1)) → K) fun a =>
            if ht : t = Fin.last n then
              Pi.single (Fintype.equivFin (I_r a.1) (mkLast (ht ▸ γs t) βe ⟨a.1, a.2.trans ht⟩)) (1 : K)
            else
              Pi.single (Fintype.equivFin (I_r a.1) (mkOther t ht (γs t) a)) (1 : K)) := by
    intro γs
    erw [PiTensorProduct.map_tprod]
    have hphi_each : ∀ t : Fin (n + 1), phi t (Pi.single (Fintype.equivFin (I_0 t) (γs t)) (1 : K)) =
        if ht : t = Fin.last n then
          ∑ βe : I_r (Fin.last n).castSucc,
            tprod K (s := fun a : { s : Fin (n + 2) // g0 s = t } => Fin (Fintype.card (I_r a.1)) → K) fun a =>
              Pi.single (Fintype.equivFin (I_r a.1) (mkLast (ht ▸ γs t) βe ⟨a.1, a.2.trans ht⟩)) (1 : K)
        else
          tprod K (s := fun a : { s : Fin (n + 2) // g0 s = t } => Fin (Fintype.card (I_r a.1)) → K) fun a =>
            Pi.single (Fintype.equivFin (I_r a.1) (mkOther t ht (γs t) a)) (1 : K) := by
      intro t; dsimp only [phi]; split_ifs with ht
      · change ∑ γ : I_0 t, (Pi.single (Fintype.equivFin (I_0 t) (γs t)) (1 : K) : Fin (Fintype.card (I_0 t)) → K) (Fintype.equivFin (I_0 t) γ) • _ = _
        rw [Finset.sum_eq_single (γs t)]
        · simp
        · intro γ _ hγ; rw [Pi.single_eq_of_ne (fun h => hγ ((Fintype.equivFin (I_0 t)).injective h)), zero_smul]
        · intro h; exact absurd (Finset.mem_univ _) h
      · change ∑ γ : I_0 t, (Pi.single (Fintype.equivFin (I_0 t) (γs t)) (1 : K) : Fin (Fintype.card (I_0 t)) → K) (Fintype.equivFin (I_0 t) γ) • _ = _
        rw [Finset.sum_eq_single (γs t)]
        · simp
        · intro γ _ hγ; rw [Pi.single_eq_of_ne (fun h => hγ ((Fintype.equivFin (I_0 t)).injective h)), zero_smul]
        · intro h; exact absurd (Finset.mem_univ _) h
    let baseV : ∀ t : Fin (n + 1), PiTensorProduct K (fun a : { s : Fin (n + 2) // g0 s = t } => Fin (Fintype.card (I_r a.1)) → K) :=
      fun t => phi t (Pi.single (Fintype.equivFin (I_0 t) (γs t)) (1 : K))
    have hupd : (fun t => phi t (Pi.single (Fintype.equivFin (I_0 t) (γs t)) (1 : K))) =
        Function.update baseV (Fin.last n)
          (∑ βe : I_r (Fin.last n).castSucc,
            tprod K (s := fun a : { s : Fin (n + 2) // g0 s = Fin.last n } => Fin (Fintype.card (I_r a.1)) → K) fun a =>
              Pi.single (Fintype.equivFin (I_r a.1) (mkLast (γs (Fin.last n)) βe a)) (1 : K)) := by
      funext t; by_cases ht : t = Fin.last n
      · subst ht; rw [Function.update_self, hphi_each, dif_pos rfl]
      · rw [Function.update_of_ne ht]
    change tprod K (fun t => phi t (Pi.single (Fintype.equivFin (I_0 t) (γs t)) (1 : K))) = _
    rw [hupd, MultilinearMap.map_update_sum]
    refine Finset.sum_congr rfl fun βe _ => ?_
    congr 1; funext t; by_cases ht : t = Fin.last n
    · subst ht; rw [Function.update_self]; simp
    · rw [Function.update_of_ne ht]; dsimp only [baseV]; rw [hphi_each t, dif_neg ht]; simp [ht]
  have hLHS_sum : PiTensorProduct.map phi (homMulObj K m r_init).t =
      ∑ γs : ∀ t : Fin (n + 1), I_0 t,
        (if ∀ j : Fin m, ((γs (Fin.last n)).1 j).1 = ∑ i : Fin n, ((γs i.castSucc).1 j).1 then (1 : K) else 0) •
          PiTensorProduct.map phi (tprod K (s := (homMulObj K m r_init).V)
            (fun t => (Pi.single (Fintype.equivFin (I_0 t) (γs t)) (1 : K) : Fin (Fintype.card (I_0 t)) → K))) := by
    let eq0 : (∀ t : Fin (n + 1), Fin (Fintype.card (I_0 t))) ≃ (∀ t : Fin (n + 1), I_0 t) :=
      Equiv.piCongrRight fun t => (Fintype.equivFin (I_0 t)).symm
    show PiTensorProduct.map phi (∑ idx, _ • tprod K (s := (homMulObj K m r_init).V) _) = _
    rw [map_sum, ← Equiv.sum_comp eq0.symm]
    refine Finset.sum_congr rfl fun γs _ => ?_
    erw [map_smul]; congr 1
    refine if_congr (forall_congr' fun j => ?_) rfl rfl
    simp only [I_0, eq0, Equiv.piCongrRight_symm_apply, Pi.map_apply, Equiv.symm_symm, Equiv.symm_apply_apply]
  have hRHS_sum : Lr (homMulObj K m r).t =
      ∑ αs : ∀ s : Fin (n + 2), I_r s,
        (if ∀ j : Fin m, ((αs (Fin.last (n + 1))).1 j).1 = ∑ i : Fin (n + 1), ((αs i.castSucc).1 j).1 then (1 : K) else 0) •
          tprod K (fun t : Fin (n + 1) =>
            tprod K (s := fun a : { s : Fin (n + 2) // g0 s = t } => Fin (Fintype.card (I_r a.1)) → K) fun a =>
              Pi.single (Fintype.equivFin (I_r a.1) (αs a.1)) (1 : K)) := by
    let eqr : (∀ s : Fin (n + 2), Fin (Fintype.card (I_r s))) ≃ (∀ s : Fin (n + 2), I_r s) :=
      Equiv.piCongrRight fun s => (Fintype.equivFin (I_r s)).symm
    show Lr (∑ idx, _ • tprod K (s := (homMulObj K m r).V) _) = _
    rw [map_sum, ← Equiv.sum_comp eqr.symm]
    refine Finset.sum_congr rfl fun αs _ => ?_
    rw [map_smul]; congr 1
    · refine if_congr (forall_congr' fun j => ?_) rfl rfl
      simp only [I_r, eqr, Equiv.piCongrRight_symm_apply, Pi.map_apply, Equiv.symm_symm, Equiv.symm_apply_apply]
    · dsimp only [Lr]
      let w : ∀ s : Fin (n + 2), (homMulObj K m r).V s := fun s => Pi.single (Fintype.equivFin (I_r s) (αs s)) (1 : K)
      have harg : (fun s : Fin (n + 2) => (Pi.single (eqr.symm αs s) (1 : K) : (homMulObj K m r).V s)) = w :=
        funext fun s => by simp [w, eqr]
      rw [harg]
      exact PiTensorProduct.lift.tprod w
  rw [hLHS_sum, hRHS_sum]
  simp_rw [hphi_tprod, Finset.smul_sum]
  rw [← Fintype.sum_prod_type']
  let toA (p : (∀ t : Fin (n + 1), I_0 t) × I_r (Fin.last n).castSucc) : ∀ s : Fin (n + 2), I_r s := fun s =>
    if hs : s.1 < n then
      have hcs : (⟨s.1, hs⟩ : Fin n).castSucc.castSucc = s := Fin.ext rfl
      homDegCast ((hdeg_i ⟨s.1, hs⟩).symm.trans (congrArg (homDegAt r) hcs)) (p.1 (⟨s.1, hs⟩ : Fin n).castSucc)
    else if hs2 : s = (Fin.last n).castSucc then hs2.symm ▸ p.2
    else
      have hs_last : s = Fin.last (n + 1) := Fin.ext (by
        have hne : s.1 ≠ n := fun h => hs2 (Fin.ext h); have := s.2; simp only [Fin.val_last]; omega)
      hs_last.symm ▸ homDegCast hdeg_sum (homDegAdd (p.1 (Fin.last n)) p.2)
  have htoA_fiber : ∀ (p : (∀ t : Fin (n + 1), I_0 t) × I_r (Fin.last n).castSucc) (t : Fin (n + 1))
      (a : { s : Fin (n + 2) // g0 s = t }),
      (if ht : t = Fin.last n then mkLast (ht ▸ p.1 t) p.2 ⟨a.1, a.2.trans ht⟩ else mkOther t ht (p.1 t) a) =
        toA p a.1 := by
    intro ⟨γs, βe⟩ t ⟨u, hu⟩
    by_cases ht : t = Fin.last n
    · subst ht; rw [dif_pos rfl]; dsimp only [mkLast]
      by_cases ha : u = (Fin.last n).castSucc
      · subst ha; rw [dif_pos rfl]; dsimp only [toA]; rw [dif_neg (by simp), dif_pos rfl]
      · rw [dif_neg ha]
        have ha_last : u = Fin.last (n + 1) := Fin.ext (by
          dsimp only [g0] at hu
          split_ifs at hu with hlt
          · have := congrArg Fin.val hu; simp at this; omega
          · have hne : u.1 ≠ n := fun h => ha (Fin.ext h); have := u.2; simp only [Fin.val_last]; omega)
        subst ha_last
        dsimp only [toA]; rw [dif_neg (by simp), dif_neg hlast_ne_pen]
    · rw [dif_neg ht]; dsimp only [mkOther]
      have hlt : t.1 < n := lt_of_le_of_ne (Nat.le_of_lt_succ t.2) (fun h => ht (Fin.ext h))
      have ha_eq : u = (⟨t.1, hlt⟩ : Fin n).castSucc.castSucc := Fin.ext (by
        dsimp only [g0] at hu
        split_ifs at hu with h1
        · have := congrArg Fin.val hu; simpa using this
        · exfalso; exact ht hu.symm)
      subst ha_eq
      apply Subtype.ext; funext j; apply Fin.ext
      rw [homDegCast_val]
      have hit : (⟨t.1, hlt⟩ : Fin n).castSucc = t := Fin.ext rfl
      dsimp only [toA]; rw [dif_pos (show (⟨t.1, hlt⟩ : Fin n).castSucc.castSucc.1 < n from hlt), homDegCast_val]
      change ((γs t).1 j).1 = ((γs (⟨t.1, hlt⟩ : Fin n).castSucc).1 j).1
      rw [hit]
  refine Finset.sum_bij_ne_zero (fun p _ _ => toA p) ?_ ?_ ?_ ?_
  · intro _ _ _; exact Finset.mem_univ _
  · intro ⟨γ₁, β₁⟩ _ _ ⟨γ₂, β₂⟩ _ _ heq
    have hβ : β₁ = β₂ := by
      have := congrFun heq (Fin.last n).castSucc
      dsimp only [toA] at this; rw [dif_neg (by simp), dif_pos rfl, dif_neg (by simp), dif_pos rfl] at this
      exact this
    have hγ_i : ∀ i : Fin n, γ₁ i.castSucc = γ₂ i.castSucc := fun i => by
      have h1 := congrFun heq i.castSucc.castSucc
      dsimp only [toA] at h1
      rw [dif_pos (show i.castSucc.castSucc.1 < n from i.2), dif_pos (show i.castSucc.castSucc.1 < n from i.2)] at h1
      apply Subtype.ext; funext j; apply Fin.ext
      have hv := congrArg (fun u : I_r i.castSucc.castSucc => (u.1 j).1) h1
      rw [homDegCast_val, homDegCast_val] at hv; exact hv
    have hγ_last : γ₁ (Fin.last n) = γ₂ (Fin.last n) := by
      have h1 := congrFun heq (Fin.last (n + 1))
      dsimp only [toA] at h1; rw [dif_neg (by simp), dif_neg hlast_ne_pen, dif_neg (by simp), dif_neg hlast_ne_pen] at h1
      apply Subtype.ext; funext j; apply Fin.ext
      have hv := congrArg (fun u : I_r (Fin.last (n + 1)) => (u.1 j).1) h1
      rw [homDegCast_val, homDegCast_val] at hv
      change ((γ₁ (Fin.last n)).1 j).1 + (β₁.1 j).1 = ((γ₂ (Fin.last n)).1 j).1 + (β₂.1 j).1 at hv
      rw [hβ] at hv; omega
    exact Prod.ext (funext (Fin.lastCases hγ_last hγ_i)) hβ
  · intro αs _ hnz
    have hcond : ∀ j : Fin m, ((αs (Fin.last (n + 1))).1 j).1 = ∑ i : Fin (n + 1), ((αs i.castSucc).1 j).1 := by
      by_contra h; exact hnz (by rw [if_neg h, zero_smul])
    let γs : ∀ t : Fin (n + 1), I_0 t := fun t =>
      if ht : t.1 < n then
        have hd : homDegAt r (⟨t.1, ht⟩ : Fin n).castSucc.castSucc = homDegAt r_init t := by
          have hit : (⟨t.1, ht⟩ : Fin n).castSucc = t := Fin.ext rfl
          rw [hdeg_i ⟨t.1, ht⟩, hit]
        homDegCast hd (αs (⟨t.1, ht⟩ : Fin n).castSucc.castSucc)
      else
        have ht_last : t = Fin.last n := Fin.ext (by have := t.2; simp only [Fin.val_last]; omega)
        let γ_last : I_0 (Fin.last n) :=
          ⟨fun j => ⟨∑ i : Fin n, ((αs i.castSucc.castSucc).1 j).1, by
              have hsum : ∑ i : Fin n, ((αs i.castSucc.castSucc).1 j).1 ≤ homDegAt r_init (Fin.last n) := by
                rw [homDegAt_last]
                exact Finset.sum_le_sum fun i _ =>
                  le_trans (Finset.single_le_sum (f := fun u => ((αs i.castSucc.castSucc).1 u).1) (fun _ _ => Nat.zero_le _) (Finset.mem_univ j))
                    (le_of_eq ((αs i.castSucc.castSucc).2.trans (homDegAt_castSucc r i.castSucc)))
              omega⟩, by
            rw [Finset.sum_comm, homDegAt_last]
            exact Finset.sum_congr rfl fun i _ => (αs i.castSucc.castSucc).2.trans (homDegAt_castSucc r i.castSucc)⟩
        ht_last.symm ▸ γ_last
    have hγ_cond : ∀ j : Fin m, ((γs (Fin.last n)).1 j).1 = ∑ i : Fin n, ((γs i.castSucc).1 j).1 := by
      intro j
      have hl : ((γs (Fin.last n)).1 j).1 = ∑ i : Fin n, ((αs i.castSucc.castSucc).1 j).1 := by
        dsimp only [γs]; rw [dif_neg (by simp)]
      have hi : ∀ i : Fin n, ((γs i.castSucc).1 j).1 = ((αs i.castSucc.castSucc).1 j).1 := fun i => by
        dsimp only [γs]; rw [dif_pos (show i.castSucc.1 < n from i.2), homDegCast_val]; rfl
      rw [hl]; simp_rw [hi]
    have htoA : toA (γs, αs (Fin.last n).castSucc) = αs := by
      funext s
      by_cases hs : s.1 < n
      · dsimp only [toA, γs]; rw [dif_pos hs, dif_pos (show (⟨s.1, hs⟩ : Fin n).castSucc.1 < n from hs)]
        apply Subtype.ext; funext j; apply Fin.ext
        rw [homDegCast_val, homDegCast_val]
        have hcs : (⟨(⟨s.1, hs⟩ : Fin n).castSucc.1, hs⟩ : Fin n).castSucc.castSucc = s := Fin.ext rfl
        rw [hcs]
      · by_cases hs2 : s = (Fin.last n).castSucc
        · subst hs2; dsimp only [toA]; rw [dif_neg (by simp), dif_pos rfl]
        · have hs_last : s = Fin.last (n + 1) := Fin.ext (by
            have hne : s.1 ≠ n := fun h => hs2 (Fin.ext h); have := s.2; simp only [Fin.val_last]; omega)
          subst hs_last; dsimp only [toA]; rw [dif_neg (by simp), dif_neg hlast_ne_pen]
          apply Subtype.ext; funext j; apply Fin.ext
          rw [homDegCast_val]
          change ((γs (Fin.last n)).1 j).1 + ((αs (Fin.last n).castSucc).1 j).1 = ((αs (Fin.last (n + 1))).1 j).1
          rw [hcond j, Fin.sum_univ_castSucc]
          have hl : ((γs (Fin.last n)).1 j).1 = ∑ i : Fin n, ((αs i.castSucc.castSucc).1 j).1 := by
            dsimp only [γs]; rw [dif_neg (by simp)]
          rw [hl]
    refine ⟨(γs, αs (Fin.last n).castSucc), Finset.mem_univ _, ?_, htoA⟩
    intro h0; apply hnz
    rw [if_pos hγ_cond, one_smul] at h0
    rw [if_pos hcond, one_smul, ← h0]
    congr 1; funext t; congr 1; funext a
    have hf := htoA_fiber (γs, αs (Fin.last n).castSucc) t a
    rw [htoA] at hf
    by_cases ht : t = Fin.last n
    · rw [dif_pos ht] at hf ⊢; rw [hf]
    · rw [dif_neg ht] at hf ⊢; rw [hf]
  · intro ⟨γs, βe⟩ _ hnz
    have hγ_cond : ∀ j : Fin m, ((γs (Fin.last n)).1 j).1 = ∑ i : Fin n, ((γs i.castSucc).1 j).1 := by
      by_contra h; exact hnz (by rw [if_neg h, zero_smul])
    have hA_cond : ∀ j : Fin m, ((toA (γs, βe) (Fin.last (n + 1))).1 j).1 =
        ∑ i : Fin (n + 1), ((toA (γs, βe) i.castSucc).1 j).1 := by
      intro j; rw [Fin.sum_univ_castSucc]
      have hl : ((toA (γs, βe) (Fin.last (n + 1))).1 j).1 = ((γs (Fin.last n)).1 j).1 + (βe.1 j).1 := by
        dsimp only [toA]; rw [dif_neg (by simp), dif_neg hlast_ne_pen, homDegCast_val]; rfl
      have he : ((toA (γs, βe) (Fin.last n).castSucc).1 j).1 = (βe.1 j).1 := by
        dsimp only [toA]; rw [dif_neg (by simp), dif_pos rfl]
      have hi : ∀ i : Fin n, ((toA (γs, βe) i.castSucc.castSucc).1 j).1 = ((γs i.castSucc).1 j).1 := fun i => by
        dsimp only [toA]; rw [dif_pos (show i.castSucc.castSucc.1 < n from i.2), homDegCast_val]; rfl
      rw [hl, he, hγ_cond j]; simp_rw [hi]
    rw [if_pos hγ_cond, if_pos hA_cond, one_smul, one_smul]
    congr 1; funext t; congr 1; funext a
    have hf := htoA_fiber (γs, βe) t a
    by_cases ht : t = Fin.last n
    · rw [dif_pos ht] at hf ⊢; rw [hf]
    · rw [dif_neg ht] at hf ⊢; rw [hf]

private def g1Map {n : ℕ} (i₀ : Fin n) (s : Fin (n + 2)) : Fin (n + 1) :=
  if h : s.1 < n then ⟨s.1, by omega⟩ else if s = (Fin.last n).castSucc then i₀.castSucc else Fin.last n

private def g1Upd {n : ℕ} (r : Fin (n + 1) → ℕ) (i₀ : Fin n) : Fin n → ℕ :=
  Function.update (Fin.init r) i₀ (Fin.init r i₀ + r (Fin.last n))

private lemma g1_deg_i0 {n : ℕ} (r : Fin (n + 1) → ℕ) (i₀ : Fin n) :
    homDegAt r i₀.castSucc.castSucc + homDegAt r (Fin.last n).castSucc = homDegAt (g1Upd r i₀) i₀.castSucc := by
  rw [homDegAt_castSucc, homDegAt_castSucc, homDegAt_castSucc]; simp [g1Upd, Fin.init]

private lemma g1_deg_other {n : ℕ} (r : Fin (n + 1) → ℕ) (i₀ : Fin n) (t : Fin (n + 1)) (ht : t ≠ i₀.castSucc) :
    homDegAt (g1Upd r i₀) t = homDegAt r (if h : t.1 < n then ⟨t.1, by omega⟩ else Fin.last (n + 1)) := by
  have hdeg_sum_upd : ∑ i : Fin n, g1Upd r i₀ i = ∑ i : Fin (n + 1), r i := by
    rw [Fin.sum_univ_castSucc, ← Finset.add_sum_erase Finset.univ (g1Upd r i₀) (Finset.mem_univ i₀),
      ← Finset.add_sum_erase Finset.univ (fun i : Fin n => r i.castSucc) (Finset.mem_univ i₀)]
    have hr_i0 : g1Upd r i₀ i₀ = r i₀.castSucc + r (Fin.last n) := by simp [g1Upd, Fin.init]
    have hrest : ∑ i ∈ Finset.univ.erase i₀, g1Upd r i₀ i = ∑ i ∈ Finset.univ.erase i₀, r i.castSucc :=
      Finset.sum_congr rfl fun i hi => by simp [g1Upd, Fin.init, Finset.ne_of_mem_erase hi]
    rw [hr_i0, hrest]; ring
  by_cases hlt : t.1 < n
  · have hne : (⟨t.1, hlt⟩ : Fin n) ≠ i₀ := fun h => ht (by rw [← h]; exact Fin.ext rfl)
    have h1 : homDegAt (g1Upd r i₀) t = g1Upd r i₀ ⟨t.1, hlt⟩ := by
      have : t = (⟨t.1, hlt⟩ : Fin n).castSucc := Fin.ext rfl
      conv_lhs => rw [this]; exact homDegAt_castSucc (g1Upd r i₀) ⟨t.1, hlt⟩
    have h2 : homDegAt r ⟨t.1, by omega⟩ = r (⟨t.1, hlt⟩ : Fin n).castSucc := by
      have : (⟨t.1, by omega⟩ : Fin (n + 2)) = (⟨t.1, hlt⟩ : Fin n).castSucc.castSucc := Fin.ext rfl
      conv_lhs => rw [this]; exact homDegAt_castSucc r (⟨t.1, hlt⟩ : Fin n).castSucc
    rw [dif_pos hlt, h1, h2]; simp [g1Upd, Fin.init, hne]
  · have ht_last : t = Fin.last n := Fin.ext (by have := t.2; simp only [Fin.val_last]; omega)
    rw [dif_neg hlt, ht_last, homDegAt_last, homDegAt_last, hdeg_sum_upd]

private def g1MkI0 {n m : ℕ} (r : Fin (n + 1) → ℕ) (i₀ : Fin n)
    (α : HomDeg m (homDegAt r i₀.castSucc.castSucc)) (β : HomDeg m (homDegAt r (Fin.last n).castSucc))
    (a : { s : Fin (n + 2) // g1Map i₀ s = i₀.castSucc }) : HomDeg m (homDegAt r a.1) :=
  if ha : a.1 = i₀.castSucc.castSucc then ha.symm ▸ α
  else
    have ha_e : a.1 = (Fin.last n).castSucc := Fin.ext (by
      have hga := a.2; dsimp only [g1Map] at hga
      split_ifs at hga with hlt h2
      · exfalso; apply ha; apply Fin.ext; have := congrArg Fin.val hga; simpa using this
      · exact congrArg Fin.val h2
      · exfalso; exact Fin.castSucc_ne_last i₀ hga.symm)
    ha_e.symm ▸ β

private def g1MkOther1 {n m : ℕ} (r : Fin (n + 1) → ℕ) (i₀ : Fin n)
    (t : Fin (n + 1)) (ht : t ≠ i₀.castSucc) (γ : HomDeg m (homDegAt (g1Upd r i₀) t))
    (a : { s : Fin (n + 2) // g1Map i₀ s = t }) : HomDeg m (homDegAt r a.1) :=
  have ha_eq : a.1 = if h : t.1 < n then ⟨t.1, by omega⟩ else Fin.last (n + 1) := by
    have hga := a.2; dsimp only [g1Map] at hga
    split_ifs at hga with h1 h2
    · rw [dif_pos (by rw [← hga]; exact h1)]; apply Fin.ext; have := congrArg Fin.val hga; simpa using this
    · exfalso; exact ht hga.symm
    · rw [dif_neg (by rw [← hga]; simp)]; apply Fin.ext
      have hne : a.1.1 ≠ n := fun h => h2 (Fin.ext h); have := a.1.2; simp only [Fin.val_last]; omega
  homDegCast (by rw [ha_eq, g1_deg_other r i₀ t ht]) γ

private def g1ToTri {n m : ℕ} (r : Fin (n + 1) → ℕ) (i₀ : Fin n)
    (αs : ∀ s : Fin (n + 2), HomDeg m (homDegAt r s)) :
    (∀ t : Fin (n + 1), HomDeg m (homDegAt (g1Upd r i₀) t)) ×
      (HomDeg m (homDegAt r i₀.castSucc.castSucc) × HomDeg m (homDegAt r (Fin.last n).castSucc)) :=
  (fun t =>
    if ht : t = i₀.castSucc then ht.symm ▸ homDegCast (g1_deg_i0 r i₀) (homDegAdd (αs i₀.castSucc.castSucc) (αs (Fin.last n).castSucc))
    else homDegCast (g1_deg_other r i₀ t ht).symm (αs (if h : t.1 < n then ⟨t.1, by omega⟩ else Fin.last (n + 1))),
   (αs i₀.castSucc.castSucc, αs (Fin.last n).castSucc))

private lemma g1ToTri_fiber {n m : ℕ} (r : Fin (n + 1) → ℕ) (i₀ : Fin n)
    (αs : ∀ s : Fin (n + 2), HomDeg m (homDegAt r s)) (t : Fin (n + 1))
    (a : { s : Fin (n + 2) // g1Map i₀ s = t }) :
    (if ht : t = i₀.castSucc then g1MkI0 r i₀ (g1ToTri r i₀ αs).2.1 (g1ToTri r i₀ αs).2.2 ⟨a.1, a.2.trans ht⟩
     else g1MkOther1 r i₀ t ht ((g1ToTri r i₀ αs).1 t) a) = αs a.1 := by
  rcases a with ⟨u, hu⟩
  by_cases ht : t = i₀.castSucc
  · subst ht; rw [dif_pos rfl]; dsimp only [g1MkI0, g1ToTri]
    by_cases ha : u = i₀.castSucc.castSucc
    · subst ha; rw [dif_pos rfl]
    · rw [dif_neg ha]
      have ha_e : u = (Fin.last n).castSucc := Fin.ext (by
        dsimp only [g1Map] at hu
        split_ifs at hu with hlt h2
        · exfalso; apply ha; apply Fin.ext; have := congrArg Fin.val hu; simpa using this
        · exact congrArg Fin.val h2
        · exfalso; exact Fin.castSucc_ne_last i₀ hu.symm)
      subst ha_e; rfl
  · rw [dif_neg ht]; dsimp only [g1MkOther1, g1ToTri]; rw [dif_neg ht]
    have ha_eq : u = if h : t.1 < n then ⟨t.1, by omega⟩ else Fin.last (n + 1) := by
      dsimp only [g1Map] at hu
      split_ifs at hu with h1 h2
      · rw [dif_pos (by rw [← hu]; exact h1)]; apply Fin.ext; have := congrArg Fin.val hu; simpa using this
      · exfalso; exact ht hu.symm
      · rw [dif_neg (by rw [← hu]; simp)]; apply Fin.ext
        have hne : u.1 ≠ n := fun h => h2 (Fin.ext h); have := u.2; simp only [Fin.val_last]; omega
    have hgen : ∀ (v₁ v₂ : Fin (n + 2)) (hv : v₁ = v₂)
        (h1 : homDegAt r v₂ = homDegAt (g1Upd r i₀) t) (h2 : homDegAt (g1Upd r i₀) t = homDegAt r v₁),
        homDegCast h2 (homDegCast h1 (αs v₂)) = αs v₁ := by
      rintro v₁ _ rfl h1 h2; apply Subtype.ext; funext j; apply Fin.ext; rw [homDegCast_val, homDegCast_val]
    exact hgen u _ ha_eq _ _

private lemma g1ToTri_injective {n m : ℕ} (r : Fin (n + 1) → ℕ) (i₀ : Fin n) :
    Function.Injective (g1ToTri (m := m) r i₀) := by
  intro α₁ α₂ heq
  have hp := congrArg Prod.snd heq
  have hγ := congrArg Prod.fst heq
  funext s
  by_cases hs1 : s = i₀.castSucc.castSucc
  · subst hs1; exact congrArg Prod.fst hp
  · by_cases hs2 : s = (Fin.last n).castSucc
    · subst hs2; exact congrArg Prod.snd hp
    · by_cases hlt : s.1 < n
      · let t : Fin (n + 1) := ⟨s.1, by omega⟩
        have ht : t ≠ i₀.castSucc := fun h => hs1 (Fin.ext (by simpa [t] using congrArg Fin.val h))
        have hgt := congrFun hγ t
        dsimp only [g1ToTri] at hgt; rw [dif_neg ht, dif_neg ht] at hgt
        have hst : (⟨t.1, by omega⟩ : Fin (n + 2)) = s := Fin.ext rfl
        have htlt : t.1 < n := hlt
        apply Subtype.ext; funext j; apply Fin.ext
        have hv := congrArg (fun u : HomDeg m (homDegAt (g1Upd r i₀) t) => (u.1 j).1) hgt
        rw [homDegCast_val, homDegCast_val, dif_pos htlt] at hv
        rw [← hst]; exact hv
      · have hs_last : s = Fin.last (n + 1) := Fin.ext (by
          have hne : s.1 ≠ n := fun h => hs2 (Fin.ext h); have := s.2; simp only [Fin.val_last]; omega)
        subst hs_last
        have ht : Fin.last n ≠ i₀.castSucc := (Fin.castSucc_ne_last i₀).symm
        have hgt := congrFun hγ (Fin.last n)
        dsimp only [g1ToTri] at hgt; rw [dif_neg ht, dif_neg ht] at hgt
        apply Subtype.ext; funext j; apply Fin.ext
        have hv := congrArg (fun u : HomDeg m (homDegAt (g1Upd r i₀) (Fin.last n)) => (u.1 j).1) hgt
        rw [homDegCast_val, homDegCast_val, dif_neg (by simp)] at hv
        exact hv

private lemma g1ToTri_cond_iff {n m : ℕ} (r : Fin (n + 1) → ℕ) (i₀ : Fin n)
    (αs : ∀ s : Fin (n + 2), HomDeg m (homDegAt r s)) :
    (∀ j : Fin m, ((αs (Fin.last (n + 1))).1 j).1 = ∑ i : Fin (n + 1), ((αs i.castSucc).1 j).1) →
    (∀ j : Fin m, (((g1ToTri r i₀ αs).1 (Fin.last n)).1 j).1 = ∑ i : Fin n, (((g1ToTri r i₀ αs).1 i.castSucc).1 j).1) ∧
    (∀ j : Fin m, (((g1ToTri r i₀ αs).2.1.1 j).1) + (((g1ToTri r i₀ αs).2.2.1 j).1) = (((g1ToTri r i₀ αs).1 i₀.castSucc).1 j).1) := by
  intro hcond_α
  have harg : ∀ (j : Fin m) (s₁ s₂ : Fin (n + 2)), s₁ = s₂ → ((αs s₁).1 j).1 = ((αs s₂).1 j).1 := by
    rintro j s₁ _ rfl; rfl
  refine ⟨fun j => ?_, fun j => by dsimp only [g1ToTri]; rw [dif_pos rfl, homDegCast_val]; rfl⟩
  have hlast : (((g1ToTri r i₀ αs).1 (Fin.last n)).1 j).1 = ((αs (Fin.last (n + 1))).1 j).1 := by
    dsimp only [g1ToTri]; rw [dif_neg (Fin.castSucc_ne_last i₀).symm, homDegCast_val]
    exact harg j _ _ (dif_neg (by simp))
  have hi0 : (((g1ToTri r i₀ αs).1 i₀.castSucc).1 j).1 = ((αs i₀.castSucc.castSucc).1 j).1 + ((αs (Fin.last n).castSucc).1 j).1 := by
    dsimp only [g1ToTri]; rw [dif_pos rfl, homDegCast_val]; rfl
  have hother : ∀ i : Fin n, i ≠ i₀ → (((g1ToTri r i₀ αs).1 i.castSucc).1 j).1 = ((αs i.castSucc.castSucc).1 j).1 := by
    intro i hi; dsimp only [g1ToTri]
    rw [dif_neg (fun h => hi (Fin.castSucc_injective n h)), homDegCast_val]
    exact harg j _ _ (by rw [dif_pos (show i.castSucc.1 < n from i.2)]; exact Fin.ext rfl)
  rw [hlast, hcond_α j, Fin.sum_univ_castSucc,
    ← Finset.add_sum_erase Finset.univ (fun i : Fin n => (((g1ToTri r i₀ αs).1 i.castSucc).1 j).1) (Finset.mem_univ i₀),
    ← Finset.add_sum_erase Finset.univ (fun i : Fin n => ((αs i.castSucc.castSucc).1 j).1) (Finset.mem_univ i₀), hi0]
  have hrest : ∑ i ∈ Finset.univ.erase i₀, (((g1ToTri r i₀ αs).1 i.castSucc).1 j).1 =
      ∑ i ∈ Finset.univ.erase i₀, ((αs i.castSucc.castSucc).1 j).1 :=
    Finset.sum_congr rfl fun i hi => hother i (Finset.ne_of_mem_erase hi)
  rw [hrest]; ring

private lemma g1ToTri_exists_preimage {n m : ℕ} (r : Fin (n + 1) → ℕ) (i₀ : Fin n)
    (γs : ∀ t : Fin (n + 1), HomDeg m (homDegAt (g1Upd r i₀) t))
    (α : HomDeg m (homDegAt r i₀.castSucc.castSucc))
    (β : HomDeg m (homDegAt r (Fin.last n).castSucc))
    (h1_c : ∀ j : Fin m, ((γs (Fin.last n)).1 j).1 = ∑ i : Fin n, ((γs i.castSucc).1 j).1)
    (h2_c : ∀ j : Fin m, (α.1 j).1 + (β.1 j).1 = ((γs i₀.castSucc).1 j).1) :
    ∃ αs : ∀ s : Fin (n + 2), HomDeg m (homDegAt r s),
      g1ToTri r i₀ αs = (γs, α, β) ∧
      ∀ j : Fin m, ((αs (Fin.last (n + 1))).1 j).1 = ∑ i : Fin (n + 1), ((αs i.castSucc).1 j).1 := by
  have hlast_ne_pen : Fin.last (n + 1) ≠ (Fin.last n).castSucc := fun h => by
    have := congrArg Fin.val h; simp at this
  have hi0_ne_pen : i₀.castSucc.castSucc ≠ (Fin.last n).castSucc := fun h => by
    have := congrArg Fin.val h; simp at this; omega
  have hγ_arg : ∀ (j : Fin m) (t₁ t₂ : Fin (n + 1)), t₁ = t₂ → ((γs t₁).1 j).1 = ((γs t₂).1 j).1 := by
    rintro j t₁ _ rfl; rfl
  let αs : ∀ s : Fin (n + 2), HomDeg m (homDegAt r s) := fun s =>
    if hs1 : s = i₀.castSucc.castSucc then hs1.symm ▸ α
    else if hs2 : s = (Fin.last n).castSucc then hs2.symm ▸ β
    else
      let t : Fin (n + 1) := if h : s.1 < n then ⟨s.1, by omega⟩ else Fin.last n
      have ht : t ≠ i₀.castSucc := by
        dsimp only [t]; split_ifs with h
        · intro heq; apply hs1; apply Fin.ext; simpa using congrArg Fin.val heq
        · exact (Fin.castSucc_ne_last i₀).symm
      have hs_t : (if h : t.1 < n then (⟨t.1, by omega⟩ : Fin (n + 2)) else Fin.last (n + 1)) = s := by
        by_cases h1 : s.1 < n
        · have ht_val : t.1 = s.1 := by dsimp only [t]; rw [dif_pos h1]
          rw [dif_pos (by omega : t.1 < n)]; exact Fin.ext ht_val
        · have ht_val : t.1 = n := by dsimp only [t]; rw [dif_neg h1]; simp
          rw [dif_neg (by omega : ¬ t.1 < n)]; apply Fin.ext
          have hne : s.1 ≠ n := fun h => hs2 (Fin.ext h); have := s.2; simp only [Fin.val_last]; omega
      homDegCast (by rw [← hs_t, g1_deg_other r i₀ t ht]) (γs t)
  refine ⟨αs, ?_, ?_⟩
  · refine Prod.ext (funext fun t => ?_) (Prod.ext ?_ ?_)
    · dsimp only [g1ToTri]; by_cases ht : t = i₀.castSucc
      · subst ht; rw [dif_pos rfl]; apply Subtype.ext; funext j; apply Fin.ext
        rw [homDegCast_val]
        have ha1 : αs i₀.castSucc.castSucc = α := by dsimp only [αs]; rw [dif_pos rfl]
        have hb1 : αs (Fin.last n).castSucc = β := by dsimp only [αs]; rw [dif_neg hi0_ne_pen.symm, dif_pos rfl]
        change ((αs i₀.castSucc.castSucc).1 j).1 + ((αs (Fin.last n).castSucc).1 j).1 = _
        rw [ha1, hb1]; exact h2_c j
      · rw [dif_neg ht]; apply Subtype.ext; funext j; apply Fin.ext
        rw [homDegCast_val]; dsimp only [αs]
        by_cases hlt : t.1 < n
        · rw [dif_pos hlt]
          have hne1 : (⟨t.1, by omega⟩ : Fin (n + 2)) ≠ i₀.castSucc.castSucc := fun h =>
            ht (Fin.ext (by simpa using congrArg Fin.val h))
          have hne2 : (⟨t.1, by omega⟩ : Fin (n + 2)) ≠ (Fin.last n).castSucc := fun h => by
            have := congrArg Fin.val h; simp at this; omega
          rw [dif_neg hne1, dif_neg hne2, homDegCast_val]
          exact hγ_arg j _ _ (dif_pos hlt)
        · have ht_last : t = Fin.last n := Fin.ext (by have := t.2; simp only [Fin.val_last]; omega)
          rw [dif_neg hlt, dif_neg (by intro h; have := congrArg Fin.val h; simp at this; omega),
            dif_neg hlast_ne_pen, homDegCast_val]
          exact hγ_arg j _ _ (by simp [ht_last])
    · dsimp only [g1ToTri, αs]; rw [dif_pos rfl]
    · dsimp only [g1ToTri, αs]; rw [dif_neg hi0_ne_pen.symm, dif_pos rfl]
  · intro j
    have hlast : ((αs (Fin.last (n + 1))).1 j).1 = ((γs (Fin.last n)).1 j).1 := by
      dsimp only [αs]; rw [dif_neg (by intro h; have := congrArg Fin.val h; simp at this; omega),
        dif_neg hlast_ne_pen, homDegCast_val]
      exact hγ_arg j _ _ (dif_neg (by simp))
    have hi0 : ((αs i₀.castSucc.castSucc).1 j).1 = (α.1 j).1 := by dsimp only [αs]; rw [dif_pos rfl]
    have he : ((αs (Fin.last n).castSucc).1 j).1 = (β.1 j).1 := by
      dsimp only [αs]; rw [dif_neg hi0_ne_pen.symm, dif_pos rfl]
    have hother : ∀ i : Fin n, i ≠ i₀ → ((αs i.castSucc.castSucc).1 j).1 = ((γs i.castSucc).1 j).1 := by
      intro i hi; dsimp only [αs]
      have hne1 : i.castSucc.castSucc ≠ i₀.castSucc.castSucc := fun h =>
        hi (Fin.ext (by simpa using congrArg Fin.val h))
      have hne2 : i.castSucc.castSucc ≠ (Fin.last n).castSucc := fun h => by
        have hv := congrArg Fin.val h; have := i.2; simp at hv; omega
      rw [dif_neg hne1, dif_neg hne2, homDegCast_val]
      exact hγ_arg j _ _ (by rw [dif_pos (show i.castSucc.castSucc.1 < n from i.2)]; exact Fin.ext rfl)
    rw [hlast, h1_c j, Fin.sum_univ_castSucc, he,
      ← Finset.add_sum_erase Finset.univ (fun i : Fin n => ((γs i.castSucc).1 j).1) (Finset.mem_univ i₀),
      ← Finset.add_sum_erase Finset.univ (fun i : Fin n => ((αs i.castSucc.castSucc).1 j).1) (Finset.mem_univ i₀),
      hi0, ← h2_c j]
    have hrest : ∑ i ∈ Finset.univ.erase i₀, ((αs i.castSucc.castSucc).1 j).1 =
        ∑ i ∈ Finset.univ.erase i₀, ((γs i.castSucc).1 j).1 :=
      Finset.sum_congr rfl fun i hi => hother i (Finset.ne_of_mem_erase hi)
    rw [hrest]; ring

private lemma relabel_g1_sum_bij_gen {K : Type} [Field K] {M : Type*} [AddCommGroup M] [Module K M]
    {n m : ℕ} (r : Fin (n + 1) → ℕ) (i₀ : Fin n)
    (f_lhs : (∀ t : Fin (n + 1), HomDeg m (homDegAt (g1Upd r i₀) t)) →
      HomDeg m (homDegAt r i₀.castSucc.castSucc) → HomDeg m (homDegAt r (Fin.last n).castSucc) → M)
    (f_rhs : (∀ s : Fin (n + 2), HomDeg m (homDegAt r s)) → M)
    (hmatch : ∀ αs, f_lhs (g1ToTri r i₀ αs).1 (g1ToTri r i₀ αs).2.1 (g1ToTri r i₀ αs).2.2 = f_rhs αs) :
    (∑ γs : ∀ t : Fin (n + 1), HomDeg m (homDegAt (g1Upd r i₀) t),
      ∑ α : HomDeg m (homDegAt r i₀.castSucc.castSucc),
      ∑ β : HomDeg m (homDegAt r (Fin.last n).castSucc),
      ((if ∀ j : Fin m, ((γs (Fin.last n)).1 j).1 = ∑ i : Fin n, ((γs i.castSucc).1 j).1 then (1 : K) else 0) *
       (if ∀ j : Fin m, (α.1 j).1 + (β.1 j).1 = ((γs i₀.castSucc).1 j).1 then (1 : K) else 0)) •
        f_lhs γs α β) =
    ∑ αs : ∀ s : Fin (n + 2), HomDeg m (homDegAt r s),
      (if ∀ j : Fin m, ((αs (Fin.last (n + 1))).1 j).1 = ∑ i : Fin (n + 1), ((αs i.castSucc).1 j).1 then (1 : K) else 0) •
        f_rhs αs := by
  symm
  let c1 (γs : ∀ t : Fin (n + 1), HomDeg m (homDegAt (g1Upd r i₀) t)) : K :=
    if ∀ j : Fin m, ((γs (Fin.last n)).1 j).1 = ∑ i : Fin n, ((γs i.castSucc).1 j).1 then 1 else 0
  let c2 (γs : ∀ t : Fin (n + 1), HomDeg m (homDegAt (g1Upd r i₀) t))
      (α : HomDeg m (homDegAt r i₀.castSucc.castSucc))
      (β : HomDeg m (homDegAt r (Fin.last n).castSucc)) : K :=
    if ∀ j : Fin m, (α.1 j).1 + (β.1 j).1 = ((γs i₀.castSucc).1 j).1 then 1 else 0
  change _ = ∑ γs, ∑ α, ∑ β, (c1 γs * c2 γs α β) • f_lhs γs α β
  have h1 : (∑ γs, ∑ α, ∑ β, (c1 γs * c2 γs α β) • f_lhs γs α β) =
      ∑ γs, ∑ p : HomDeg m (homDegAt r i₀.castSucc.castSucc) × HomDeg m (homDegAt r (Fin.last n).castSucc),
        (c1 γs * c2 γs p.1 p.2) • f_lhs γs p.1 p.2 :=
    Finset.sum_congr rfl fun γs _ =>
      (Fintype.sum_prod_type (fun p : HomDeg m (homDegAt r i₀.castSucc.castSucc) ×
        HomDeg m (homDegAt r (Fin.last n).castSucc) => (c1 γs * c2 γs p.1 p.2) • f_lhs γs p.1 p.2)).symm
  rw [h1, ← Fintype.sum_prod_type']
  refine Finset.sum_bij_ne_zero (fun αs _ _ => g1ToTri r i₀ αs) ?_ ?_ ?_ ?_
  · intro _ _ _; exact Finset.mem_univ _
  · intro α₁ _ _ α₂ _ _ heq; exact g1ToTri_injective r i₀ heq
  · intro ⟨γs, α, β⟩ _ hnz
    have h1_c : ∀ j : Fin m, ((γs (Fin.last n)).1 j).1 = ∑ i : Fin n, ((γs i.castSucc).1 j).1 := by
      by_contra h; exact hnz (by dsimp only [c1]; rw [if_neg h, zero_mul, zero_smul])
    have h2_c : ∀ j : Fin m, (α.1 j).1 + (β.1 j).1 = ((γs i₀.castSucc).1 j).1 := by
      by_contra h; exact hnz (by dsimp only [c2]; rw [if_neg h, mul_zero, zero_smul])
    obtain ⟨αs, hto, hcond_α⟩ := g1ToTri_exists_preimage r i₀ γs α β h1_c h2_c
    refine ⟨αs, Finset.mem_univ _, ?_, hto⟩
    intro h0; apply hnz
    dsimp only [c1, c2]; rw [if_pos h1_c, if_pos h2_c, mul_one, one_smul]
    rw [if_pos hcond_α, one_smul] at h0
    have hm := hmatch αs; rw [hto] at hm; exact hm.trans h0
  · intro αs _ hnz
    have hcond_α : ∀ j : Fin m, ((αs (Fin.last (n + 1))).1 j).1 = ∑ i : Fin (n + 1), ((αs i.castSucc).1 j).1 := by
      by_contra h; exact hnz (by rw [if_neg h, zero_smul])
    have ⟨h1_c, h2_c⟩ := g1ToTri_cond_iff r i₀ αs hcond_α
    dsimp only [c1, c2]
    rw [if_pos hcond_α, if_pos h1_c, if_pos h2_c, mul_one, one_smul, one_smul, hmatch αs]

private lemma relabel_g1_sum_bij {K : Type} [Field K] {n m : ℕ}
    (r : Fin (n + 1) → ℕ) (i₀ : Fin n) :
    let g1 := g1Map i₀
    let r_upd := g1Upd r i₀
    let I_r (s : Fin (n + 2)) := HomDeg m (homDegAt r s)
    let I_1 (t : Fin (n + 1)) := HomDeg m (homDegAt r_upd t)
    (∑ γs : ∀ t : Fin (n + 1), I_1 t, ∑ α : I_r i₀.castSucc.castSucc, ∑ β : I_r (Fin.last n).castSucc,
      ((if ∀ j : Fin m, ((γs (Fin.last n)).1 j).1 = ∑ i : Fin n, ((γs i.castSucc).1 j).1 then (1 : K) else 0) *
       (if ∀ j : Fin m, (α.1 j).1 + (β.1 j).1 = ((γs i₀.castSucc).1 j).1 then (1 : K) else 0)) •
        tprod K (fun t : Fin (n + 1) =>
          tprod K (s := fun a : { s : Fin (n + 2) // g1 s = t } => Fin (Fintype.card (I_r a.1)) → K) fun a =>
            if ht : t = i₀.castSucc then Pi.single (Fintype.equivFin (I_r a.1) (g1MkI0 r i₀ α β ⟨a.1, a.2.trans ht⟩)) (1 : K)
            else Pi.single (Fintype.equivFin (I_r a.1) (g1MkOther1 r i₀ t ht (γs t) a)) (1 : K))) =
    ∑ αs : ∀ s : Fin (n + 2), I_r s,
      (if ∀ j : Fin m, ((αs (Fin.last (n + 1))).1 j).1 = ∑ i : Fin (n + 1), ((αs i.castSucc).1 j).1 then (1 : K) else 0) •
        tprod K (fun t : Fin (n + 1) =>
          tprod K (s := fun a : { s : Fin (n + 2) // g1 s = t } => Fin (Fintype.card (I_r a.1)) → K) fun a =>
            Pi.single (Fintype.equivFin (I_r a.1) (αs a.1)) (1 : K)) := by
  intro g1 r_upd I_r I_1
  refine relabel_g1_sum_bij_gen r i₀
    (f_lhs := fun γs α β => tprod K (fun t : Fin (n + 1) =>
      tprod K (s := fun a : { s : Fin (n + 2) // g1 s = t } => Fin (Fintype.card (I_r a.1)) → K) fun a =>
        if ht : t = i₀.castSucc then Pi.single (Fintype.equivFin (I_r a.1) (g1MkI0 r i₀ α β ⟨a.1, a.2.trans ht⟩)) (1 : K)
        else Pi.single (Fintype.equivFin (I_r a.1) (g1MkOther1 r i₀ t ht (γs t) a)) (1 : K)))
    (f_rhs := fun αs => tprod K (fun t : Fin (n + 1) =>
      tprod K (s := fun a : { s : Fin (n + 2) // g1 s = t } => Fin (Fintype.card (I_r a.1)) → K) fun a =>
        Pi.single (Fintype.equivFin (I_r a.1) (αs a.1)) (1 : K)))
    fun αs => by
      congr 1; funext t; congr 1; funext a
      have hf := g1ToTri_fiber r i₀ αs t a
      by_cases ht : t = i₀.castSucc
      · rw [dif_pos ht] at hf ⊢; rw [hf]
      · rw [dif_neg ht] at hf ⊢; rw [hf]

private lemma relabel_g1_homMul_restrict {K : Type} [Field K] {n m : ℕ} (_hm : 0 < m)
    (r : Fin (n + 1) → ℕ) (i₀ : Fin n) :
    MME.TensorObj.Restrict (relabelObj K (g1Map i₀) (homMulObj K m r)) (homMulObj K m (g1Upd r i₀)) := by
  let g1 := g1Map i₀
  let r_upd := g1Upd r i₀
  let I_r (s : Fin (n + 2)) := HomDeg m (homDegAt r s)
  let I_1 (t : Fin (n + 1)) := HomDeg m (homDegAt r_upd t)
  let psi (t : Fin (n + 1)) : (Fin (Fintype.card (I_1 t)) → K) →ₗ[K]
      PiTensorProduct K (fun a : { s : Fin (n + 2) // g1 s = t } => Fin (Fintype.card (I_r a.1)) → K) :=
    if ht : t = i₀.castSucc then
      { toFun := fun v =>
          ∑ α : I_r i₀.castSucc.castSucc, ∑ β : I_r (Fin.last n).castSucc,
            v (Fintype.equivFin (I_1 t) (ht.symm ▸ homDegCast (g1_deg_i0 r i₀) (homDegAdd α β))) •
              tprod K (s := fun a : { s : Fin (n + 2) // g1 s = t } => Fin (Fintype.card (I_r a.1)) → K) fun a =>
                Pi.single (Fintype.equivFin (I_r a.1) (g1MkI0 r i₀ α β ⟨a.1, a.2.trans ht⟩)) (1 : K)
        map_add' := fun u v => by simp_rw [Pi.add_apply, add_smul, Finset.sum_add_distrib]
        map_smul' := fun c v => by simp_rw [Pi.smul_apply, smul_eq_mul, mul_smul, ← Finset.smul_sum]; rfl }
    else
      { toFun := fun v =>
          ∑ γ : I_1 t, v (Fintype.equivFin (I_1 t) γ) •
            tprod K (s := fun a : { s : Fin (n + 2) // g1 s = t } => Fin (Fintype.card (I_r a.1)) → K) fun a =>
              Pi.single (Fintype.equivFin (I_r a.1) (g1MkOther1 r i₀ t ht γ a)) (1 : K)
        map_add' := fun u v => by simp_rw [Pi.add_apply, add_smul]; rw [Finset.sum_add_distrib]
        map_smul' := fun c v => by simp_rw [Pi.smul_apply, smul_eq_mul, mul_smul]; rw [← Finset.smul_sum]; rfl }
  refine ⟨psi, ?_⟩
  let Lr := PiTensorProduct.lift (relabelMultilinear K g1 (homMulObj K m r))
  change PiTensorProduct.map psi (homMulObj K m r_upd).t = Lr (homMulObj K m r).t
  have hLHS_sum : PiTensorProduct.map psi (homMulObj K m r_upd).t =
      ∑ γs : ∀ t : Fin (n + 1), I_1 t,
        (if ∀ j : Fin m, ((γs (Fin.last n)).1 j).1 = ∑ i : Fin n, ((γs i.castSucc).1 j).1 then (1 : K) else 0) •
          tprod K (fun t : Fin (n + 1) => psi t (Pi.single (Fintype.equivFin (I_1 t) (γs t)) (1 : K))) := by
    let eq1 : (∀ t : Fin (n + 1), Fin (Fintype.card (I_1 t))) ≃ (∀ t : Fin (n + 1), I_1 t) :=
      Equiv.piCongrRight fun t => (Fintype.equivFin (I_1 t)).symm
    show PiTensorProduct.map psi (∑ idx, _ • tprod K (s := (homMulObj K m r_upd).V) _) = _
    rw [map_sum, ← Equiv.sum_comp eq1.symm]
    refine Finset.sum_congr rfl fun γs _ => ?_
    erw [map_smul, PiTensorProduct.map_tprod]; congr 1
    refine if_congr (forall_congr' fun j => ?_) rfl rfl
    simp only [I_1, eq1, Equiv.piCongrRight_symm_apply, Pi.map_apply, Equiv.symm_symm, Equiv.symm_apply_apply]
  have hRHS_sum : Lr (homMulObj K m r).t =
      ∑ αs : ∀ s : Fin (n + 2), I_r s,
        (if ∀ j : Fin m, ((αs (Fin.last (n + 1))).1 j).1 = ∑ i : Fin (n + 1), ((αs i.castSucc).1 j).1 then (1 : K) else 0) •
          tprod K (fun t : Fin (n + 1) =>
            tprod K (s := fun a : { s : Fin (n + 2) // g1 s = t } => Fin (Fintype.card (I_r a.1)) → K) fun a =>
              Pi.single (Fintype.equivFin (I_r a.1) (αs a.1)) (1 : K)) := by
    let eqr : (∀ s : Fin (n + 2), Fin (Fintype.card (I_r s))) ≃ (∀ s : Fin (n + 2), I_r s) :=
      Equiv.piCongrRight fun s => (Fintype.equivFin (I_r s)).symm
    show Lr (∑ idx, _ • tprod K (s := (homMulObj K m r).V) _) = _
    rw [map_sum, ← Equiv.sum_comp eqr.symm]
    refine Finset.sum_congr rfl fun αs _ => ?_
    rw [map_smul]; congr 1
    · refine if_congr (forall_congr' fun j => ?_) rfl rfl
      simp only [I_r, eqr, Equiv.piCongrRight_symm_apply, Pi.map_apply, Equiv.symm_symm, Equiv.symm_apply_apply]
    · dsimp only [Lr]
      let w : ∀ s : Fin (n + 2), (homMulObj K m r).V s := fun s => Pi.single (Fintype.equivFin (I_r s) (αs s)) (1 : K)
      have harg : (fun s : Fin (n + 2) => (Pi.single (eqr.symm αs s) (1 : K) : (homMulObj K m r).V s)) = w :=
        funext fun s => by simp [w, eqr]
      rw [harg]
      exact PiTensorProduct.lift.tprod w
  rw [hLHS_sum, hRHS_sum]
  have hexpand_γ : ∀ γs : ∀ t : Fin (n + 1), I_1 t,
      tprod K (fun t : Fin (n + 1) => psi t (Pi.single (Fintype.equivFin (I_1 t) (γs t)) (1 : K))) =
      ∑ α : I_r i₀.castSucc.castSucc, ∑ β : I_r (Fin.last n).castSucc,
        (if ∀ j : Fin m, (α.1 j).1 + (β.1 j).1 = ((γs i₀.castSucc).1 j).1 then (1 : K) else 0) •
          tprod K (fun t : Fin (n + 1) =>
            tprod K (s := fun a : { s : Fin (n + 2) // g1 s = t } => Fin (Fintype.card (I_r a.1)) → K) fun a =>
              if ht : t = i₀.castSucc then Pi.single (Fintype.equivFin (I_r a.1) (g1MkI0 r i₀ α β ⟨a.1, a.2.trans ht⟩)) (1 : K)
              else Pi.single (Fintype.equivFin (I_r a.1) (g1MkOther1 r i₀ t ht (γs t) a)) (1 : K)) := by
    intro γs
    have hpsi_other : ∀ (t : Fin (n + 1)) (ht : t ≠ i₀.castSucc),
        psi t (Pi.single (Fintype.equivFin (I_1 t) (γs t)) (1 : K)) =
          tprod K (s := fun a : { s : Fin (n + 2) // g1 s = t } => Fin (Fintype.card (I_r a.1)) → K) fun a =>
            Pi.single (Fintype.equivFin (I_r a.1) (g1MkOther1 r i₀ t ht (γs t) a)) (1 : K) := by
      intro t ht; dsimp only [psi]; rw [dif_neg ht]
      change ∑ γ : I_1 t, (Pi.single (Fintype.equivFin (I_1 t) (γs t)) (1 : K) : Fin (Fintype.card (I_1 t)) → K) (Fintype.equivFin (I_1 t) γ) • _ = _
      rw [Finset.sum_eq_single (γs t)]
      · simp
      · intro γ _ hγ; rw [Pi.single_eq_of_ne (fun h => hγ ((Fintype.equivFin (I_1 t)).injective h)), zero_smul]
      · intro h; exact absurd (Finset.mem_univ _) h
    let baseV : ∀ t : Fin (n + 1), PiTensorProduct K (fun a : { s : Fin (n + 2) // g1 s = t } => Fin (Fintype.card (I_r a.1)) → K) :=
      fun t => psi t (Pi.single (Fintype.equivFin (I_1 t) (γs t)) (1 : K))
    have hupd : (fun t => psi t (Pi.single (Fintype.equivFin (I_1 t) (γs t)) (1 : K))) =
        Function.update baseV i₀.castSucc (psi i₀.castSucc (Pi.single (Fintype.equivFin (I_1 i₀.castSucc) (γs i₀.castSucc)) (1 : K))) :=
      (Function.update_eq_self i₀.castSucc baseV).symm
    rw [hupd]
    have hpsi_i0 : psi i₀.castSucc (Pi.single (Fintype.equivFin (I_1 i₀.castSucc) (γs i₀.castSucc)) (1 : K)) =
        ∑ α : I_r i₀.castSucc.castSucc, ∑ β : I_r (Fin.last n).castSucc,
          (if ∀ j : Fin m, (α.1 j).1 + (β.1 j).1 = ((γs i₀.castSucc).1 j).1 then (1 : K) else 0) •
            tprod K (s := fun a : { s : Fin (n + 2) // g1 s = i₀.castSucc } => Fin (Fintype.card (I_r a.1)) → K) fun a =>
              Pi.single (Fintype.equivFin (I_r a.1) (g1MkI0 r i₀ α β a)) (1 : K) := by
      dsimp only [psi]; rw [dif_pos rfl]
      refine Finset.sum_congr rfl fun α _ => Finset.sum_congr rfl fun β _ => ?_
      congr 1
      rw [Pi.single_apply]
      refine if_congr ⟨fun h j => ?_, fun h => ?_⟩ rfl rfl
      · have heq := (Fintype.equivFin (I_1 i₀.castSucc)).injective h
        have hv := congrArg (fun u : I_1 i₀.castSucc => (u.1 j).1) heq
        rw [homDegCast_val] at hv; exact hv
      · congr 1; apply Subtype.ext; funext j; apply Fin.ext; rw [homDegCast_val]; exact h j
    rw [hpsi_i0, MultilinearMap.map_update_sum]
    refine Finset.sum_congr rfl fun α _ => ?_
    rw [MultilinearMap.map_update_sum]
    refine Finset.sum_congr rfl fun β _ => ?_
    rw [MultilinearMap.map_update_smul]
    congr 1; congr 1; funext t
    by_cases ht : t = i₀.castSucc
    · subst ht; rw [Function.update_self]; simp only [↓reduceDIte]; rfl
    · rw [Function.update_of_ne ht]; dsimp only [baseV]; rw [hpsi_other t ht]; simp [ht]
  simp_rw [hexpand_γ, Finset.smul_sum, smul_smul]
  exact relabel_g1_sum_bij r i₀

private lemma homB_adjoin_segment {K : Type} [Field K] [Infinite K] {n : ℕ} (hn : 0 < n)
    (X : SpectralSpace K)
    (hCoupled : ∀ {d m : ℕ} (hd : 1 < d) (_ : 1 < m) (x : Fin d → X.carrier)
        (a b z : Fin m → Fin d) (t : Fin m → ℝ),
      (∀ r, 0 ≤ t r ∧ t r ≤ 1) →
      (∀ r, dist (x (a r)) (x (z r)) = t r * dist (x (a r)) (x (b r)) ∧
            dist (x (z r)) (x (b r)) = (1 - t r) * dist (x (a r)) (x (b r))) →
      ∀ (μ : (Fin m → Bool) → ℝ),
        (∀ v, 0 ≤ μ v) → (∑ v, μ v = 1) →
        (∀ r, (∑ v ∈ Finset.univ.filter (fun v : Fin m → Bool => v r = true), μ v) = t r) →
        ∀ (T : MME.TensorObj K m), T.t ≠ 0 →
          (X.price hd x).eval (relabelObj K z T) ≤
            ∑ v : Fin m → Bool, μ v *
              (X.price hd x).eval (relabelObj K (fun r => if v r then b r else a r) T))
    (x : Fin (n + 2) → X.carrier) (i₀ : Fin n) {θ : ℝ} (hθ0 : 0 ≤ θ) (hθ1 : θ ≤ 1)
    (hseg : dist (x (Fin.last (n + 1))) (x (Fin.last n).castSucc) =
        θ * dist (x (Fin.last (n + 1))) (x i₀.castSucc.castSucc) ∧
      dist (x (Fin.last n).castSucc) (x i₀.castSucc.castSucc) =
        (1 - θ) * dist (x (Fin.last (n + 1))) (x i₀.castSucc.castSucc))
    (hD : 0 < (X.price (by omega : 1 < n + 2) x).scale)
    (hD' : 0 < (X.price (by omega : 1 < n + 1) (x ∘ delEmb n)).scale)
    {f : Fin n → ℝ} (hf : ∀ i, 0 < f i) {fe : ℝ} (hfe : 0 < fe) (hcost : θ * f i₀ ≤ fe) :
    homB (by omega : 0 < n + 1) (X.price (by omega : 1 < n + 2) x) (Fin.snoc f fe) =
      homB hn (X.price (by omega : 1 < n + 1) (x ∘ delEmb n)) f := by
  let P := X.price (by omega : 1 < n + 2) x
  let P' := X.price (by omega : 1 < n + 1) (x ∘ delEmb n)
  have hf_snoc : ∀ i : Fin (n + 1), 0 < Fin.snoc (α := fun _ => ℝ) f fe i := fun i => by
    refine Fin.lastCases ?_ ?_ i
    · simpa using hfe
    · intro j; simpa using hf j
  refine le_antisymm ?_ ?_
  · -- Upper bound: 1-leg `hCoupled` merging site `(Fin.last n).castSucc` to `O` or `i₀`
    refine homB_le (by omega : 0 < n + 1) P (Fin.snoc f fe) (homB hn P' f) fun m hm r => ?_
    let a_map : Fin (n + 2) → Fin (n + 2) := fun s => if s = (Fin.last n).castSucc then Fin.last (n + 1) else s
    let b_map : Fin (n + 2) → Fin (n + 2) := fun s => if s = (Fin.last n).castSucc then i₀.castSucc.castSucc else s
    let t_map : Fin (n + 2) → ℝ := fun s => if s = (Fin.last n).castSucc then θ else 0
    let v0 : Fin (n + 2) → Bool := fun _ => false
    let v1 : Fin (n + 2) → Bool := fun s => decide (s = (Fin.last n).castSucc)
    have hv_ne : v0 ≠ v1 := fun h => by have := congrFun h (Fin.last n).castSucc; simp [v0, v1] at this
    let μ : (Fin (n + 2) → Bool) → ℝ := fun v => if v = v0 then 1 - θ else if v = v1 then θ else 0
    have hμ_nn : ∀ v, 0 ≤ μ v := fun v => by dsimp only [μ]; split_ifs <;> linarith
    have hμ_sum : ∑ v : Fin (n + 2) → Bool, μ v = 1 := by
      rw [Finset.sum_eq_add v0 v1 hv_ne (fun v _ h => by simp [μ, h.1, h.2])
        (fun h => absurd (Finset.mem_univ _) h) (fun h => absurd (Finset.mem_univ _) h)]
      simp [μ, hv_ne.symm]
    have hμ_marg : ∀ s : Fin (n + 2),
        (∑ v ∈ Finset.univ.filter (fun v : Fin (n + 2) → Bool => v s = true), μ v) = t_map s := by
      intro s; dsimp only [t_map]
      by_cases hs : s = (Fin.last n).castSucc
      · rw [if_pos hs, Finset.sum_eq_single v1]
        · simp [μ, hv_ne.symm]
        · intro v hv hne; have hvs := (Finset.mem_filter.mp hv).2
          have hv0 : v ≠ v0 := fun h => by subst h; simp [v0] at hvs
          simp [μ, hv0, hne]
        · intro h; exfalso; apply h; simp [v1, hs]
      · rw [if_neg hs]; refine Finset.sum_eq_zero fun v hv => ?_
        have hvs := (Finset.mem_filter.mp hv).2
        have hv0 : v ≠ v0 := fun h => by subst h; simp [v0] at hvs
        have hv1 : v ≠ v1 := fun h => by subst h; simp [v1, hs] at hvs
        simp [μ, hv0, hv1]
    have hdist : ∀ s : Fin (n + 2),
        dist (x (a_map s)) (x s) = t_map s * dist (x (a_map s)) (x (b_map s)) ∧
        dist (x s) (x (b_map s)) = (1 - t_map s) * dist (x (a_map s)) (x (b_map s)) := by
      intro s; dsimp only [a_map, b_map, t_map]
      by_cases hs : s = (Fin.last n).castSucc
      · subst hs; simp only [↓reduceIte]; exact hseg
      · simp [hs]
    have hC := hCoupled (by omega : 1 < n + 2) (by omega : 1 < n + 2) x a_map b_map id t_map
      (fun s => by dsimp only [t_map]; split_ifs; exact ⟨hθ0, hθ1⟩; exact ⟨le_refl 0, zero_le_one⟩)
      hdist μ hμ_nn hμ_sum hμ_marg (homMulObj K m r) (homMulObj_ne_zero hm r)
    -- Simplify LHS (`relabelObj id`) and RHS (two terms `v0` and `v1`)
    have hLHS : P.eval (relabelObj K id (homMulObj K m r)) = P.eval (homMulObj K m r) := by
      have hiso := relabelObj_id_iso (homMulObj K m r)
      have hne : (relabelObj K id (homMulObj K m r)).t ≠ 0 := by
        intro h0; obtain ⟨g, hg⟩ := hiso.2; rw [h0, map_zero] at hg
        exact homMulObj_ne_zero hm r hg.symm
      exact pb_eval_iso P hiso hne (homMulObj_ne_zero hm r)
    rw [hLHS, Finset.sum_eq_add v0 v1 hv_ne (fun v _ h => by simp [μ, h.1, h.2])
      (fun h => absurd (Finset.mem_univ _) h) (fun h => absurd (Finset.mem_univ _) h)] at hC
    simp only [μ, ↓reduceIte, hv_ne.symm, v0, v1, Bool.false_eq_true] at hC
    -- Factor `a_map = delEmb n ∘ g0` and `fun s => if decide (s = penult) then b_map s else a_map s = delEmb n ∘ g1`
    let g0 : Fin (n + 2) → Fin (n + 1) := fun s => if h : s.1 < n then ⟨s.1, by omega⟩ else Fin.last n
    let g1 : Fin (n + 2) → Fin (n + 1) := fun s =>
      if h : s.1 < n then ⟨s.1, by omega⟩ else if s = (Fin.last n).castSucc then i₀.castSucc else Fin.last n
    have ha_comp : a_map = delEmb n ∘ g0 := by
      funext s; dsimp only [a_map, g0, delEmb, Function.comp_apply]
      by_cases h1 : s.1 < n
      · have hne : s ≠ (Fin.last n).castSucc := fun h => by subst h; simp at h1
        rw [if_neg hne, dif_pos h1, dif_pos (show (⟨s.1, by omega⟩ : Fin (n + 1)).1 < n from h1)]
      · by_cases h2 : s = (Fin.last n).castSucc
        · rw [if_pos h2, dif_neg h1, dif_neg (by simp)]
        · have hlast : s = Fin.last (n + 1) := Fin.ext (by
            have : s.1 ≠ n := fun h => h2 (Fin.ext h); have := s.2; simp only [Fin.val_last]; omega)
          rw [if_neg h2, dif_neg h1, dif_neg (by simp), hlast]
    have hb_comp : (fun s : Fin (n + 2) => if decide (s = (Fin.last n).castSucc) then b_map s else a_map s) =
        delEmb n ∘ g1 := by
      funext s; dsimp only [a_map, b_map, g1, delEmb, Function.comp_apply]
      by_cases h1 : s.1 < n
      · have hne : s ≠ (Fin.last n).castSucc := fun h => by subst h; simp at h1
        rw [decide_eq_false hne, if_neg Bool.false_ne_true, if_neg hne, dif_pos h1,
          dif_pos (show (⟨s.1, by omega⟩ : Fin (n + 1)).1 < n from h1)]
      · by_cases h2 : s = (Fin.last n).castSucc
        · subst h2; simp only [decide_true, ↓reduceIte, Fin.val_castSucc, Fin.val_last, lt_irrefl, ↓reduceDIte, i₀.2]; rfl
        · have hlast : s = Fin.last (n + 1) := Fin.ext (by
            have : s.1 ≠ n := fun h => h2 (Fin.ext h); have := s.2; simp only [Fin.val_last]; omega)
          rw [decide_eq_false h2, if_neg Bool.false_ne_true, if_neg h2, dif_neg h1,
            if_neg h2, dif_neg (by simp), hlast]
    -- Endpoint 0: `P.eval (relabelObj (delEmb n ∘ g0) (homMulObj m r)) ≤ P'.eval (homMulObj m (Fin.init r))`
    let r_init : Fin n → ℕ := Fin.init r
    have hP0_le : P.eval (relabelObj K a_map (homMulObj K m r)) ≤ P'.eval (homMulObj K m r_init) := by
      rw [ha_comp, ← X.price_relabel (by omega) (by omega) (delEmb n ∘ g0) x _ (homMulObj_ne_zero hm r)]
      have hcomp_x : x ∘ (delEmb n ∘ g0) = (x ∘ delEmb n) ∘ g0 := rfl
      rw [hcomp_x, X.price_relabel (by omega) (by omega) g0 (x ∘ delEmb n) _ (homMulObj_ne_zero hm r)]
      exact pb_eval_mono P' (relabel_g0_homMul_restrict hm r) (relabelObj_homMul_ne_zero hm r g0)
    -- Endpoint 1: `P.eval (relabelObj (delEmb n ∘ g1) (homMulObj m r)) ≤ P'.eval (homMulObj m r_upd)`
    let r_upd : Fin n → ℕ := Function.update r_init i₀ (r_init i₀ + r (Fin.last n))
    have hP1_le : P.eval (relabelObj K (fun s => if decide (s = (Fin.last n).castSucc) then b_map s else a_map s) (homMulObj K m r)) ≤
        P'.eval (homMulObj K m r_upd) := by
      rw [hb_comp, ← X.price_relabel (by omega) (by omega) (delEmb n ∘ g1) x _ (homMulObj_ne_zero hm r)]
      have hcomp_x : x ∘ (delEmb n ∘ g1) = (x ∘ delEmb n) ∘ g1 := rfl
      rw [hcomp_x, X.price_relabel (by omega) (by omega) g1 (x ∘ delEmb n) _ (homMulObj_ne_zero hm r)]
      exact pb_eval_mono P' (relabel_g1_homMul_restrict hm r i₀) (relabelObj_homMul_ne_zero hm r g1)
    -- Combine `hC`, `hP0_le`, `hP1_le`, and the cost inequality `θ * f i₀ ≤ fe`
    have hB0 := homVal_le_homB hn P' hD' hf hm r_init
    have hB1 := homVal_le_homB hn P' hD' hf hm r_upd
    have hm_r : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr hm
    dsimp only [homVal] at hB0 hB1 ⊢
    have hlin_snoc : ∑ i : Fin (n + 1), Fin.snoc (α := fun _ => ℝ) f fe i * (r i : ℝ) =
        (∑ i : Fin n, f i * (r_init i : ℝ)) + fe * (r (Fin.last n) : ℝ) := by
      rw [Fin.sum_univ_castSucc]; simp [r_init, Fin.init]
    have hlin_upd : ∑ i : Fin n, f i * (r_upd i : ℝ) =
        (∑ i : Fin n, f i * (r_init i : ℝ)) + f i₀ * (r (Fin.last n) : ℝ) := by
      rw [← Finset.add_sum_erase Finset.univ (fun i => f i * (r_upd i : ℝ)) (Finset.mem_univ i₀),
        ← Finset.add_sum_erase Finset.univ (fun i => f i * (r_init i : ℝ)) (Finset.mem_univ i₀)]
      have h1 : f i₀ * (r_upd i₀ : ℝ) = f i₀ * (r_init i₀ : ℝ) + f i₀ * (r (Fin.last n) : ℝ) := by
        simp [r_upd, Nat.cast_add, mul_add]
      have hrest : ∑ i ∈ Finset.univ.erase i₀, f i * (r_upd i : ℝ) =
          ∑ i ∈ Finset.univ.erase i₀, f i * (r_init i : ℝ) :=
        Finset.sum_congr rfl fun i hi => by simp [r_upd, Finset.ne_of_mem_erase hi]
      rw [h1, hrest]; ring
    rw [div_le_iff₀ hm_r] at hB0 hB1 ⊢
    rw [hlin_snoc]
    rw [hlin_upd] at hB1
    have hcost_r : θ * (f i₀ * (r (Fin.last n) : ℝ)) ≤ fe * (r (Fin.last n) : ℝ) := by
      have := mul_le_mul_of_nonneg_right hcost (Nat.cast_nonneg (α := ℝ) (r (Fin.last n)))
      linarith
    have hcomb := add_le_add (mul_le_mul_of_nonneg_left hP0_le (by linarith : 0 ≤ 1 - θ))
      (mul_le_mul_of_nonneg_left hP1_le hθ0)
    have hcombB := add_le_add (mul_le_mul_of_nonneg_left hB0 (by linarith : 0 ≤ 1 - θ))
      (mul_le_mul_of_nonneg_left hB1 hθ0)
    linarith
  · -- Lower bound: `r_init` padded with `0` at `(Fin.last n)`
    refine homB_le hn P' f (homB (by omega : 0 < n + 1) P (Fin.snoc f fe)) fun m hm r' => ?_
    have hev : P'.eval (homMulObj K m r') = P.eval (homMulObj K m (Fin.snoc r' 0)) := by
      rw [X.price_relabel (by omega) (by omega) (delEmb n) x _ (homMulObj_ne_zero hm r')]
      have hiso := relabelObj_delEmb_homMul_iso (K := K) hm r'
      have hne : (relabelObj K (delEmb n) (homMulObj K m r')).t ≠ 0 := by
        intro h0; obtain ⟨g, hg⟩ := hiso.2; rw [h0, map_zero] at hg
        exact homMulObj_ne_zero hm _ hg.symm
      exact pb_eval_iso P hiso hne (homMulObj_ne_zero hm _)
    have hlin : ∑ i : Fin (n + 1), Fin.snoc (α := fun _ => ℝ) f fe i * ((Fin.snoc (α := fun _ => ℕ) r' 0 i) : ℝ) =
        ∑ i : Fin n, f i * (r' i : ℝ) := by
      rw [Fin.sum_univ_castSucc]; simp
    have hval_eq : homVal hn P' m r' f = homVal (by omega : 0 < n + 1) P m (Fin.snoc r' 0) (Fin.snoc f fe) := by
      dsimp only [homVal]; rw [hev, hlin]
    rw [hval_eq]
    exact homVal_le_homB (by omega : 0 < n + 1) P hD hf_snoc hm (Fin.snoc r' 0)

/-! ### Radial contraction of `qProfile` and two-sided `HasDerivAt` of `Q_k^a` (`k ∈ {3, 4}`) -/

private def radialPtsAdjoin (ctx : StarCtx) {k : ℕ} (idx : Fin k → Fin 4)
    (a lam : Fin k → ℝ) (m : ℕ) (hm : m ≤ k) : Fin (k + m + 1) → ctx.X.carrier := fun t =>
  if h1 : t.1 < k then ctx.ray (idx ⟨t.1, h1⟩) (a ⟨t.1, h1⟩)
  else if h2 : t.1 < k + m then ctx.ray (idx ⟨t.1 - k, by omega⟩) (lam ⟨t.1 - k, by omega⟩ * a ⟨t.1 - k, by omega⟩)
  else ctx.O

private def radialCostAdjoin {k : ℕ} (lam ℓ : Fin k → ℝ) (t0 N_r : ℝ) (m : ℕ) (hm : m ≤ k) :
    Fin (k + m) → ℝ := fun t =>
  if h1 : t.1 < k then (ℓ ⟨t.1, h1⟩ + t0) / N_r
  else (lam ⟨t.1 - k, by omega⟩ * ℓ ⟨t.1 - k, by omega⟩ + t0) / N_r

private lemma homB_radial_adjoin_all (ctx : StarCtx) {k : ℕ} (hk : 2 < k)
    (idx : Fin k → Fin 4) (a lam ℓ : Fin k → ℝ)
    (ha : ∀ i, 0 < a i) (hlam0 : ∀ i, 0 < lam i) (hlam1 : ∀ i, lam i ≤ 1)
    (hℓ : ∀ i, 0 < ℓ i) {N_r t0 : ℝ} (hN_r : 0 < N_r) (ht0 : 0 ≤ t0) :
    ∀ (m : ℕ) (hm : m ≤ k),
      homB (by omega : 0 < k + m)
        (ctx.X.price (by omega : 1 < k + m + 1) (radialPtsAdjoin ctx idx a lam m hm))
        (radialCostAdjoin lam ℓ t0 N_r m hm) =
      homB (by omega : 0 < k)
        (ctx.X.price (by omega : 1 < k + 1) (Fin.snoc (fun i => ctx.ray (idx i) (a i)) ctx.O))
        (fun i => (ℓ i + t0) / N_r) := by
  have hscale_pos : ∀ (m : ℕ) (hm : m ≤ k),
      0 < (ctx.X.price (by omega : 1 < k + m + 1) (radialPtsAdjoin ctx idx a lam m hm)).scale := by
    intro m hm
    have h1 := pb_dist_le_scale (ctx.X.price (by omega : 1 < k + m + 1) (radialPtsAdjoin ctx idx a lam m hm))
      ⟨0, by omega⟩ (Fin.last (k + m))
    rw [ctx.X.price_edge] at h1
    have h0 : radialPtsAdjoin ctx idx a lam m hm ⟨0, by omega⟩ = ctx.ray (idx ⟨0, by omega⟩) (a ⟨0, by omega⟩) := by
      unfold radialPtsAdjoin; rw [dif_pos (show (⟨0, by omega⟩ : Fin (k + m + 1)).1 < k by dsimp only; omega)]
    have hlast : radialPtsAdjoin ctx idx a lam m hm (Fin.last (k + m)) = ctx.O := by
      unfold radialPtsAdjoin
      rw [dif_neg (show ¬ (Fin.last (k + m)).1 < k by simp),
        dif_neg (show ¬ (Fin.last (k + m)).1 < k + m by simp)]
    rw [h0, hlast, dist_comm, ctx.hdistO _ _ (ha _).le] at h1
    linarith [ha ⟨0, by omega⟩]
  intro m
  induction m with
  | zero =>
    intro hm
    have hx_eq : radialPtsAdjoin ctx idx a lam 0 hm = Fin.snoc (fun i => ctx.ray (idx i) (a i)) ctx.O := by
      funext t; unfold radialPtsAdjoin
      refine Fin.lastCases ?_ (fun i => ?_) t
      · rw [Fin.snoc_last, dif_neg (show ¬ (Fin.last k).1 < k by simp),
          dif_neg (show ¬ (Fin.last k).1 < k + 0 by simp)]
      · rw [Fin.snoc_castSucc, dif_pos (show i.castSucc.1 < k from i.2)]; rfl
    have hf_eq : radialCostAdjoin lam ℓ t0 N_r 0 hm = fun i => (ℓ i + t0) / N_r := by
      funext i; unfold radialCostAdjoin; rw [dif_pos (show i.1 < k by have := i.2; omega)]; rfl
    rw [hx_eq, hf_eq]
  | succ m ih =>
    intro hm
    have hm' : m ≤ k := by omega
    have hcomp : radialPtsAdjoin ctx idx a lam (m + 1) hm ∘ delEmb (k + m) = radialPtsAdjoin ctx idx a lam m hm' := by
      funext t; unfold radialPtsAdjoin delEmb; dsimp only [Function.comp_apply]
      by_cases ht : t.1 < k + m
      · rw [dif_pos ht]
        by_cases h1 : t.1 < k
        · rw [dif_pos (show (⟨t.1, by omega⟩ : Fin (k + m + 2)).1 < k from h1), dif_pos h1]
        · rw [dif_neg (show ¬ (⟨t.1, by omega⟩ : Fin (k + m + 2)).1 < k from h1),
            dif_pos (show (⟨t.1, by omega⟩ : Fin (k + m + 2)).1 < k + (m + 1) by dsimp only; omega),
            dif_neg h1, dif_pos ht]
      · rw [dif_neg ht,
          dif_neg (show ¬ (Fin.last (k + m + 1)).1 < k by simp; omega),
          dif_neg (show ¬ (Fin.last (k + m + 1)).1 < k + (m + 1) by simp; omega),
          dif_neg (show ¬ t.1 < k by omega), dif_neg ht]
    have hcost_snoc : radialCostAdjoin lam ℓ t0 N_r (m + 1) hm =
        Fin.snoc (radialCostAdjoin lam ℓ t0 N_r m hm')
          ((lam ⟨m, by omega⟩ * ℓ ⟨m, by omega⟩ + t0) / N_r) := by
      funext t
      refine Fin.lastCases ?_ (fun i => ?_) t
      · rw [Fin.snoc_last]; unfold radialCostAdjoin
        rw [dif_neg (by simp only [Fin.val_last, Nat.add_eq]; omega)]
        congr 2; congr 1
        · congr 1; apply Fin.ext; simp only [Fin.val_last, Nat.add_eq]; omega
        · congr 1; apply Fin.ext; simp only [Fin.val_last, Nat.add_eq]; omega
      · rw [Fin.snoc_castSucc]; unfold radialCostAdjoin
        by_cases h1 : i.1 < k
        · rw [dif_pos (show i.castSucc.1 < k from h1), dif_pos h1]; rfl
        · rw [dif_neg (show ¬ i.castSucc.1 < k from h1), dif_neg h1]; rfl
    let i₀ : Fin (k + m) := ⟨m, by omega⟩
    have hseg : dist (radialPtsAdjoin ctx idx a lam (m + 1) hm (Fin.last (k + m + 1)))
          (radialPtsAdjoin ctx idx a lam (m + 1) hm (Fin.last (k + m)).castSucc) =
        lam ⟨m, by omega⟩ * dist (radialPtsAdjoin ctx idx a lam (m + 1) hm (Fin.last (k + m + 1)))
          (radialPtsAdjoin ctx idx a lam (m + 1) hm i₀.castSucc.castSucc) ∧
      dist (radialPtsAdjoin ctx idx a lam (m + 1) hm (Fin.last (k + m)).castSucc)
          (radialPtsAdjoin ctx idx a lam (m + 1) hm i₀.castSucc.castSucc) =
        (1 - lam ⟨m, by omega⟩) * dist (radialPtsAdjoin ctx idx a lam (m + 1) hm (Fin.last (k + m + 1)))
          (radialPtsAdjoin ctx idx a lam (m + 1) hm i₀.castSucc.castSucc) := by
      have hO : radialPtsAdjoin ctx idx a lam (m + 1) hm (Fin.last (k + m + 1)) = ctx.O := by
        unfold radialPtsAdjoin
        rw [dif_neg (show ¬ (Fin.last (k + m + 1)).1 < k by simp; omega),
          dif_neg (show ¬ (Fin.last (k + m + 1)).1 < k + (m + 1) by simp only [Fin.val_last]; omega)]
      have hpen : radialPtsAdjoin ctx idx a lam (m + 1) hm (Fin.last (k + m)).castSucc =
          ctx.ray (idx ⟨m, by omega⟩) (lam ⟨m, by omega⟩ * a ⟨m, by omega⟩) := by
        unfold radialPtsAdjoin
        rw [dif_neg (show ¬ (Fin.last (k + m)).castSucc.1 < k by simp),
          dif_pos (show (Fin.last (k + m)).castSucc.1 < k + (m + 1) by simp)]
        have hidx_m : (⟨(Fin.last (k + m)).castSucc.1 - k, by simp; omega⟩ : Fin k) = ⟨m, by omega⟩ :=
          Fin.ext (by simp)
        rw [hidx_m]
      have hi0 : radialPtsAdjoin ctx idx a lam (m + 1) hm i₀.castSucc.castSucc =
          ctx.ray (idx ⟨m, by omega⟩) (a ⟨m, by omega⟩) := by
        unfold radialPtsAdjoin
        rw [dif_pos (show i₀.castSucc.castSucc.1 < k by dsimp only [i₀]; simp; omega)]
        rfl
      rw [hO, hpen, hi0, ctx.hdistO _ _ (mul_pos (hlam0 _) (ha _)).le, ctx.hdistO _ _ (ha _).le,
        ctx.hdist_eq _ _ _ (mul_pos (hlam0 _) (ha _)).le (ha _).le]
      constructor
      · ring
      · have hsub_eq : lam ⟨m, by omega⟩ * a ⟨m, by omega⟩ - a ⟨m, by omega⟩ =
            -((1 - lam ⟨m, by omega⟩) * a ⟨m, by omega⟩) := by ring
        rw [hsub_eq, abs_neg, abs_of_nonneg (mul_nonneg (sub_nonneg.mpr (hlam1 _)) (ha _).le)]
    have hcost_le : lam ⟨m, by omega⟩ * radialCostAdjoin lam ℓ t0 N_r m hm' i₀ ≤
        (lam ⟨m, by omega⟩ * ℓ ⟨m, by omega⟩ + t0) / N_r := by
      unfold radialCostAdjoin; rw [dif_pos (show i₀.1 < k by dsimp only [i₀]; omega)]
      have h1 : lam ⟨m, by omega⟩ * ((ℓ ⟨m, by omega⟩ + t0) / N_r) =
          (lam ⟨m, by omega⟩ * ℓ ⟨m, by omega⟩ + lam ⟨m, by omega⟩ * t0) / N_r := by ring
      change lam ⟨m, by omega⟩ * ((ℓ ⟨m, by omega⟩ + t0) / N_r) ≤ _
      rw [h1]
      exact div_le_div_of_nonneg_right (by nlinarith [hlam1 ⟨m, by omega⟩, ht0]) hN_r.le
    have hcost_pos : ∀ j : Fin (k + m), 0 < radialCostAdjoin lam ℓ t0 N_r m hm' j := fun j => by
      unfold radialCostAdjoin; split_ifs with h1
      · exact div_pos (by linarith [hℓ ⟨j.1, h1⟩, ht0]) hN_r
      · exact div_pos (by linarith [mul_pos (hlam0 ⟨j.1 - k, by omega⟩) (hℓ ⟨j.1 - k, by omega⟩), ht0]) hN_r
    have hfe_pos : 0 < (lam ⟨m, by omega⟩ * ℓ ⟨m, by omega⟩ + t0) / N_r :=
      div_pos (by linarith [mul_pos (hlam0 ⟨m, by omega⟩) (hℓ ⟨m, by omega⟩), ht0]) hN_r
    have hstep := homB_adjoin_segment (by omega : 0 < k + m) ctx.X ctx.hCoupled
      (radialPtsAdjoin ctx idx a lam (m + 1) hm) i₀ (hlam0 ⟨m, by omega⟩).le (hlam1 ⟨m, by omega⟩)
      hseg (hscale_pos (m + 1) hm) (by rw [hcomp]; exact hscale_pos m hm') hcost_pos hfe_pos hcost_le
    rw [← hcost_snoc, hcomp] at hstep
    exact hstep.trans (ih hm')

private def radialPtsDel (ctx : StarCtx) {k : ℕ} (idx : Fin k → Fin 4)
    (a lam : Fin k → ℝ) (r_rem : ℕ) (hr : r_rem ≤ k) : Fin (k + r_rem + 1) → ctx.X.carrier := fun t =>
  if h1 : t.1 < k then ctx.ray (idx ⟨t.1, h1⟩) (lam ⟨t.1, h1⟩ * a ⟨t.1, h1⟩)
  else if h2 : t.1 < k + r_rem then ctx.ray (idx ⟨t.1 - k, by omega⟩) (a ⟨t.1 - k, by omega⟩)
  else ctx.O

private def radialCostDel {k : ℕ} (lam ℓ : Fin k → ℝ) (t0 N_r : ℝ) (r_rem : ℕ) (hr : r_rem ≤ k) :
    Fin (k + r_rem) → ℝ := fun t =>
  if h1 : t.1 < k then (lam ⟨t.1, h1⟩ * ℓ ⟨t.1, h1⟩ + t0) / N_r
  else (ℓ ⟨t.1 - k, by omega⟩ + t0) / N_r

private lemma homB_radial_del_all (ctx : StarCtx) {k : ℕ} (hk : 2 < k)
    (idx : Fin k → Fin 4) (a lam ℓ : Fin k → ℝ)
    (ha : ∀ i, 0 < a i) (hlam0 : ∀ i, 0 < lam i) (hℓ : ∀ i, 0 < ℓ i)
    {N_r s : ℝ} (hN_r : 0 < N_r) (hs : 0 < s) :
    ∀ (r_rem : ℕ) (hr : r_rem ≤ k),
      homB (by omega : 0 < k)
        (ctx.X.price (by omega : 1 < k + 1) (Fin.snoc (fun i => ctx.ray (idx i) (lam i * a i)) ctx.O))
        (fun i => lam i * ℓ i / N_r) -
      homB (by omega : 0 < k)
        (ctx.X.price (by omega : 1 < k + 1) (Fin.snoc (fun i => ctx.ray (idx i) (lam i * a i)) ctx.O))
        (fun i => (lam i * ℓ i + s) / N_r) ≤
      homB (by omega : 0 < k + r_rem)
        (ctx.X.price (by omega : 1 < k + r_rem + 1) (radialPtsDel ctx idx a lam r_rem hr))
        (radialCostDel lam ℓ 0 N_r r_rem hr) -
      homB (by omega : 0 < k + r_rem)
        (ctx.X.price (by omega : 1 < k + r_rem + 1) (radialPtsDel ctx idx a lam r_rem hr))
        (radialCostDel lam ℓ s N_r r_rem hr) := by
  have hscale_del : ∀ (r_rem : ℕ) (hr : r_rem ≤ k),
      0 < (ctx.X.price (by omega : 1 < k + r_rem + 1) (radialPtsDel ctx idx a lam r_rem hr)).scale := by
    intro r_rem hr
    have h1 := pb_dist_le_scale (ctx.X.price (by omega : 1 < k + r_rem + 1) (radialPtsDel ctx idx a lam r_rem hr))
      ⟨0, by omega⟩ (Fin.last (k + r_rem))
    rw [ctx.X.price_edge] at h1
    have h0 : radialPtsDel ctx idx a lam r_rem hr ⟨0, by omega⟩ =
        ctx.ray (idx ⟨0, by omega⟩) (lam ⟨0, by omega⟩ * a ⟨0, by omega⟩) := by
      unfold radialPtsDel; rw [dif_pos (show (⟨0, by omega⟩ : Fin (k + r_rem + 1)).1 < k by dsimp only; omega)]
    have hlast : radialPtsDel ctx idx a lam r_rem hr (Fin.last (k + r_rem)) = ctx.O := by
      unfold radialPtsDel
      rw [dif_neg (show ¬ (Fin.last (k + r_rem)).1 < k by simp),
        dif_neg (show ¬ (Fin.last (k + r_rem)).1 < k + r_rem by simp)]
    rw [h0, hlast, dist_comm, ctx.hdistO _ _ (mul_pos (hlam0 _) (ha _)).le] at h1
    linarith [mul_pos (hlam0 ⟨0, by omega⟩) (ha ⟨0, by omega⟩)]
  intro r_rem
  induction r_rem with
  | zero =>
    intro hr
    have hx_eq : radialPtsDel ctx idx a lam 0 hr = Fin.snoc (fun i => ctx.ray (idx i) (lam i * a i)) ctx.O := by
      funext t; unfold radialPtsDel
      refine Fin.lastCases ?_ (fun i => ?_) t
      · rw [Fin.snoc_last, dif_neg (show ¬ (Fin.last k).1 < k by simp),
          dif_neg (show ¬ (Fin.last k).1 < k + 0 by simp)]
      · rw [Fin.snoc_castSucc, dif_pos (show i.castSucc.1 < k from i.2)]; rfl
    have hf0 : radialCostDel lam ℓ 0 N_r 0 hr = fun i => lam i * ℓ i / N_r := by
      funext i; unfold radialCostDel; rw [dif_pos (show i.1 < k by have := i.2; omega), add_zero]; rfl
    have hfs : radialCostDel lam ℓ s N_r 0 hr = fun i => (lam i * ℓ i + s) / N_r := by
      funext i; unfold radialCostDel; rw [dif_pos (show i.1 < k by have := i.2; omega)]; rfl
    rw [hx_eq, hf0, hfs]
  | succ r_rem ih =>
    intro hr
    have hr' : r_rem ≤ k := by omega
    have hcomp : radialPtsDel ctx idx a lam (r_rem + 1) hr ∘ delEmb (k + r_rem) =
        radialPtsDel ctx idx a lam r_rem hr' := by
      funext t; unfold radialPtsDel delEmb; dsimp only [Function.comp_apply]
      by_cases ht : t.1 < k + r_rem
      · rw [dif_pos ht]
        by_cases h1 : t.1 < k
        · rw [dif_pos (show (⟨t.1, by omega⟩ : Fin (k + r_rem + 2)).1 < k from h1), dif_pos h1]
        · rw [dif_neg (show ¬ (⟨t.1, by omega⟩ : Fin (k + r_rem + 2)).1 < k from h1),
            dif_pos (show (⟨t.1, by omega⟩ : Fin (k + r_rem + 2)).1 < k + (r_rem + 1) by dsimp only; omega),
            dif_neg h1, dif_pos ht]
      · rw [dif_neg ht,
          dif_neg (show ¬ (Fin.last (k + r_rem + 1)).1 < k by simp; omega),
          dif_neg (show ¬ (Fin.last (k + r_rem + 1)).1 < k + (r_rem + 1) by simp; omega),
          dif_neg (show ¬ t.1 < k by omega), dif_neg ht]
    have hf_pos : ∀ j : Fin (k + (r_rem + 1)), 0 < radialCostDel lam ℓ 0 N_r (r_rem + 1) hr j := fun j => by
      unfold radialCostDel; split_ifs with h1
      · rw [add_zero]; exact div_pos (mul_pos (hlam0 _) (hℓ _)) hN_r
      · rw [add_zero]; exact div_pos (hℓ _) hN_r
    have hstep := homB_delete_last (by omega : 0 < k + r_rem) ctx.X (radialPtsDel ctx idx a lam (r_rem + 1) hr)
      (hscale_del (r_rem + 1) hr) (by rw [hcomp]; exact hscale_del r_rem hr') hf_pos (div_pos hs hN_r)
    rw [hcomp] at hstep
    have hf_sub : (fun i : Fin (k + r_rem) => radialCostDel lam ℓ 0 N_r (r_rem + 1) hr i.castSucc) =
        radialCostDel lam ℓ 0 N_r r_rem hr' := by
      funext i; unfold radialCostDel; by_cases h1 : i.1 < k
      · rw [dif_pos (show i.castSucc.1 < k from h1), dif_pos h1]; rfl
      · rw [dif_neg (show ¬ i.castSucc.1 < k from h1), dif_neg h1]; rfl
    have hfs1 : (fun i : Fin (k + r_rem) => radialCostDel lam ℓ 0 N_r (r_rem + 1) hr i.castSucc + s / N_r) =
        radialCostDel lam ℓ s N_r r_rem hr' := by
      funext i; unfold radialCostDel; by_cases h1 : i.1 < k
      · rw [dif_pos (show i.castSucc.1 < k from h1), dif_pos h1, add_zero, add_div]; rfl
      · rw [dif_neg (show ¬ i.castSucc.1 < k from h1), dif_neg h1, add_zero, add_div]; rfl
    have hfs2 : (fun i : Fin (k + (r_rem + 1)) => radialCostDel lam ℓ 0 N_r (r_rem + 1) hr i + s / N_r) =
        radialCostDel lam ℓ s N_r (r_rem + 1) hr := by
      funext i; unfold radialCostDel; by_cases h1 : i.1 < k
      · rw [dif_pos h1, dif_pos h1, add_zero, add_div]
      · rw [dif_neg h1, dif_neg h1, add_zero, add_div]
    dsimp only at hstep
    rw [hf_sub, hfs1] at hstep
    erw [hfs2] at hstep
    exact (ih hr').trans hstep

private lemma qProfile_radial_contraction_star (ctx : StarCtx) {k : ℕ} (hk : 2 < k)
    (idx : Fin k → Fin 4) (_hidx : Function.Injective idx)
    (a : Fin k → ℝ) (ha : ∀ i, 0 < a i)
    (lam : Fin k → ℝ) (hlam0 : ∀ i, 0 < lam i) (hlam1 : ∀ i, lam i ≤ 1)
    (ℓ : Fin k → ℝ) (hℓ : ∀ i, 0 < ℓ i) {s : ℝ} (hs : 0 < s) :
    let P_A := ctx.X.price (by omega : 1 < k + 1) (Fin.snoc (fun i => ctx.ray (idx i) (a i)) ctx.O)
    let P_Al := ctx.X.price (by omega : 1 < k + 1) (Fin.snoc (fun i => ctx.ray (idx i) (lam i * a i)) ctx.O)
    qProfile (by omega : 0 < k) P_Al (fun i => lam i * ℓ i) -
      qProfile (by omega : 0 < k) P_Al (fun i => lam i * ℓ i + s) ≤
      qProfile (by omega : 0 < k) P_A ℓ - qProfile (by omega : 0 < k) P_A (fun i => ℓ i + s) := by
  intro P_A P_Al
  have hD_A : 0 < P_A.scale := by
    have h1 := pb_dist_le_scale P_A (⟨0, by omega⟩ : Fin k).castSucc (Fin.last k)
    dsimp only [P_A] at h1; rw [ctx.X.price_edge] at h1
    simp only [Fin.snoc_castSucc, Fin.snoc_last] at h1
    rw [dist_comm, ctx.hdistO _ _ (ha _).le] at h1
    linarith [ha ⟨0, by omega⟩]
  have hD_Al : 0 < P_Al.scale := by
    have h1 := pb_dist_le_scale P_Al (⟨0, by omega⟩ : Fin k).castSucc (Fin.last k)
    dsimp only [P_Al] at h1; rw [ctx.X.price_edge] at h1
    simp only [Fin.snoc_castSucc, Fin.snoc_last] at h1
    rw [dist_comm, ctx.hdistO _ _ (mul_pos (hlam0 _) (ha _)).le] at h1
    linarith [mul_pos (hlam0 ⟨0, by omega⟩) (ha ⟨0, by omega⟩)]
  let σ_swap : Equiv.Perm (Fin (k + k)) :=
    { toFun := fun i => if h : i.1 < k then ⟨i.1 + k, by omega⟩ else ⟨i.1 - k, by omega⟩
      invFun := fun i => if h : i.1 < k then ⟨i.1 + k, by omega⟩ else ⟨i.1 - k, by omega⟩
      left_inv := fun i => by
        dsimp only
        by_cases h1 : i.1 < k
        · rw [dif_pos h1, dif_neg (show ¬ i.1 + k < k by omega)]; exact Fin.ext (by dsimp only; omega)
        · rw [dif_neg h1, dif_pos (show i.1 - k < k by omega)]; exact Fin.ext (by dsimp only; omega)
      right_inv := fun i => by
        dsimp only
        by_cases h1 : i.1 < k
        · rw [dif_pos h1, dif_neg (show ¬ i.1 + k < k by omega)]; exact Fin.ext (by dsimp only; omega)
        · rw [dif_neg h1, dif_pos (show i.1 - k < k by omega)]; exact Fin.ext (by dsimp only; omega) }
  have hB_ineq : ∀ N : ℕ, 1 ≤ N →
      homB (by omega : 0 < k) P_Al (fun i => lam i * ℓ i / (N : ℝ)) -
      homB (by omega : 0 < k) P_Al (fun i => (lam i * ℓ i + s) / (N : ℝ)) ≤
      homB (by omega : 0 < k) P_A (fun i => ℓ i / (N : ℝ)) -
      homB (by omega : 0 < k) P_A (fun i => (ℓ i + s) / (N : ℝ)) := by
    intro N hN
    have hN_r : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN
    have hperm_eq : ∀ t0 : ℝ,
        homB (by omega : 0 < k + k)
          (ctx.X.price (by omega : 1 < k + k + 1) (radialPtsDel ctx idx a lam k (le_refl k)))
          (radialCostDel lam ℓ t0 (N : ℝ) k (le_refl k)) =
        homB (by omega : 0 < k + k)
          (ctx.X.price (by omega : 1 < k + k + 1) (radialPtsAdjoin ctx idx a lam k (le_refl k)))
          (radialCostAdjoin lam ℓ t0 (N : ℝ) k (le_refl k)) := by
      intro t0
      have hp := homB_perm_inputs (by omega : 0 < k + k) ctx.X
        (radialPtsAdjoin ctx idx a lam k (le_refl k)) σ_swap (radialCostAdjoin lam ℓ t0 (N : ℝ) k (le_refl k))
      have hx_swap : radialPtsAdjoin ctx idx a lam k (le_refl k) ∘
          (Equiv.mk (Fin.lastCases (Fin.last (k + k)) (fun i => (σ_swap i).castSucc))
            (Fin.lastCases (Fin.last (k + k)) (fun i => (σ_swap.symm i).castSucc))
            (Fin.lastCases (by dsimp only; rw [Fin.lastCases_last, Fin.lastCases_last]) (fun i => by simp))
            (Fin.lastCases (by dsimp only; rw [Fin.lastCases_last, Fin.lastCases_last]) (fun i => by simp))) =
          radialPtsDel ctx idx a lam k (le_refl k) := by
        funext t
        refine Fin.lastCases ?_ (fun i => ?_) t
        · simp only [Function.comp_apply, Equiv.coe_fn_mk, Fin.lastCases_last]
          unfold radialPtsAdjoin radialPtsDel
          rw [dif_neg (show ¬ (Fin.last (k + k)).1 < k by simp),
            dif_neg (show ¬ (Fin.last (k + k)).1 < k + k by simp),
            dif_neg (show ¬ (Fin.last (k + k)).1 < k by simp),
            dif_neg (show ¬ (Fin.last (k + k)).1 < k + k by simp)]
        · simp only [Function.comp_apply, Equiv.coe_fn_mk, Fin.lastCases_castSucc]
          unfold radialPtsAdjoin radialPtsDel
          by_cases h1 : i.1 < k
          · have hsw : (σ_swap i).castSucc.1 = i.1 + k := by simp only [σ_swap, Equiv.coe_fn_mk, Fin.val_castSucc, dif_pos h1]
            rw [dif_neg (show ¬ (σ_swap i).castSucc.1 < k by omega),
              dif_pos (show (σ_swap i).castSucc.1 < k + k by omega),
              dif_pos (show i.castSucc.1 < k from h1)]
            have hidx_eq : (⟨(σ_swap i).castSucc.1 - k, by omega⟩ : Fin k) = ⟨i.castSucc.1, h1⟩ :=
              Fin.ext (by change (σ_swap i).castSucc.1 - k = i.1; omega)
            rw [hidx_eq]
          · have hsw : (σ_swap i).castSucc.1 = i.1 - k := by simp only [σ_swap, Equiv.coe_fn_mk, Fin.val_castSucc, dif_neg h1]
            rw [dif_pos (show (σ_swap i).castSucc.1 < k by have := i.2; omega),
              dif_neg (show ¬ i.castSucc.1 < k from h1),
              dif_pos (show i.castSucc.1 < k + k from i.2)]
            have hidx_eq : (⟨(σ_swap i).castSucc.1, by have := i.2; omega⟩ : Fin k) =
                ⟨i.castSucc.1 - k, by simp only [Fin.val_castSucc]; have := i.2; omega⟩ :=
              Fin.ext (by change (σ_swap i).castSucc.1 = i.1 - k; omega)
            rw [hidx_eq]
      have hf_swap : radialCostAdjoin lam ℓ t0 (N : ℝ) k (le_refl k) ∘ σ_swap =
          radialCostDel lam ℓ t0 (N : ℝ) k (le_refl k) := by
        funext i; simp only [Function.comp_apply]; unfold radialCostAdjoin radialCostDel
        by_cases h1 : i.1 < k
        · have hsw : (σ_swap i).1 = i.1 + k := by simp only [σ_swap, Equiv.coe_fn_mk, dif_pos h1]
          rw [dif_neg (show ¬ (σ_swap i).1 < k by omega), dif_pos h1]
          have hidx_eq : (⟨(σ_swap i).1 - k, by omega⟩ : Fin k) = ⟨i.1, h1⟩ :=
            Fin.ext (by change (σ_swap i).1 - k = i.1; omega)
          rw [hidx_eq]
        · have hsw : (σ_swap i).1 = i.1 - k := by simp only [σ_swap, Equiv.coe_fn_mk, dif_neg h1]
          rw [dif_pos (show (σ_swap i).1 < k by have := i.2; omega), dif_neg h1]
          have hidx_eq : (⟨(σ_swap i).1, by have := i.2; omega⟩ : Fin k) = ⟨i.1 - k, by have := i.2; omega⟩ :=
            Fin.ext (by change (σ_swap i).1 = i.1 - k; omega)
          rw [hidx_eq]
      rw [← hx_swap, ← hf_swap]; exact hp
    have h0 := homB_radial_adjoin_all ctx hk idx a lam ℓ ha hlam0 hlam1 hℓ hN_r (le_refl 0) k (le_refl k)
    have hs' := homB_radial_adjoin_all ctx hk idx a lam ℓ ha hlam0 hlam1 hℓ hN_r hs.le k (le_refl k)
    have hd := homB_radial_del_all ctx hk idx a lam ℓ ha hlam0 hℓ hN_r hs k (le_refl k)
    rw [hperm_eq 0, hperm_eq s, h0, hs'] at hd
    have h0eq : (fun i => (ℓ i + 0) / (N : ℝ)) = fun i => ℓ i / (N : ℝ) := by funext i; simp
    rw [h0eq] at hd
    exact hd
  -- Send `N → ∞` using `homB_tendsto_qProfile`!
  have hlim1 := (homB_tendsto_qProfile (by omega : 0 < k) P_Al hD_Al (ℓ := fun i => lam i * ℓ i) (fun i => mul_pos (hlam0 i) (hℓ i))).sub
    (homB_tendsto_qProfile (by omega : 0 < k) P_Al hD_Al (ℓ := fun i => lam i * ℓ i + s) (fun i => by linarith [mul_pos (hlam0 i) (hℓ i)]))
  have hlim2 := (homB_tendsto_qProfile (by omega : 0 < k) P_A hD_A (ℓ := ℓ) hℓ).sub
    (homB_tendsto_qProfile (by omega : 0 < k) P_A hD_A (ℓ := fun i => ℓ i + s) (fun i => by linarith [hℓ i]))
  refine le_of_tendsto_of_tendsto hlim1 hlim2 ?_
  filter_upwards [eventually_ge_atTop 1] with N hN
  have h := hB_ineq N hN
  linarith

private def QStar (ctx : StarCtx) {k : ℕ} (hk : 2 < k) (idx : Fin k → Fin 4)
    (a ℓ : Fin k → ℝ) : ℝ :=
  qProfile (by omega : 0 < k)
    (ctx.X.price (by omega : 1 < k + 1) (Fin.snoc (fun i => ctx.ray (idx i) (a i)) ctx.O)) ℓ

private lemma QStar_homog (ctx : StarCtx) {k : ℕ} (hk : 2 < k) (idx : Fin k → Fin 4)
    (a ℓ : Fin k → ℝ) (ha : ∀ i, 0 < a i) (hℓ : ∀ i, 0 < ℓ i) {c : ℝ} (hc : 0 < c) :
    QStar ctx hk idx (fun i => c * a i) (fun i => c * ℓ i) = c * QStar ctx hk idx a ℓ := by
  unfold QStar
  let P1 := ctx.X.price (by omega : 1 < k + 1) (Fin.snoc (fun i => ctx.ray (idx i) (a i)) ctx.O)
  let P2 := ctx.X.price (by omega : 1 < k + 1) (Fin.snoc (fun i => ctx.ray (idx i) (c * a i)) ctx.O)
  let idx_ext : Fin (k + 1) → Fin 4 := Fin.snoc idx 0
  let r_ext : Fin (k + 1) → ℝ := Fin.snoc a 0
  have hpts1 : Fin.snoc (fun i => ctx.ray (idx i) (a i)) ctx.O = fun s => ctx.ray (idx_ext s) (r_ext s) := by
    funext s; refine Fin.lastCases ?_ (fun i => ?_) s
    · simp [idx_ext, r_ext, ctx.hray0]
    · simp [idx_ext, r_ext]
  have hpts2 : Fin.snoc (fun i => ctx.ray (idx i) (c * a i)) ctx.O = fun s => ctx.ray (idx_ext s) (c * r_ext s) := by
    funext s; refine Fin.lastCases ?_ (fun i => ?_) s
    · simp [idx_ext, r_ext, ctx.hray0]
    · simp [idx_ext, r_ext]
  have hP2_eval : ∀ T : MME.TensorObj ctx.F (k + 1), T.t ≠ 0 → P2.eval T = c * P1.eval T := by
    intro T hT; dsimp only [P1, P2]; rw [hpts1, hpts2]
    exact ctx.hHomog (by omega) idx_ext r_ext
      (Fin.lastCases (by simp [r_ext]) (fun i => by simp [r_ext, (ha i).le])) c hc T hT
  have hP2_scale : P2.scale = c * P1.scale := by
    dsimp only [P1, P2]; rw [hpts1, hpts2]
    exact price_scale_homog ctx (by omega) idx_ext r_ext
      (Fin.lastCases (by simp [r_ext]) (fun i => by simp [r_ext, (ha i).le])) hc
  have hprof : ∀ t : Fin (k + 1) → ℝ, (∀ j, 0 < t j) →
      polyProfile P2 (Fin.last k) t = c * polyProfile P1 (Fin.last k) t := by
    intro t ht
    have h1 := (polyProfile_tendsto P1 (Fin.last k) (fun j _ => ht j)).const_mul c
    have h2 := polyProfile_tendsto P2 (Fin.last k) (fun j _ => ht j)
    refine tendsto_nhds_unique h2 (h1.congr fun N => ?_)
    rw [hP2_eval _ (polyMulKObj_ne_zero (by omega) (Fin.last k) _ fun _ _ => Nat.lt_of_lt_of_le Nat.zero_lt_one (le_max_left _ _)),
      hP2_scale]; ring
  have hD1 : 0 < P1.scale := by
    have h1 := pb_dist_le_scale P1 (⟨0, by omega⟩ : Fin k).castSucc (Fin.last k)
    dsimp only [P1] at h1; rw [ctx.X.price_edge] at h1
    simp only [Fin.snoc_castSucc, Fin.snoc_last] at h1
    rw [dist_comm, ctx.hdistO _ _ (ha _).le] at h1; linarith [ha ⟨0, by omega⟩]
  have hD2 : 0 < P2.scale := by rw [hP2_scale]; positivity
  refine le_antisymm ?_ ?_
  · refine qProfile_le (by omega) P2 (fun i => c * ℓ i) _ fun t ht => ?_
    have hle := le_qProfile (by omega) P1 hD1 hℓ t ht
    have hmul := mul_le_mul_of_nonneg_left hle hc.le
    rw [hP2_scale, hprof t ht]
    have hlin : ∑ i : Fin k, (c * ℓ i) * t i.castSucc = c * ∑ i : Fin k, ℓ i * t i.castSucc := by
      rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun i _ => by ring
    rw [hlin]; linarith
  · have hle : qProfile (by omega) P1 ℓ ≤ c⁻¹ * qProfile (by omega) P2 (fun i => c * ℓ i) := by
      refine qProfile_le (by omega) P1 ℓ _ fun t ht => ?_
      have h2 := le_qProfile (by omega) P2 hD2 (fun i => mul_pos hc (hℓ i)) t ht
      rw [hP2_scale, hprof t ht] at h2
      have hlin : ∑ i : Fin k, (c * ℓ i) * t i.castSucc = c * ∑ i : Fin k, ℓ i * t i.castSucc := by
        rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun i _ => by ring
      rw [hlin] at h2
      have hmul := mul_le_mul_of_nonneg_left h2 (inv_pos.mpr hc).le
      have hcancel : c⁻¹ * (c * P1.scale + c * polyProfile P1 (Fin.last k) t - c * ∑ i : Fin k, ℓ i * t i.castSucc) =
          P1.scale + polyProfile P1 (Fin.last k) t - ∑ i : Fin k, ℓ i * t i.castSucc := by
        field_simp [hc.ne']
      linarith
    have := mul_le_mul_of_nonneg_left hle hc.le
    rwa [mul_inv_cancel_left₀ hc.ne'] at this

private lemma QStar_diff_sandwich (ctx : StarCtx) {k : ℕ} (hk : 2 < k)
    (idx : Fin k → Fin 4) (hidx : Function.Injective idx)
    (a ℓ : Fin k → ℝ) (ha : ∀ i, 0 < a i) (hℓ : ∀ i, 0 < ℓ i) {s : ℝ} (hs : 0 < s) :
    let hne : (Finset.univ : Finset (Fin k)).Nonempty := Finset.univ_nonempty_iff.mpr ⟨⟨0, by omega⟩⟩
    let rmin := Finset.univ.inf' hne ℓ
    let rmax := Finset.univ.sup' hne ℓ
    let D_a_div := (ctx.X.price (by omega : 1 < k) (fun i => ctx.ray (idx i) (a i / ℓ i))).scale
    D_a_div * (rmin * Real.log (1 + s / rmin)) ≤ QStar ctx hk idx a ℓ - QStar ctx hk idx a (fun i => ℓ i + s) ∧
    QStar ctx hk idx a ℓ - QStar ctx hk idx a (fun i => ℓ i + s) ≤ D_a_div * (rmax * Real.log (1 + s / rmax)) := by
  intro hne rmin rmax D_a_div
  have hrmin : 0 < rmin := by
    obtain ⟨i₀, _, hi₀⟩ := Finset.exists_mem_eq_inf' hne ℓ
    dsimp only [rmin]; rw [hi₀]; exact hℓ i₀
  have hrmax : 0 < rmax := lt_of_lt_of_le (hℓ ⟨0, by omega⟩) (Finset.le_sup' ℓ (Finset.mem_univ _))
  have hscale_addO : ∀ b : Fin k → ℝ, (∀ i, 0 < b i) →
      (ctx.X.price (by omega : 1 < k + 1) (Fin.snoc (fun i => ctx.ray (idx i) (b i)) ctx.O)).scale =
      (ctx.X.price (by omega : 1 < k) (fun i => ctx.ray (idx i) (b i))).scale := fun b hb =>
    scale_add_origin ctx (by omega : 1 < k) idx b (fun i => (hb i).le) ⟨0, by omega⟩ ⟨1, by omega⟩
      (fun h => by have := hidx h; simp at this) (hb _) (hb _)
  have hconst_diff : ∀ (b : Fin k → ℝ) (hb : ∀ i, 0 < b i) (r : ℝ) (hr : 0 < r),
      QStar ctx hk idx (fun i => r * b i) (fun _ => r) - QStar ctx hk idx (fun i => r * b i) (fun _ => r + s) =
      (ctx.X.price (by omega : 1 < k) (fun i => ctx.ray (idx i) (b i))).scale * (r * Real.log (1 + s / r)) := by
    intro b hb r hr
    let P_rb := ctx.X.price (by omega : 1 < k + 1) (Fin.snoc (fun i => ctx.ray (idx i) (r * b i)) ctx.O)
    have hD_rb : 0 < P_rb.scale := by
      have h1 := pb_dist_le_scale P_rb (⟨0, by omega⟩ : Fin k).castSucc (Fin.last k)
      dsimp only [P_rb] at h1; rw [ctx.X.price_edge] at h1; simp only [Fin.snoc_castSucc, Fin.snoc_last] at h1
      rw [dist_comm, ctx.hdistO _ _ (mul_pos hr (hb _)).le] at h1; linarith [mul_pos hr (hb ⟨0, by omega⟩)]
    have hsc := qProfile_scale (by omega : 0 < k) P_rb hD_rb (ℓ := fun _ => r) (fun _ => hr)
      (c := 1 + s / r) (by positivity)
    have hmul : (fun _ : Fin k => (1 + s / r) * r) = fun _ => r + s := funext fun _ => by field_simp [hr.ne']
    rw [hmul] at hsc
    have hP_scale : P_rb.scale = r * (ctx.X.price (by omega : 1 < k) (fun i => ctx.ray (idx i) (b i))).scale := by
      dsimp only [P_rb]
      rw [hscale_addO (fun i => r * b i) (fun i => mul_pos hr (hb i)),
        price_scale_homog ctx (by omega) idx b (fun i => (hb i).le) hr]
    change qProfile (by omega : 0 < k) P_rb (fun _ => r) - qProfile (by omega : 0 < k) P_rb (fun _ => r + s) = _
    rw [hsc, hP_scale]; ring
  constructor
  · -- Lower bound: contract `(a, ℓ)` to `(rmin * a / ℓ, rmin • 1)` with `λ_i = rmin / ℓ_i ≤ 1`
    have hcon := qProfile_radial_contraction_star ctx hk idx hidx a ha
      (fun i => rmin / ℓ i) (fun i => div_pos hrmin (hℓ i))
      (fun i => (div_le_one (hℓ i)).mpr (Finset.inf'_le ℓ (Finset.mem_univ i))) ℓ hℓ hs
    have h1 : (fun i => (rmin / ℓ i) * a i) = fun i => rmin * (a i / ℓ i) := funext fun i => by ring
    have h2 : (fun i => (rmin / ℓ i) * ℓ i) = fun _ => rmin := funext fun i => div_mul_cancel₀ _ (hℓ i).ne'
    have h3 : (fun i => (rmin / ℓ i) * ℓ i + s) = fun _ => rmin + s := funext fun i => by rw [div_mul_cancel₀ _ (hℓ i).ne']
    change QStar ctx hk idx (fun i => (rmin / ℓ i) * a i) (fun i => (rmin / ℓ i) * ℓ i) -
        QStar ctx hk idx (fun i => (rmin / ℓ i) * a i) (fun i => (rmin / ℓ i) * ℓ i + s) ≤ _ at hcon
    rw [h1, h2, h3, hconst_diff (fun i => a i / ℓ i) (fun i => div_pos (ha i) (hℓ i)) rmin hrmin] at hcon
    exact hcon
  · -- Upper bound: contract `(rmax * a / ℓ, rmax • 1)` to `(a, ℓ)` with `λ_i = ℓ_i / rmax ≤ 1`
    have hcon := qProfile_radial_contraction_star ctx hk idx hidx
      (fun i => rmax * (a i / ℓ i)) (fun i => mul_pos hrmax (div_pos (ha i) (hℓ i)))
      (fun i => ℓ i / rmax) (fun i => div_pos (hℓ i) hrmax)
      (fun i => (div_le_one hrmax).mpr (Finset.le_sup' ℓ (Finset.mem_univ i)))
      (fun _ => rmax) (fun _ => hrmax) hs
    have h1 : (fun i => (ℓ i / rmax) * (rmax * (a i / ℓ i))) = a := funext fun i => by field_simp [hrmax.ne', (hℓ i).ne']
    have h2 : (fun i => (ℓ i / rmax) * rmax) = ℓ := funext fun i => div_mul_cancel₀ _ hrmax.ne'
    have h3 : (fun i => (ℓ i / rmax) * rmax + s) = fun i => ℓ i + s := funext fun i => by rw [div_mul_cancel₀ _ hrmax.ne']
    change QStar ctx hk idx (fun i => (ℓ i / rmax) * (rmax * (a i / ℓ i))) (fun i => (ℓ i / rmax) * rmax) -
        QStar ctx hk idx (fun i => (ℓ i / rmax) * (rmax * (a i / ℓ i))) (fun i => (ℓ i / rmax) * rmax + s) ≤
        QStar ctx hk idx (fun i => rmax * (a i / ℓ i)) (fun _ => rmax) -
        QStar ctx hk idx (fun i => rmax * (a i / ℓ i)) (fun _ => rmax + s) at hcon
    rw [h1, h2, h3, hconst_diff (fun i => a i / ℓ i) (fun i => div_pos (ha i) (hℓ i)) rmax hrmax] at hcon
    exact hcon

private lemma QStar_hasDerivAt (ctx : StarCtx) {k : ℕ} (hk : 2 < k)
    (idx : Fin k → Fin 4) (hidx : Function.Injective idx)
    (a ℓ : Fin k → ℝ) (ha : ∀ i, 0 < a i) (hℓ : ∀ i, 0 < ℓ i) :
    HasDerivAt (fun t : ℝ => QStar ctx hk idx a (fun i => ℓ i + t))
      (-(ctx.X.price (by omega : 1 < k) (fun i => ctx.ray (idx i) (a i / ℓ i))).scale) 0 := by
  have : Nonempty (Fin k) := ⟨⟨0, by omega⟩⟩
  rw [hasDerivAt_iff_tendsto_slope_zero]
  let D0 := (ctx.X.price (by omega : 1 < k) (fun i => ctx.ray (idx i) (a i / ℓ i))).scale
  let rmin := Finset.univ.inf' Finset.univ_nonempty ℓ
  let rmax := Finset.univ.sup' Finset.univ_nonempty ℓ
  have hrmin : 0 < rmin := by
    obtain ⟨i₀, _, hi₀⟩ := Finset.exists_mem_eq_inf' Finset.univ_nonempty ℓ
    dsimp only [rmin]; rw [hi₀]; exact hℓ i₀
  have hrmax : 0 < rmax := lt_of_lt_of_le (hℓ ⟨0, by omega⟩) (Finset.le_sup' ℓ (Finset.mem_univ _))
  -- Continuity of `h ↦ D(a / (ℓ + h•1))` at `0`
  have hD_cont : Tendsto (fun h : ℝ => (ctx.X.price (by omega : 1 < k) (fun i => ctx.ray (idx i) (a i / (ℓ i + h)))).scale)
      (𝓝 0) (𝓝 D0) := by
    rw [Metric.tendsto_nhds_nhds]; intro ε hε
    let amax := Finset.univ.sup' Finset.univ_nonempty a
    have hamax : 0 < amax := lt_of_lt_of_le (ha ⟨0, by omega⟩) (Finset.le_sup' a (Finset.mem_univ _))
    let δ := min (rmin / 2) (ε * rmin ^ 2 / (4 * (k : ℝ) * amax))
    refine ⟨δ, by positivity, fun h hh => ?_⟩
    rw [Real.dist_eq, sub_zero] at hh
    have hlt1 : |h| < rmin / 2 := lt_of_lt_of_le hh (min_le_left _ _)
    have hpos : ∀ i : Fin k, 0 < ℓ i + h := fun i => by
      have hi : rmin ≤ ℓ i := Finset.inf'_le ℓ (Finset.mem_univ i)
      linarith [(abs_lt.mp hlt1).1]
    have hge : ∀ i : Fin k, rmin / 2 ≤ ℓ i + h := fun i => by
      have hi : rmin ≤ ℓ i := Finset.inf'_le ℓ (Finset.mem_univ i)
      linarith [(abs_lt.mp hlt1).1]
    have hlip := ray_scale_sub_le ctx hk idx hidx (a := fun i => a i / ℓ i)
      (b := fun i => a i / (ℓ i + h)) (fun i => div_pos (ha i) (hℓ i)) (fun i => div_pos (ha i) (hpos i))
    rw [Real.dist_eq]
    have hsum : ∑ i : Fin k, |a i / (ℓ i + h) - a i / ℓ i| < ε := by
      have hterm : ∀ i : Fin k, |a i / (ℓ i + h) - a i / ℓ i| ≤ 2 * amax * |h| / rmin ^ 2 := fun i => by
        have hi : rmin ≤ ℓ i := Finset.inf'_le ℓ (Finset.mem_univ i)
        have hai : a i ≤ amax := Finset.le_sup' a (Finset.mem_univ i)
        have hdiff : a i / (ℓ i + h) - a i / ℓ i = -(a i * h) / ((ℓ i + h) * ℓ i) := by
          field_simp [(hpos i).ne', (hℓ i).ne']; ring
        rw [hdiff, abs_div, abs_neg, abs_mul, abs_of_pos (ha i), abs_of_pos (mul_pos (hpos i) (hℓ i))]
        have hden : rmin ^ 2 / 2 ≤ (ℓ i + h) * ℓ i := by nlinarith [hge i]
        rw [div_le_div_iff₀ (mul_pos (hpos i) (hℓ i)) (sq_pos_of_pos hrmin)]
        have h1 : a i * |h| ≤ amax * |h| := mul_le_mul_of_nonneg_right hai (abs_nonneg h)
        have h2 : a i * |h| * rmin ^ 2 ≤ amax * |h| * rmin ^ 2 :=
          mul_le_mul_of_nonneg_right h1 (sq_nonneg rmin)
        have h3 : amax * |h| * rmin ^ 2 ≤ 2 * amax * |h| * ((ℓ i + h) * ℓ i) := by
          have := mul_le_mul_of_nonneg_left hden (mul_nonneg hamax.le (abs_nonneg h))
          linarith
        linarith
      calc ∑ i : Fin k, |a i / (ℓ i + h) - a i / ℓ i|
          ≤ ∑ _i : Fin k, (2 * amax * |h| / rmin ^ 2) := Finset.sum_le_sum fun i _ => hterm i
        _ = (k : ℝ) * (2 * amax * |h| / rmin ^ 2) := by simp
        _ < ε := by
            have hlt2 : |h| < ε * rmin ^ 2 / (4 * (k : ℝ) * amax) := lt_of_lt_of_le hh (min_le_right _ _)
            have hk_r : (0 : ℝ) < (k : ℝ) := by positivity
            have h1 := (lt_div_iff₀ (by positivity : (0 : ℝ) < 4 * (k : ℝ) * amax)).mp hlt2
            have h2 : (k : ℝ) * (2 * amax * |h| / rmin ^ 2) = (2 * (k : ℝ) * amax * |h|) / rmin ^ 2 := by ring
            rw [h2, div_lt_iff₀ (sq_pos_of_pos hrmin)]
            nlinarith
    exact lt_of_le_of_lt hlip hsum
  -- Elementary bound: `|r * log(1 + u / r) / u - 1| ≤ u / r` for `u > 0, r > 0`
  have hlog_quot : ∀ {r u : ℝ}, 0 < r → 0 < u →
      1 - u / r ≤ r * Real.log (1 + u / r) / u ∧ r * Real.log (1 + u / r) / u ≤ 1 := by
    intro r u hr hu
    constructor
    · have h1 := Real.log_le_sub_one_of_pos (show (0 : ℝ) < r / (r + u) by positivity)
      have h2 : Real.log (1 + u / r) = -Real.log (r / (r + u)) := by
        rw [← Real.log_inv, inv_div]; congr 1; field_simp [hr.ne']
      have h3 : 1 - r / (r + u) = u / (r + u) := by field_simp [(by linarith : r + u ≠ 0)]; ring
      have h4 : u / (r + u) ≤ Real.log (1 + u / r) := by linarith
      have h5 : r / (r + u) ≤ r * Real.log (1 + u / r) / u := by
        have := mul_le_mul_of_nonneg_left h4 hr.le
        rw [le_div_iff₀ hu]; have heq : r / (r + u) * u = r * (u / (r + u)) := by ring
        linarith
      have h6 : 1 - u / r ≤ r / (r + u) := by
        rw [le_div_iff₀ (by linarith : 0 < r + u)]
        have : (1 - u / r) * (r + u) = r - u ^ 2 / r := by field_simp [hr.ne']; ring
        have : 0 ≤ u ^ 2 / r := by positivity
        linarith
      linarith
    · have h1 := Real.log_le_sub_one_of_pos (show (0 : ℝ) < 1 + u / r by positivity)
      rw [div_le_one hu]
      have h2 : r * (u / r) = u := by field_simp [hr.ne']
      nlinarith
  -- ε-δ verification of slope convergence to `-D0` from both right (`h > 0`) and left (`h < 0`)
  rw [Metric.tendsto_nhdsWithin_nhds]
  intro ε hε
  rw [Metric.tendsto_nhds_nhds] at hD_cont
  obtain ⟨δD, hδD, hδD_prop⟩ := hD_cont (ε / 4) (by positivity)
  have hD0_nn : 0 ≤ D0 := pb_scale_nonneg _
  let δ := min (min (rmin / 2) δD) (ε * rmin / (8 * (D0 + ε / 4 + 1)))
  refine ⟨δ, by positivity, fun h hne hh => ?_⟩
  rw [Real.dist_eq, sub_zero] at hh
  have hh_half : |h| < rmin / 2 := lt_of_lt_of_le hh (le_trans (min_le_left _ _) (min_le_left _ _))
  have hh_D : |h| < δD := lt_of_lt_of_le hh (le_trans (min_le_left _ _) (min_le_right _ _))
  have hh_eps : |h| < ε * rmin / (8 * (D0 + ε / 4 + 1)) := lt_of_lt_of_le hh (min_le_right _ _)
  have h0_eq : (fun i => ℓ i + (0 : ℝ)) = ℓ := funext fun i => add_zero _
  rw [Real.dist_eq, smul_eq_mul, h0_eq]
  simp only [zero_add]
  rcases lt_or_gt_of_ne hne with hneg | hpos
  · -- Left side (`h < 0`): apply `QStar_diff_sandwich` at `ℓ' = ℓ + h•1` with `s = -h > 0`
    let ℓ' : Fin k → ℝ := fun i => ℓ i + h
    have hℓ' : ∀ i, 0 < ℓ' i := fun i => by
      have hi : rmin ≤ ℓ i := Finset.inf'_le ℓ (Finset.mem_univ i)
      dsimp only [ℓ']; linarith [(abs_lt.mp hh_half).1]
    have hsand := QStar_diff_sandwich ctx hk idx hidx a ℓ' ha hℓ' (neg_pos.mpr hneg)
    have hℓ'_add : (fun i => ℓ' i + (-h)) = ℓ := funext fun i => by dsimp only [ℓ']; ring
    rw [hℓ'_add] at hsand
    let rmin' := Finset.univ.inf' Finset.univ_nonempty ℓ'
    let rmax' := Finset.univ.sup' Finset.univ_nonempty ℓ'
    let Dh := (ctx.X.price (by omega : 1 < k) (fun i => ctx.ray (idx i) (a i / ℓ' i))).scale
    have hrmin'_ge : rmin / 2 ≤ rmin' := by
      obtain ⟨i₀, _, hi₀⟩ := Finset.exists_mem_eq_inf' Finset.univ_nonempty ℓ'
      dsimp only [rmin']; rw [hi₀]; dsimp only [ℓ']; have := Finset.inf'_le ℓ (Finset.mem_univ i₀); linarith [(abs_lt.mp hh_half).1]
    have hrmin'_pos : 0 < rmin' := by linarith
    have hrmax'_ge : rmin / 2 ≤ rmax' := hrmin'_ge.trans (Finset.inf'_le ℓ' (Finset.mem_univ ⟨0, by omega⟩) |>.trans (Finset.le_sup' ℓ' (Finset.mem_univ _)))
    have hDh_close : |Dh - D0| < ε / 4 := by
      have := hδD_prop (by rw [Real.dist_eq, sub_zero]; exact hh_D)
      rwa [Real.dist_eq] at this
    have hDh_nn : 0 ≤ Dh := pb_scale_nonneg _
    have hDh_le : Dh ≤ D0 + ε / 4 := by linarith [(abs_lt.mp hDh_close).2]
    have hq_min := hlog_quot hrmin'_pos (neg_pos.mpr hneg)
    have hq_max := hlog_quot (by linarith : 0 < rmax') (neg_pos.mpr hneg)
    have hslope : h⁻¹ * (QStar ctx hk idx a ℓ' - QStar ctx hk idx a ℓ) =
        -((QStar ctx hk idx a ℓ' - QStar ctx hk idx a ℓ) / (-h)) := by
      field_simp [hneg.ne']
    rw [hslope]
    have hneg_h : -h = |h| := (abs_of_neg hneg).symm
    have hdiv_lo : Dh * (1 - (-h) / rmin') ≤ (QStar ctx hk idx a ℓ' - QStar ctx hk idx a ℓ) / (-h) := by
      have h1 := div_le_div_of_nonneg_right hsand.1 (neg_pos.mpr hneg).le
      rw [mul_div_assoc] at h1
      exact (mul_le_mul_of_nonneg_left hq_min.1 hDh_nn).trans h1
    have hdiv_hi : (QStar ctx hk idx a ℓ' - QStar ctx hk idx a ℓ) / (-h) ≤ Dh := by
      have h1 := div_le_div_of_nonneg_right hsand.2 (neg_pos.mpr hneg).le
      rw [mul_div_assoc] at h1
      exact h1.trans (by nlinarith [hq_max.2])
    have herr : Dh * ((-h) / rmin') < ε / 2 := by
      have h1 : (-h) / rmin' ≤ 2 * |h| / rmin := by
        rw [hneg_h, div_le_div_iff₀ hrmin'_pos hrmin]; nlinarith
      have h2 : (D0 + ε / 4 + 1) * (2 * |h| / rmin) < ε / 4 := by
        have := (lt_div_iff₀ (by positivity : (0 : ℝ) < 8 * (D0 + ε / 4 + 1))).mp hh_eps
        have heq : (D0 + ε / 4 + 1) * (2 * |h| / rmin) = (2 * (D0 + ε / 4 + 1) * |h|) / rmin := by ring
        rw [heq, div_lt_iff₀ hrmin]; nlinarith
      have h3 : Dh * ((-h) / rmin') ≤ (D0 + ε / 4 + 1) * (2 * |h| / rmin) :=
        mul_le_mul (by linarith) h1 (div_nonneg (neg_pos.mpr hneg).le hrmin'_pos.le) (by positivity)
      linarith
    rw [abs_lt]; constructor <;> linarith [(abs_lt.mp hDh_close).1, (abs_lt.mp hDh_close).2]
  · -- Right side (`h > 0`): apply `QStar_diff_sandwich` directly at `ℓ` with `s = h > 0`
    have hsand := QStar_diff_sandwich ctx hk idx hidx a ℓ ha hℓ hpos
    have hq_min := hlog_quot hrmin hpos
    have hq_max := hlog_quot hrmax hpos
    have hslope : h⁻¹ * (QStar ctx hk idx a (fun i => ℓ i + h) - QStar ctx hk idx a ℓ) =
        -((QStar ctx hk idx a ℓ - QStar ctx hk idx a (fun i => ℓ i + h)) / h) := by
      field_simp [hpos.ne']; ring
    rw [hslope]
    have hdiv_lo : D0 * (1 - h / rmin) ≤ (QStar ctx hk idx a ℓ - QStar ctx hk idx a (fun i => ℓ i + h)) / h := by
      have h1 := div_le_div_of_nonneg_right hsand.1 hpos.le
      rw [mul_div_assoc] at h1
      exact (mul_le_mul_of_nonneg_left hq_min.1 hD0_nn).trans h1
    have hdiv_hi : (QStar ctx hk idx a ℓ - QStar ctx hk idx a (fun i => ℓ i + h)) / h ≤ D0 := by
      have h1 := div_le_div_of_nonneg_right hsand.2 hpos.le
      rw [mul_div_assoc] at h1
      exact h1.trans (by nlinarith [hq_max.2])
    have herr : D0 * (h / rmin) < ε := by
      have habs : h = |h| := (abs_of_pos hpos).symm
      have h1 := (lt_div_iff₀ (by positivity : (0 : ℝ) < 8 * (D0 + ε / 4 + 1))).mp hh_eps
      have heq : D0 * (h / rmin) = (D0 * |h|) / rmin := by rw [← habs]; ring
      rw [heq, div_lt_iff₀ hrmin]; nlinarith [abs_nonneg h]
    rw [abs_lt]; constructor <;> linarith


end SimpleOmega94.FourStarRadialContraction

theorem solution
    (F : Type) [Field F] [Infinite F]
    (X : SimpleOmega94.SpectralSpace F)
    (hCoupled : ∀ {d m : ℕ} (hd : 1 < d) (_hm : 1 < m) (x : Fin d → X.carrier)
        (a b z : Fin m → Fin d) (t : Fin m → ℝ),
      (∀ r, 0 ≤ t r ∧ t r ≤ 1) →
      (∀ r, dist (x (a r)) (x (z r)) = t r * dist (x (a r)) (x (b r)) ∧
            dist (x (z r)) (x (b r)) = (1 - t r) * dist (x (a r)) (x (b r))) →
      ∀ (μ : (Fin m → Bool) → ℝ),
        (∀ v, 0 ≤ μ v) → (∑ v, μ v = 1) →
        (∀ r, (∑ v ∈ Finset.univ.filter (fun v : Fin m → Bool => v r = true), μ v) = t r) →
        ∀ (T : MME.TensorObj F m), T.t ≠ 0 →
          (X.price hd x).eval (SimpleOmega94.relabelObj F z T) ≤
            ∑ v : Fin m → Bool, μ v *
              (X.price hd x).eval (SimpleOmega94.relabelObj F (fun r => if v r then b r else a r) T))
    (O : X.carrier) (ray : Fin 4 → ℝ → X.carrier)
    (hray0 : ∀ i : Fin 4, ray i 0 = O)
    (hdistO : ∀ (i : Fin 4) (r : ℝ), 0 ≤ r → dist O (ray i r) = r)
    (hdist_ne : ∀ (i j : Fin 4) (a b : ℝ), i ≠ j → 0 ≤ a → 0 ≤ b →
      dist (ray i a) (ray j b) = a + b)
    (hdist_eq : ∀ (i : Fin 4) (a b : ℝ), 0 ≤ a → 0 ≤ b →
      dist (ray i a) (ray i b) = |a - b|)
    (hHomog : ∀ {d : ℕ} (hd : 1 < d) (idx : Fin d → Fin 4) (r : Fin d → ℝ),
      (∀ s, 0 ≤ r s) → ∀ lam : ℝ, 0 < lam → ∀ T : MME.TensorObj F d, T.t ≠ 0 →
        (X.price hd (fun s => ray (idx s) (lam * r s))).eval T =
          lam * (X.price hd (fun s => ray (idx s) (r s))).eval T)
    (hSymm : ∀ {d : ℕ} (hd : 1 < d) (σ : Equiv.Perm (Fin 4))
      (idx : Fin d → Fin 4) (r : Fin d → ℝ),
      (∀ s, 0 ≤ r s) → ∀ T : MME.TensorObj F d, T.t ≠ 0 →
        (X.price hd (fun s => ray (σ (idx s)) (r s))).eval T =
          (X.price hd (fun s => ray (idx s) (r s))).eval T)
    (k : ℕ) (hk : 2 < k) (idx : Fin k → Fin 4) (hidx : Function.Injective idx)
    (a ℓ : Fin k → ℝ) (ha : ∀ i, 0 < a i) (hℓ : ∀ i, 0 < ℓ i) :
    let P_A : SimpleOmega94.Price F (k + 1) (by omega) :=
      X.price (by omega : 1 < k + 1) (Fin.snoc (fun i => ray (idx i) (a i)) O)
    let polyProf : (Fin (k + 1) → ℝ) → ℝ := fun t =>
      sSup { r : ℝ | ∃ N : ℕ, 0 < N ∧ (∀ j : Fin (k + 1), j ≠ Fin.last k → 1 ≤ ⌊(N : ℝ) * t j⌋₊) ∧
        r = P_A.eval (SimpleOmega94.polyMulKObj F (Fin.last k) (fun j => ⌊(N : ℝ) * t j⌋₊)) - P_A.scale * Real.log (N : ℝ) }
    let Q_A : (Fin k → ℝ) → ℝ := fun ℓ' =>
      P_A.scale + sSup { y : ℝ | ∃ t : Fin (k + 1) → ℝ, (∀ j, 0 < t j) ∧
        y = polyProf t - ∑ i : Fin k, ℓ' i * t i.castSucc }
    HasDerivAt (fun t : ℝ => Q_A (fun i => ℓ i + t))
      (-(X.price (by omega : 1 < k) (fun i => ray (idx i) (a i / ℓ i))).scale) 0 :=
  SimpleOmega94.FourStarRadialContraction.QStar_hasDerivAt
    { F := F
      X := X
      hCoupled := hCoupled
      O := O
      ray := ray
      hray0 := hray0
      hdistO := hdistO
      hdist_ne := hdist_ne
      hdist_eq := hdist_eq
      hHomog := hHomog
      hSymm := hSymm }
    hk idx hidx a ℓ ha hℓ
