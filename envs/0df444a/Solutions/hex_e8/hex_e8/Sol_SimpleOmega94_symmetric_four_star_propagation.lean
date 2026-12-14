-- Prove2me | solution 1 for SimpleOmega94.symmetric_four_star_propagation
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-12-14T16:25:22.486352+00:00
-- url     : https://prove2.me/submissions/77504285-5f23-46f9-8e62-76c23becb829

import Definitions.hex_68.hex_eb.Def_SimpleOmega94_SpectralSpace
import Definitions.hex_f6.hex_7f.Def_mme_omega
import Theorems.hex_72.hex_84.Thm_SimpleOmega94_price_basics
import Theorems.hex_b5.hex_01.Thm_SimpleOmega94_kstar_upper_and_rigidity
import Theorems.hex_7f.hex_73.Thm_SimpleOmega94_four_star_diag_concavity
import Theorems.hex_d0.hex_1b.Thm_SimpleOmega94_four_star_radial_contraction
import Theorems.hex_14.hex_fd.Thm_SimpleOmega94_four_star_singular_integral
import Mathlib.Analysis.Convex.Function
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.Data.Fin.VecNotation
import Mathlib.GroupTheory.Perm.Basic

set_option autoImplicit false

open Filter Topology BigOperators PiTensorProduct TensorProduct
open scoped Classical

noncomputable section

namespace SimpleOmega94.FourStarProp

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
  hTight : (X.price (by omega : 1 < 4) (fun i : Fin 4 => ray i 1)).scale ≤ 3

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

private lemma D4_homog (ctx : StarCtx) (a : Fin 4 → ℝ) (ha : ∀ i, 0 ≤ a i) {lam : ℝ} (hlam : 0 < lam) :
    D4 ctx (fun i => lam * a i) = lam * D4 ctx a :=
  price_scale_homog ctx (by omega) id a ha hlam

private lemma D3_homog (ctx : StarCtx) (a : Fin 3 → ℝ) (ha : ∀ i, 0 ≤ a i) {lam : ℝ} (hlam : 0 < lam) :
    D3 ctx (fun i => lam * a i) = lam * D3 ctx a :=
  price_scale_homog ctx (by omega) Fin.castSucc a ha hlam

private lemma D4_perm (ctx : StarCtx) (σ : Equiv.Perm (Fin 4)) (a : Fin 4 → ℝ) (ha : ∀ i, 0 ≤ a i) :
    D4 ctx (a ∘ σ) = D4 ctx a := by
  have h1 : (fun i : Fin 4 => ctx.ray i (a (σ i))) =
      (fun i : Fin 4 => ctx.ray (σ.symm (σ i)) (a (σ i))) := by
    funext i; simp
  have h2 : (fun i : Fin 4 => ctx.ray (σ.symm (σ i)) (a (σ i))) =
      (fun j : Fin 4 => ctx.ray (σ.symm j) (a j)) ∘ σ := rfl
  have hle : ∀ (τ : Equiv.Perm (Fin 4)) (b : Fin 4 → ℝ), (∀ i, 0 ≤ b i) →
      D4 ctx (b ∘ τ) ≤ D4 ctx b := by
    intro τ b hb
    unfold D4 starPrice4
    have heq : (fun i : Fin 4 => ctx.ray i ((b ∘ τ) i)) =
        (fun j : Fin 4 => ctx.ray (τ.symm j) (b j)) ∘ τ := by funext i; simp
    rw [heq]
    calc (ctx.X.price (by omega : 1 < 4) ((fun j => ctx.ray (τ.symm j) (b j)) ∘ τ)).scale
        ≤ (ctx.X.price (by omega : 1 < 4) (fun j => ctx.ray (τ.symm j) (b j))).scale :=
          price_scale_le_of_comp ctx.X (by omega) (by omega) τ _
      _ = (ctx.X.price (by omega : 1 < 4) (fun j => ctx.ray j (b j))).scale :=
          price_scale_symm ctx (by omega) τ.symm id b hb
  refine le_antisymm (hle σ a ha) ?_
  have hback := hle σ.symm (a ∘ σ) (fun i => ha (σ i))
  simpa [Function.comp_def] using hback

private lemma D3_perm (ctx : StarCtx) (σ : Equiv.Perm (Fin 3)) (a : Fin 3 → ℝ) (ha : ∀ i, 0 ≤ a i) :
    D3 ctx (a ∘ σ) = D3 ctx a := by
  let extPerm (τ : Equiv.Perm (Fin 3)) : Equiv.Perm (Fin 4) :=
    { toFun := Fin.lastCases (Fin.last 3) (fun i => (τ i).castSucc)
      invFun := Fin.lastCases (Fin.last 3) (fun i => (τ.symm i).castSucc)
      left_inv := Fin.lastCases (by dsimp only; rw [Fin.lastCases_last, Fin.lastCases_last])
        (fun i => by simp)
      right_inv := Fin.lastCases (by dsimp only; rw [Fin.lastCases_last, Fin.lastCases_last])
        (fun i => by simp) }
  have hle : ∀ (τ : Equiv.Perm (Fin 3)) (b : Fin 3 → ℝ), (∀ i, 0 ≤ b i) →
      D3 ctx (b ∘ τ) ≤ D3 ctx b := by
    intro τ b hb
    unfold D3 starPrice3
    have heq : (fun i : Fin 3 => ctx.ray i.castSucc ((b ∘ τ) i)) =
        (fun j : Fin 3 => ctx.ray ((extPerm τ).symm j.castSucc) (b j)) ∘ τ := by
      funext i; simp [extPerm]
    rw [heq]
    calc (ctx.X.price (by omega : 1 < 3) ((fun j : Fin 3 => ctx.ray ((extPerm τ).symm j.castSucc) (b j)) ∘ τ)).scale
        ≤ (ctx.X.price (by omega : 1 < 3) (fun j : Fin 3 => ctx.ray ((extPerm τ).symm j.castSucc) (b j))).scale :=
          price_scale_le_of_comp ctx.X (by omega) (by omega) τ _
      _ = (ctx.X.price (by omega : 1 < 3) (fun j : Fin 3 => ctx.ray j.castSucc (b j))).scale :=
          price_scale_symm ctx (by omega) (extPerm τ).symm Fin.castSucc b hb
  refine le_antisymm (hle σ a ha) ?_
  have hback := hle σ.symm (a ∘ σ) (fun i => ha (σ i))
  simpa [Function.comp_def] using hback

private lemma D3_le_D4 (ctx : StarCtx) (a : Fin 4 → ℝ) :
    D3 ctx (fun i => a i.castSucc) ≤ D4 ctx a :=
  price_scale_le_of_comp ctx.X (by omega) (by omega) Fin.castSucc (fun i => ctx.ray i (a i))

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

private lemma D4_convex (ctx : StarCtx) (a b : Fin 4 → ℝ) (ha : ∀ i, 0 ≤ a i) (hb : ∀ i, 0 ≤ b i)
    {lam : ℝ} (h0 : 0 ≤ lam) (h1 : lam ≤ 1) :
    D4 ctx (fun i => (1 - lam) * a i + lam * b i) ≤ (1 - lam) * D4 ctx a + lam * D4 ctx b :=
  ray_scale_convex ctx (by omega) id a b ha hb h0 h1

private lemma D3_convex (ctx : StarCtx) (a b : Fin 3 → ℝ) (ha : ∀ i, 0 ≤ a i) (hb : ∀ i, 0 ≤ b i)
    {lam : ℝ} (h0 : 0 ≤ lam) (h1 : lam ≤ 1) :
    D3 ctx (fun i => (1 - lam) * a i + lam * b i) ≤ (1 - lam) * D3 ctx a + lam * D3 ctx b :=
  ray_scale_convex ctx (by omega) Fin.castSucc a b ha hb h0 h1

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

private lemma D4_mono (ctx : StarCtx) {a b : Fin 4 → ℝ} (ha : ∀ i, 0 < a i) (hab : ∀ i, a i ≤ b i) :
    D4 ctx a ≤ D4 ctx b :=
  ray_scale_mono ctx (by omega) id Function.injective_id ha hab

private lemma D3_mono (ctx : StarCtx) {a b : Fin 3 → ℝ} (ha : ∀ i, 0 < a i) (hab : ∀ i, a i ≤ b i) :
    D3 ctx a ≤ D3 ctx b :=
  ray_scale_mono ctx (by omega) Fin.castSucc (Fin.castSucc_injective 3) ha hab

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

private lemma D4_continuousOn (ctx : StarCtx) :
    ContinuousOn (D4 ctx) { a : Fin 4 → ℝ | ∀ i, 0 < a i } := by
  rw [Metric.continuousOn_iff]
  intro a ha ε hε
  refine ⟨ε / 4, by positivity, fun b hb hdist => ?_⟩
  rw [Real.dist_eq]
  have hlip := ray_scale_sub_le ctx (by omega) id Function.injective_id ha hb
  have hsum : ∑ i : Fin 4, |b i - a i| < ε := by
    calc ∑ i : Fin 4, |b i - a i|
        ≤ ∑ _i : Fin 4, dist b a := Finset.sum_le_sum fun i _ => by
          rw [← Real.dist_eq]; exact dist_le_pi_dist b a i
      _ = 4 * dist b a := by simp
      _ < ε := by linarith
  exact lt_of_le_of_lt hlip hsum

private lemma D3_continuousOn (ctx : StarCtx) :
    ContinuousOn (D3 ctx) { a : Fin 3 → ℝ | ∀ i, 0 < a i } := by
  rw [Metric.continuousOn_iff]
  intro a ha ε hε
  refine ⟨ε / 3, by positivity, fun b hb hdist => ?_⟩
  rw [Real.dist_eq]
  have hlip := ray_scale_sub_le ctx (by omega) Fin.castSucc (Fin.castSucc_injective 3) ha hb
  have hsum : ∑ i : Fin 3, |b i - a i| < ε := by
    calc ∑ i : Fin 3, |b i - a i|
        ≤ ∑ _i : Fin 3, dist b a := Finset.sum_le_sum fun i _ => by
          rw [← Real.dist_eq]; exact dist_le_pi_dist b a i
      _ = 3 * dist b a := by simp
      _ < ε := by linarith
  exact lt_of_le_of_lt hlip hsum

private lemma starPrice4_some (ctx : StarCtx) {a : Fin 4 → ℝ} (ha : ∀ i, 0 < a i) :
    ∃ H : ScalePrice ctx.F 4 (by omega),
      starPrice4 ctx a = some H ∧ H.scale = D4 ctx a ∧
      ∀ i j : Fin 4, i ≠ j → Price.dist (some H) i j = a i + a j := by
  have hdist : ∀ i j : Fin 4, i ≠ j → (starPrice4 ctx a).dist i j = a i + a j := fun i j hij => by
    unfold starPrice4; rw [ctx.X.price_edge]
    exact ctx.hdist_ne i j (a i) (a j) hij (ha i).le (ha j).le
  have hpos : 0 < (starPrice4 ctx a).scale := by
    have h1 := pb_dist_le_scale (starPrice4 ctx a) 0 1
    rw [hdist 0 1 (by decide)] at h1; linarith [ha 0, ha 1]
  cases hP : starPrice4 ctx a with
  | none => rw [hP] at hpos; simp [Price.scale] at hpos
  | some H =>
    refine ⟨H, rfl, ?_, fun i j hij => by rw [← hP]; exact hdist i j hij⟩
    unfold D4; rw [hP]; rfl

private lemma starPrice3_some (ctx : StarCtx) {a : Fin 3 → ℝ} (ha : ∀ i, 0 < a i) :
    ∃ H : ScalePrice ctx.F 3 (by omega),
      starPrice3 ctx a = some H ∧ H.scale = D3 ctx a ∧
      ∀ i j : Fin 3, i ≠ j → Price.dist (some H) i j = a i + a j := by
  have hdist : ∀ i j : Fin 3, i ≠ j → (starPrice3 ctx a).dist i j = a i + a j := fun i j hij => by
    unfold starPrice3; rw [ctx.X.price_edge]
    exact ctx.hdist_ne i.castSucc j.castSucc (a i) (a j)
      (fun h => hij (Fin.castSucc_injective 3 h)) (ha i).le (ha j).le
  have hpos : 0 < (starPrice3 ctx a).scale := by
    have h1 := pb_dist_le_scale (starPrice3 ctx a) 0 1
    rw [hdist 0 1 (by decide)] at h1; linarith [ha 0, ha 1]
  cases hP : starPrice3 ctx a with
  | none => rw [hP] at hpos; simp [Price.scale] at hpos
  | some H =>
    refine ⟨H, rfl, ?_, fun i j hij => by rw [← hP]; exact hdist i j hij⟩
    unfold D3; rw [hP]; rfl


/-! ## Section 4: Lemma 4.4(2) — `GStar`, ray integral, and boundary limits `Λ_S(a)` -/

private def Hk {k : ℕ} (a : Fin k → ℝ) : ℝ :=
  (∑ i : Fin k, (a i)⁻¹)⁻¹

private def DkStar {k : ℕ} (a : Fin k → ℝ) : ℝ :=
  (∑ i : Fin k, a i) - ((k : ℝ) - 2) ^ 2 * Hk a

private def uStar {k : ℕ} (a : Fin k → ℝ) (i : Fin k) : ℝ :=
  1 - ((k : ℝ) - 2) * Hk a / a i

private def ΔStar (ctx : StarCtx) {k : ℕ} (hk : 2 < k) (idx : Fin k → Fin 4)
    (a : Fin k → ℝ) : ℝ :=
  (ctx.X.price (by omega : 1 < k) (fun i => ctx.ray (idx i) (a i))).scale - DkStar a

private def ΘStar (ctx : StarCtx) {k : ℕ} (hk : 2 < k) (idx : Fin k → Fin 4)
    (w : Fin k → ℝ) : ℝ :=
  ΔStar ctx hk idx (fun i => (w i)⁻¹)


private lemma Hk_pos {k : ℕ} (hk : 0 < k) {a : Fin k → ℝ} (ha : ∀ i, 0 < a i) :
    0 < Hk a := by
  have : Nonempty (Fin k) := ⟨⟨0, hk⟩⟩
  exact inv_pos.mpr (Finset.sum_pos (fun i _ => inv_pos.mpr (ha i)) Finset.univ_nonempty)

private lemma Hk_inv_vec {k : ℕ} (w : Fin k → ℝ) :
    Hk (fun i => (w i)⁻¹) = (∑ i : Fin k, w i)⁻¹ := by
  unfold Hk; congr 1; exact Finset.sum_congr rfl fun i _ => inv_inv (w i)

private lemma Hk_scale {k : ℕ} (a : Fin k → ℝ) {c : ℝ} (_hc : 0 < c) :
    Hk (fun i => c * a i) = c * Hk a := by
  unfold Hk
  have hsum : ∑ i : Fin k, (c * a i)⁻¹ = c⁻¹ * ∑ i : Fin k, (a i)⁻¹ := by
    rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun i _ => mul_inv c (a i)
  rw [hsum, mul_inv, inv_inv]

private lemma DkStar_scale {k : ℕ} (a : Fin k → ℝ) {c : ℝ} (hc : 0 < c) :
    DkStar (fun i => c * a i) = c * DkStar a := by
  unfold DkStar
  rw [← Finset.mul_sum, Hk_scale a hc]; ring

private lemma ΔStar_scale (ctx : StarCtx) {k : ℕ} (hk : 2 < k) (idx : Fin k → Fin 4)
    (a : Fin k → ℝ) (ha : ∀ i, 0 < a i) {c : ℝ} (hc : 0 < c) :
    ΔStar ctx hk idx (fun i => c * a i) = c * ΔStar ctx hk idx a := by
  unfold ΔStar
  rw [price_scale_homog ctx (by omega) idx a (fun i => (ha i).le) hc, DkStar_scale a hc]; ring

private lemma ΘStar_scale (ctx : StarCtx) {k : ℕ} (hk : 2 < k) (idx : Fin k → Fin 4)
    (w : Fin k → ℝ) (hw : ∀ i, 0 < w i) {c : ℝ} (hc : 0 < c) :
    ΘStar ctx hk idx (fun i => c * w i) = c⁻¹ * ΘStar ctx hk idx w := by
  unfold ΘStar
  have h1 : (fun i : Fin k => (c * w i)⁻¹) = fun i => c⁻¹ * (w i)⁻¹ :=
    funext fun i => mul_inv c (w i)
  rw [h1]
  exact ΔStar_scale ctx hk idx (fun i => (w i)⁻¹) (fun i => inv_pos.mpr (hw i)) (inv_pos.mpr hc)

private lemma bS_eq_sum_au {k : ℕ} (hk : 2 < k) {a : Fin k → ℝ} (ha : ∀ i, 0 < a i)
    {p q : Fin k} (hpq : p ≠ q) :
    ∑ j ∈ (Finset.univ.erase p).erase q, a j * uStar a j = DkStar a - (a p + a q) := by
  let S := (Finset.univ.erase p).erase q
  have hcard : (S.card : ℝ) = (k : ℝ) - 2 := by
    have hq_mem : q ∈ Finset.univ.erase p := Finset.mem_erase.mpr ⟨hpq.symm, Finset.mem_univ q⟩
    have hc : S.card = k - 2 := by
      dsimp only [S]
      rw [Finset.card_erase_of_mem hq_mem, Finset.card_erase_of_mem (Finset.mem_univ p), Finset.card_univ, Fintype.card_fin]
      omega
    rw [hc, Nat.cast_sub (by omega)]; norm_num
  have hterm : ∀ j ∈ S, a j * uStar a j = a j - ((k : ℝ) - 2) * Hk a := fun j _ => by
    unfold uStar; field_simp [(ha j).ne']
  have hsum_a : ∑ j ∈ S, a j = (∑ i : Fin k, a i) - (a p + a q) := by
    have hq_mem : q ∈ Finset.univ.erase p := Finset.mem_erase.mpr ⟨hpq.symm, Finset.mem_univ q⟩
    have h1 := Finset.add_sum_erase (Finset.univ.erase p) a hq_mem
    have h2 := Finset.add_sum_erase Finset.univ a (Finset.mem_univ p)
    dsimp only [S]; linarith
  rw [Finset.sum_congr rfl hterm, Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul, hcard, hsum_a]
  unfold DkStar; ring

private lemma uStar_three_pos {a : Fin 3 → ℝ} (ha : ∀ i, 0 < a i) (i : Fin 3) :
    0 < uStar a i := by
  unfold uStar Hk
  have hsum_pos : 0 < ∑ j : Fin 3, (a j)⁻¹ :=
    Finset.sum_pos (fun j _ => inv_pos.mpr (ha j)) Finset.univ_nonempty
  have hlt : (a i)⁻¹ < ∑ j : Fin 3, (a j)⁻¹ := by
    rw [← Finset.add_sum_erase Finset.univ (fun j => (a j)⁻¹) (Finset.mem_univ i)]
    have hne : (Finset.univ.erase i).Nonempty := Finset.card_pos.mp (by simp)
    linarith [Finset.sum_pos (fun j _ => inv_pos.mpr (ha j)) hne]
  have hdiv : ((∑ j : Fin 3, (a j)⁻¹)⁻¹) / a i < 1 := by
    rw [div_lt_one (ha i)]
    calc (∑ j : Fin 3, (a j)⁻¹)⁻¹ < ((a i)⁻¹)⁻¹ := inv_strictAnti₀ (inv_pos.mpr (ha i)) hlt
      _ = a i := inv_inv (a i)
  have h3 : ((3 : ℕ) : ℝ) - 2 = 1 := by norm_num
  rw [h3, one_mul]; linarith

private lemma Hk_four_symm {b : ℝ} (hb : 0 < b) :
    Hk (![1, 1, b, b] : Fin 4 → ℝ) = b / (2 * (1 + b)) := by
  unfold Hk
  rw [Fin.sum_univ_four]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
  have h1b : (1 : ℝ) + b ≠ 0 := by linarith
  field_simp [hb.ne', h1b]; ring

private lemma DkStar_four_symm {b : ℝ} (hb : 0 < b) :
    DkStar (![1, 1, b, b] : Fin 4 → ℝ) = 2 + 2 * b ^ 2 / (1 + b) := by
  unfold DkStar
  rw [Hk_four_symm hb, Fin.sum_univ_four]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
  have h1b : (1 : ℝ) + b ≠ 0 := by linarith
  field_simp [h1b]; ring

private lemma uStar_four_symm {b : ℝ} (hb : 0 < b) :
    uStar (![1, 1, b, b] : Fin 4 → ℝ) = ![1 / (1 + b), 1 / (1 + b), b / (1 + b), b / (1 + b)] := by
  funext j; unfold uStar; rw [Hk_four_symm hb]
  have h1b : (1 : ℝ) + b ≠ 0 := by linarith
  fin_cases j <;> simp <;> (field_simp [hb.ne', h1b]; ring)

private lemma Hk_three_symm {b : ℝ} (hb : 0 < b) :
    Hk (![1, 1, b] : Fin 3 → ℝ) = b / (1 + 2 * b) := by
  unfold Hk
  rw [Fin.sum_univ_three]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
  have h12b : (1 : ℝ) + 2 * b ≠ 0 := by linarith
  field_simp [hb.ne', h12b]; ring

private lemma DkStar_three_symm {b : ℝ} (hb : 0 < b) :
    DkStar (![1, 1, b] : Fin 3 → ℝ) = 2 + 2 * b ^ 2 / (1 + 2 * b) := by
  unfold DkStar
  rw [Hk_three_symm hb, Fin.sum_univ_three]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
  have h12b : (1 : ℝ) + 2 * b ≠ 0 := by linarith
  field_simp [h12b]; ring

private lemma uStar_three_symm {b : ℝ} (hb : 0 < b) :
    uStar (![1, 1, b] : Fin 3 → ℝ) = ![(1 + b) / (1 + 2 * b), (1 + b) / (1 + 2 * b), 2 * b / (1 + 2 * b)] := by
  funext j; unfold uStar; rw [Hk_three_symm hb]
  have h12b : (1 : ℝ) + 2 * b ≠ 0 := by linarith
  fin_cases j <;> simp <;> (field_simp [hb.ne', h12b]; ring)


private lemma ray_scale_continuousOn (ctx : StarCtx) {k : ℕ} (hk : 2 < k)
    (idx : Fin k → Fin 4) (hidx : Function.Injective idx) :
    ContinuousOn (fun a : Fin k → ℝ => (ctx.X.price (by omega : 1 < k) (fun i => ctx.ray (idx i) (a i))).scale)
      { a : Fin k → ℝ | ∀ i, 0 < a i } := by
  rw [Metric.continuousOn_iff]
  intro a ha ε hε
  refine ⟨ε / ((k : ℝ) + 1), by positivity, fun b hb hdist => ?_⟩
  rw [Real.dist_eq]
  have hsub := ray_scale_sub_le ctx hk idx hidx ha hb
  have hcoord : ∀ i : Fin k, |b i - a i| < ε / ((k : ℝ) + 1) := fun i => by
    have hi := dist_le_pi_dist b a i
    rw [Real.dist_eq] at hi; exact lt_of_le_of_lt hi hdist
  have hsum : ∑ i : Fin k, |b i - a i| < ε := by
    calc ∑ i : Fin k, |b i - a i|
        ≤ ∑ _i : Fin k, (ε / ((k : ℝ) + 1)) := Finset.sum_le_sum fun i _ => (hcoord i).le
      _ = (k : ℝ) * (ε / ((k : ℝ) + 1)) := by simp
      _ < ε := by
          have hk1 : (0 : ℝ) < (k : ℝ) + 1 := by positivity
          have : (k : ℝ) * (ε / ((k : ℝ) + 1)) = ((k : ℝ) * ε) / ((k : ℝ) + 1) := by ring
          rw [this, div_lt_iff₀ hk1]; nlinarith
  exact lt_of_le_of_lt hsub hsum


private lemma ΘStar_continuousOn (ctx : StarCtx) {k : ℕ} (hk : 2 < k)
    (idx : Fin k → Fin 4) (hidx : Function.Injective idx) :
    ContinuousOn (ΘStar ctx hk idx) { w : Fin k → ℝ | ∀ i, 0 < w i } := by
  have : Nonempty (Fin k) := ⟨⟨0, by omega⟩⟩
  unfold ΘStar ΔStar DkStar
  have hinv_cont : ContinuousOn (fun w : Fin k → ℝ => fun i => (w i)⁻¹) { w : Fin k → ℝ | ∀ i, 0 < w i } :=
    continuousOn_pi.mpr fun i => (continuous_apply i).continuousOn.inv₀ fun w hw => (hw i).ne'
  have hD : ContinuousOn (fun w : Fin k → ℝ =>
      (ctx.X.price (by omega : 1 < k) (fun i => ctx.ray (idx i) (w i)⁻¹)).scale)
      { w : Fin k → ℝ | ∀ i, 0 < w i } :=
    (ray_scale_continuousOn ctx hk idx hidx).comp hinv_cont fun w hw i => inv_pos.mpr (hw i)
  have hsum : ContinuousOn (fun w : Fin k → ℝ => ∑ i : Fin k, (w i)⁻¹) { w : Fin k → ℝ | ∀ i, 0 < w i } :=
    continuousOn_finsetSum _ fun i _ => (continuous_apply i).continuousOn.inv₀ fun w hw => (hw i).ne'
  have hH : ContinuousOn (fun w : Fin k → ℝ => ((k : ℝ) - 2) ^ 2 * Hk (fun i => (w i)⁻¹))
      { w : Fin k → ℝ | ∀ i, 0 < w i } := by
    have heq : (fun w : Fin k → ℝ => ((k : ℝ) - 2) ^ 2 * Hk (fun i => (w i)⁻¹)) =
        fun w => ((k : ℝ) - 2) ^ 2 * (∑ i : Fin k, w i)⁻¹ := funext fun w => by rw [Hk_inv_vec]
    rw [heq]
    exact continuousOn_const.mul ((continuous_finsetSum _ fun i _ => continuous_apply i).continuousOn.inv₀
      fun w hw => (Finset.sum_pos (fun i _ => hw i) Finset.univ_nonempty).ne')
  exact hD.sub (hsum.sub hH)



private lemma star4_singular_integral_exists (ctx : StarCtx) {b : ℝ} (hb : 0 < b) :
    let a : Fin 4 → ℝ := ![1, 1, b, b]
    ∃ G : (Fin 4 → ℝ) → ℝ,
      (∀ (s : Fin 4 → ℝ), (∀ i, 0 < s i) → ∀ lam : ℝ, 0 < lam →
        G (fun i => lam * s i) = G s - ΔStar ctx (by omega : 2 < 4) id a * Real.log lam) ∧
      ContinuousOn G { s : Fin 4 → ℝ | ∀ i, 0 < s i } ∧
      (∀ (s : Fin 4 → ℝ), (∀ i, 0 < s i) → ∀ T : ℝ, 0 ≤ T →
        G (fun i => s i + T * (a i)⁻¹) - G s =
          -(∫ t in (0 : ℝ)..T, ΘStar ctx (by omega : 2 < 4) id (fun i => s i + t * (a i)⁻¹))) ∧
      (∀ (H : ScalePrice ctx.F 4 (by omega)),
        starPrice4 ctx a = some H →
        ∀ (P_prof : Fin 4 → (Fin 4 → ℝ) → ℝ)
          (c_asymp β : Fin 4 → Fin 4 → (Fin 4 → ℝ) → ℝ),
        (∀ (ℓ : Fin 4) (t : Fin 4 → ℝ), (∀ j, 0 < t j) →
          Tendsto (fun N : ℕ =>
            Price.eval (some H) (polyMulKObj ctx.F ℓ (fun j => max 1 ⌊(N : ℝ) * t j⌋₊)) -
            H.scale * Real.log (N : ℝ)) atTop (𝓝 (P_prof ℓ t))) →
        ContinuousOn (P_prof 0) { t : Fin 4 → ℝ | ∀ j, 0 < t j } →
        (∀ (t t' : Fin 4 → ℝ), (∀ j, 0 < t j) → (∀ j, 0 < t' j) →
          (∀ j, j ≠ 0 → j ≠ 1 → t j = t' j) → c_asymp 0 1 t = c_asymp 0 1 t') →
        (∀ t : Fin 4 → ℝ, (∀ j, 0 < t j) → c_asymp 0 1 t = c_asymp 1 0 t) →
        (∀ (t : Fin 4 → ℝ), (∀ j, 0 < t j) → ∀ lam : ℝ, 0 < lam →
          c_asymp 0 1 (fun j => lam * t j) = c_asymp 0 1 t + (H.scale - Price.dist (some H) 0 1) * Real.log lam) →
        (∀ (t : Fin 4 → ℝ), (∀ j, 0 < t j) →
          Tendsto (fun m : ℝ => P_prof 0 (Function.update t 1 m) - Price.dist (some H) 1 0 * Real.log m)
            atTop (𝓝 (c_asymp 1 0 t))) →
        (∀ t : Fin 4 → ℝ, (∀ j, 0 < t j) →
          0 ≤ β 1 0 t ∧ β 1 0 t + β 0 1 t ≤ 1 ∧
          P_prof 0 t ≤ c_asymp 1 0 t + Price.dist (some H) 1 0 *
            Real.log (t 1 + β 1 0 t * ∑ j ∈ (Finset.univ.erase 1).erase 0, t j)) →
        (∀ t : Fin 4 → ℝ, (∀ j, 0 < t j) →
          0 ≤ β 0 1 t ∧ β 0 1 t + β 1 0 t ≤ 1 ∧
          P_prof 1 t ≤ c_asymp 0 1 t + Price.dist (some H) 0 1 *
            Real.log (t 0 + β 0 1 t * ∑ j ∈ (Finset.univ.erase 0).erase 1, t j)) →
        (∀ (t : Fin 4 → ℝ), (∀ j, 0 < t j) →
          c_asymp 0 1 (t ∘ (Equiv.swap (2 : Fin 4) 3)) = c_asymp 0 1 t) →
        let b₂₃ : ℝ := 2 * b ^ 2 / (1 + b)
        let Δ₄ : ℝ := H.scale - (2 + b₂₃)
        let B₂₃ : ℝ := H.scale - 2
        Tendsto (fun ε' : ℝ => G ![ε', ε', 1, 1]) (𝓝[>] (0 : ℝ))
          (𝓝 (c_asymp 0 1 (uStar a) - 4 * Hk a * Real.log 2 + B₂₃ * Real.log (1 + Δ₄ / b₂₃)))) ∧
      (∀ (H : ScalePrice ctx.F 4 (by omega)),
        starPrice4 ctx a = some H →
        ∀ (P_prof : Fin 4 → (Fin 4 → ℝ) → ℝ)
          (c_asymp β : Fin 4 → Fin 4 → (Fin 4 → ℝ) → ℝ),
        (∀ (ℓ : Fin 4) (t : Fin 4 → ℝ), (∀ j, 0 < t j) →
          Tendsto (fun N : ℕ =>
            Price.eval (some H) (polyMulKObj ctx.F ℓ (fun j => max 1 ⌊(N : ℝ) * t j⌋₊)) -
            H.scale * Real.log (N : ℝ)) atTop (𝓝 (P_prof ℓ t))) →
        ContinuousOn (P_prof 2) { t : Fin 4 → ℝ | ∀ j, 0 < t j } →
        (∀ (t t' : Fin 4 → ℝ), (∀ j, 0 < t j) → (∀ j, 0 < t' j) →
          (∀ j, j ≠ 2 → j ≠ 3 → t j = t' j) → c_asymp 2 3 t = c_asymp 2 3 t') →
        (∀ t : Fin 4 → ℝ, (∀ j, 0 < t j) → c_asymp 2 3 t = c_asymp 3 2 t) →
        (∀ (t : Fin 4 → ℝ), (∀ j, 0 < t j) → ∀ lam : ℝ, 0 < lam →
          c_asymp 2 3 (fun j => lam * t j) = c_asymp 2 3 t + (H.scale - Price.dist (some H) 2 3) * Real.log lam) →
        (∀ (t : Fin 4 → ℝ), (∀ j, 0 < t j) →
          Tendsto (fun m : ℝ => P_prof 2 (Function.update t 3 m) - Price.dist (some H) 3 2 * Real.log m)
            atTop (𝓝 (c_asymp 3 2 t))) →
        (∀ t : Fin 4 → ℝ, (∀ j, 0 < t j) →
          0 ≤ β 3 2 t ∧ β 3 2 t + β 2 3 t ≤ 1 ∧
          P_prof 2 t ≤ c_asymp 3 2 t + Price.dist (some H) 3 2 *
            Real.log (t 3 + β 3 2 t * ∑ j ∈ (Finset.univ.erase 3).erase 2, t j)) →
        (∀ t : Fin 4 → ℝ, (∀ j, 0 < t j) →
          0 ≤ β 2 3 t ∧ β 2 3 t + β 3 2 t ≤ 1 ∧
          P_prof 3 t ≤ c_asymp 2 3 t + Price.dist (some H) 2 3 *
            Real.log (t 2 + β 2 3 t * ∑ j ∈ (Finset.univ.erase 2).erase 3, t j)) →
        (∀ (t : Fin 4 → ℝ), (∀ j, 0 < t j) →
          c_asymp 2 3 (t ∘ (Equiv.swap (0 : Fin 4) 1)) = c_asymp 2 3 t) →
        let b₀₁ : ℝ := 2 / (1 + b)
        let Δ₄ : ℝ := H.scale - (2 + 2 * b ^ 2 / (1 + b))
        let B₀₁ : ℝ := H.scale - 2 * b
        Tendsto (fun ε' : ℝ => G ![1, 1, ε', ε']) (𝓝[>] (0 : ℝ))
          (𝓝 (c_asymp 2 3 (uStar a) - 4 * Hk a * Real.log 2 + B₀₁ * Real.log (1 + Δ₄ / b₀₁)))) := by
  intro a
  have hmain := (SimpleOmega94.four_star_singular_integral ctx.F ctx.X ctx.hCoupled ctx.O ctx.ray
    ctx.hray0 ctx.hdistO ctx.hdist_ne ctx.hdist_eq ctx.hHomog ctx.hSymm
    SimpleOmega94.four_star_diag_concavity
    (SimpleOmega94.four_star_radial_contraction ctx.F ctx.X ctx.hCoupled ctx.O ctx.ray
      ctx.hray0 ctx.hdistO ctx.hdist_ne ctx.hdist_eq ctx.hHomog ctx.hSymm)).1 b hb
  obtain ⟨G, hsc, hcont, hray, h23, h01⟩ := hmain
  have hΘ4 : ∀ w : Fin 4 → ℝ,
      (ctx.X.price (by omega : 1 < 4) (fun i => ctx.ray i (w i)⁻¹)).scale -
        ((∑ i : Fin 4, (w i)⁻¹) - ((4 : ℝ) - 2) ^ 2 * (∑ i : Fin 4, w i)⁻¹) =
      ΘStar ctx (by omega : 2 < 4) id w := fun w => by
    unfold ΘStar ΔStar DkStar; rw [Hk_inv_vec]; simp
  have hΔ4 : (ctx.X.price (by omega : 1 < 4) (fun i => ctx.ray i ((![1, 1, b, b] : Fin 4 → ℝ) i))).scale -
      ((∑ i : Fin 4, (![1, 1, b, b] : Fin 4 → ℝ) i) - ((4 : ℝ) - 2) ^ 2 * (∑ i : Fin 4, ((![1, 1, b, b] : Fin 4 → ℝ) i)⁻¹)⁻¹) =
      ΔStar ctx (by omega : 2 < 4) id a := by
    unfold ΔStar DkStar Hk; dsimp only [a]; simp
  have hHk4 : (∑ j : Fin 4, ((![1, 1, b, b] : Fin 4 → ℝ) j)⁻¹)⁻¹ = Hk a := rfl
  have hu4 : (fun i : Fin 4 => 1 - ((4 : ℝ) - 2) * Hk a / (![1, 1, b, b] : Fin 4 → ℝ) i) = uStar a := by
    funext i; unfold uStar; dsimp only [a]; simp
  refine ⟨G, ?_, hcont, ?_, ?_, ?_⟩
  · intro s hs lam hlam; simpa only [hΔ4] using hsc s hs lam hlam
  · intro s hs T hT; simpa only [hΘ4] using hray s hs T hT
  · intro H hH P_prof c_asymp β hPlim hPcont0 hc_indep hc_sym hc_scale hclim_10 hU_0 hU_1 hsym23
    have h := h23 H hH P_prof c_asymp β hPlim hPcont0 hc_indep hc_sym hc_scale hclim_10 hU_0 hU_1 hsym23
    simpa only [hHk4, hu4] using h
  · intro H hH P_prof c_asymp β hPlim hPcont2 hc_indep hc_sym hc_scale hclim_32 hU_2 hU_3 hsym01
    have h := h01 H hH P_prof c_asymp β hPlim hPcont2 hc_indep hc_sym hc_scale hclim_32 hU_2 hU_3 hsym01
    simpa only [hHk4, hu4] using h

private lemma star3_singular_integral_exists (ctx : StarCtx) {a : Fin 3 → ℝ} (ha : ∀ i, 0 < a i) :
    ∃ G : (Fin 3 → ℝ) → ℝ,
      (∀ (s : Fin 3 → ℝ), (∀ i, 0 < s i) → ∀ lam : ℝ, 0 < lam →
        G (fun i => lam * s i) = G s - ΔStar ctx (by omega : 2 < 3) Fin.castSucc a * Real.log lam) ∧
      ContinuousOn G { s : Fin 3 → ℝ | ∀ i, 0 < s i } ∧
      (∀ (s : Fin 3 → ℝ), (∀ i, 0 < s i) → ∀ T : ℝ, 0 ≤ T →
        G (fun i => s i + T * (a i)⁻¹) - G s =
          -(∫ t in (0 : ℝ)..T, ΘStar ctx (by omega : 2 < 3) Fin.castSucc (fun i => s i + t * (a i)⁻¹))) ∧
      (∀ (p q r : Fin 3), p ≠ q → p ≠ r → q ≠ r →
        ∀ (H : ScalePrice ctx.F 3 (by omega)),
        starPrice3 ctx a = some H →
        ∀ (P_prof : Fin 3 → (Fin 3 → ℝ) → ℝ)
          (c_asymp β : Fin 3 → Fin 3 → (Fin 3 → ℝ) → ℝ),
        (∀ (ℓ : Fin 3) (t : Fin 3 → ℝ), (∀ j, 0 < t j) →
          Tendsto (fun N : ℕ =>
            Price.eval (some H) (polyMulKObj ctx.F ℓ (fun j => max 1 ⌊(N : ℝ) * t j⌋₊)) -
            H.scale * Real.log (N : ℝ)) atTop (𝓝 (P_prof ℓ t))) →
        (∀ (t t' : Fin 3 → ℝ), (∀ j, 0 < t j) → (∀ j, 0 < t' j) →
          (∀ j, j ≠ p → j ≠ q → t j = t' j) → c_asymp p q t = c_asymp p q t') →
        (∀ t : Fin 3 → ℝ, (∀ j, 0 < t j) → c_asymp p q t = c_asymp q p t) →
        (∀ (t : Fin 3 → ℝ), (∀ j, 0 < t j) → ∀ lam : ℝ, 0 < lam →
          c_asymp p q (fun j => lam * t j) = c_asymp p q t + (H.scale - Price.dist (some H) p q) * Real.log lam) →
        (∀ (t : Fin 3 → ℝ), (∀ j, 0 < t j) →
          Tendsto (fun m : ℝ => P_prof p (Function.update t q m) - Price.dist (some H) q p * Real.log m)
            atTop (𝓝 (c_asymp q p t))) →
        (∀ t : Fin 3 → ℝ, (∀ j, 0 < t j) →
          0 ≤ β q p t ∧ β q p t + β p q t ≤ 1 ∧
          P_prof p t ≤ c_asymp q p t + Price.dist (some H) q p *
            Real.log (t q + β q p t * ∑ j ∈ (Finset.univ.erase q).erase p, t j)) →
        (∀ t : Fin 3 → ℝ, (∀ j, 0 < t j) →
          0 ≤ β p q t ∧ β p q t + β q p t ≤ 1 ∧
          P_prof q t ≤ c_asymp p q t + Price.dist (some H) p q *
            Real.log (t p + β p q t * ∑ j ∈ (Finset.univ.erase p).erase q, t j)) →
        let b_S : ℝ := a r * uStar a r
        let B_S : ℝ := H.scale - (a p + a q)
        let Δ_3 : ℝ := H.scale - DkStar a
        Tendsto (fun ε' : ℝ => G (fun j => if j = p ∨ j = q then ε' else 1))
          (𝓝[>] (0 : ℝ)) (𝓝 (c_asymp p q (uStar a) + B_S * Real.log (1 + Δ_3 / b_S)))) := by
  have hmain := (SimpleOmega94.four_star_singular_integral ctx.F ctx.X ctx.hCoupled ctx.O ctx.ray
    ctx.hray0 ctx.hdistO ctx.hdist_ne ctx.hdist_eq ctx.hHomog ctx.hSymm
    SimpleOmega94.four_star_diag_concavity
    (SimpleOmega94.four_star_radial_contraction ctx.F ctx.X ctx.hCoupled ctx.O ctx.ray
      ctx.hray0 ctx.hdistO ctx.hdist_ne ctx.hdist_eq ctx.hHomog ctx.hSymm)).2 a ha
  obtain ⟨G, hsc, hcont, hray, hlim⟩ := hmain
  have hΘ3 : ∀ w : Fin 3 → ℝ,
      (ctx.X.price (by omega : 1 < 3) (fun i => ctx.ray i.castSucc (w i)⁻¹)).scale -
        ((∑ i : Fin 3, (w i)⁻¹) - ((3 : ℝ) - 2) ^ 2 * (∑ i : Fin 3, w i)⁻¹) =
      ΘStar ctx (by omega : 2 < 3) Fin.castSucc w := fun w => by
    unfold ΘStar ΔStar DkStar; rw [Hk_inv_vec]; simp
  have hΔ3 : (ctx.X.price (by omega : 1 < 3) (fun i => ctx.ray i.castSucc (a i))).scale -
      ((∑ i : Fin 3, a i) - ((3 : ℝ) - 2) ^ 2 * (∑ i : Fin 3, (a i)⁻¹)⁻¹) =
      ΔStar ctx (by omega : 2 < 3) Fin.castSucc a := by
    unfold ΔStar DkStar Hk; simp
  have hu3 : (fun i : Fin 3 => 1 - ((3 : ℝ) - 2) * (∑ j : Fin 3, (a j)⁻¹)⁻¹ / a i) = uStar a := by
    funext i; unfold uStar Hk; simp
  have hDk3 : ((∑ i : Fin 3, a i) - ((3 : ℝ) - 2) ^ 2 * (∑ i : Fin 3, (a i)⁻¹)⁻¹) = DkStar a := by
    unfold DkStar Hk; simp
  refine ⟨G, ?_, hcont, ?_, ?_⟩
  · intro s hs lam hlam; simpa only [hΔ3] using hsc s hs lam hlam
  · intro s hs T hT; simpa only [hΘ3] using hray s hs T hT
  · intro p q r hpq hpr hqr H hH P_prof c_asymp β hPlim hc_indep hc_sym hc_scale hclim_qp hU_p hU_q
    have h := hlim p q r hpq hpr hqr H hH P_prof c_asymp β hPlim hc_indep hc_sym hc_scale hclim_qp hU_p hU_q
    have hu3_r : 1 - ((3 : ℝ) - 2) * (∑ j : Fin 3, (a j)⁻¹)⁻¹ / a r = uStar a r := by
      unfold uStar Hk; simp
    simpa only [hu3, hu3_r, hDk3] using h

/-! ## Section 5A: Reusable calculus and integral helpers for Theorem 4.5 -/

private lemma ray_scale_le_sum (ctx : StarCtx) {k : ℕ} (hk : 2 < k) (idx : Fin k → Fin 4)
    {w : Fin k → ℝ} (hw : ∀ i, 0 ≤ w i) :
    (ctx.X.price (by omega : 1 < k) (fun i => ctx.ray (idx i) (w i))).scale ≤ ∑ i : Fin k, w i := by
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

private lemma integrableOn_inv_sq_Ioi {a : ℝ} (ha : 0 < a) :
    MeasureTheory.IntegrableOn (fun t : ℝ => (t ^ 2)⁻¹) (Set.Ioi a) MeasureTheory.volume := by
  have hcont : ContinuousWithinAt (fun t : ℝ => -t⁻¹) (Set.Ici a) a :=
    (continuousAt_inv₀ ha.ne').neg.continuousWithinAt
  have hderiv : ∀ x ∈ Set.Ioi a, HasDerivAt (fun t : ℝ => -t⁻¹) (x ^ 2)⁻¹ x := fun x hx => by
    have hx0 : x ≠ 0 := (lt_trans ha hx).ne'
    have h : HasDerivAt (fun t : ℝ => -t⁻¹) (-(-(x ^ 2)⁻¹)) x := (hasDerivAt_inv hx0).neg
    rwa [neg_neg] at h
  have hnn : ∀ x ∈ Set.Ioi a, (0 : ℝ) ≤ (x ^ 2)⁻¹ := fun x _ => by positivity
  have htend : Tendsto (fun t : ℝ => -t⁻¹) atTop (𝓝 (0 : ℝ)) := by
    have h : Tendsto (fun t : ℝ => -t⁻¹) atTop (𝓝 (-(0 : ℝ))) :=
      (tendsto_inv_atTop_zero (𝕜 := ℝ)).neg
    rwa [neg_zero] at h
  exact MeasureTheory.integrableOn_Ioi_deriv_of_nonneg hcont hderiv hnn htend

private lemma integral_inv_sq_Ioi {a : ℝ} (ha : 0 < a) :
    ∫ t in Set.Ioi a, (t ^ 2)⁻¹ = a⁻¹ := by
  have hcont : ContinuousWithinAt (fun t : ℝ => -t⁻¹) (Set.Ici a) a :=
    (continuousAt_inv₀ ha.ne').neg.continuousWithinAt
  have hderiv : ∀ x ∈ Set.Ioi a, HasDerivAt (fun t : ℝ => -t⁻¹) (x ^ 2)⁻¹ x := fun x hx => by
    have hx0 : x ≠ 0 := (lt_trans ha hx).ne'
    have h : HasDerivAt (fun t : ℝ => -t⁻¹) (-(-(x ^ 2)⁻¹)) x := (hasDerivAt_inv hx0).neg
    rwa [neg_neg] at h
  have htend : Tendsto (fun t : ℝ => -t⁻¹) atTop (𝓝 (0 : ℝ)) := by
    have h : Tendsto (fun t : ℝ => -t⁻¹) atTop (𝓝 (-(0 : ℝ))) :=
      (tendsto_inv_atTop_zero (𝕜 := ℝ)).neg
    rwa [neg_zero] at h
  have hint := MeasureTheory.integral_Ioi_of_hasDerivAt_of_tendsto hcont hderiv
    (integrableOn_inv_sq_Ioi ha) htend
  linarith

private lemma integrableOn_step_inv_sq_Ioi (c₁ c₂ : ℝ) :
    MeasureTheory.IntegrableOn (fun t : ℝ => if t ≤ 1 then c₁ else c₂ * (t ^ 2)⁻¹)
      (Set.Ioi (0 : ℝ)) MeasureTheory.volume := by
  have hunion : Set.Ioi (0 : ℝ) = Set.Ioc (0 : ℝ) 1 ∪ Set.Ioi (1 : ℝ) := by
    ext t; simp only [Set.mem_Ioi, Set.mem_union, Set.mem_Ioc]
    constructor
    · intro ht; by_cases h : t ≤ 1; exact Or.inl ⟨ht, h⟩; exact Or.inr (lt_of_not_ge h)
    · rintro (⟨ht, _⟩ | ht); exact ht; linarith
  rw [hunion]
  refine MeasureTheory.IntegrableOn.union ?_ ?_
  · have h1 : MeasureTheory.IntegrableOn (fun _ : ℝ => c₁) (Set.Ioc (0 : ℝ) 1) MeasureTheory.volume :=
      MeasureTheory.integrableOn_const (by simp)
    refine h1.congr_fun (fun t ht => ?_) measurableSet_Ioc
    simp only [if_pos ht.2]
  · have h2 : MeasureTheory.IntegrableOn (fun t : ℝ => c₂ * (t ^ 2)⁻¹) (Set.Ioi (1 : ℝ)) MeasureTheory.volume :=
      (integrableOn_inv_sq_Ioi one_pos).const_mul c₂
    refine h2.congr_fun (fun t ht => ?_) measurableSet_Ioi
    simp only [Set.mem_Ioi] at ht
    simp only [if_neg (not_le.mpr ht)]

private lemma intervalIntegral_comp_inv_div {a b : ℝ} (ha : 0 < a) (hab : a ≤ b)
    {g : ℝ → ℝ} (hg : ContinuousOn g (Set.Icc b⁻¹ a⁻¹)) :
    (∫ τ in a..b, g τ⁻¹ / τ) = ∫ t in b⁻¹..a⁻¹, g t / t := by
  have hb : 0 < b := lt_of_lt_of_le ha hab
  have huIcc : Set.uIcc a b = Set.Icc a b := Set.uIcc_of_le hab
  have himg : (fun τ : ℝ => τ⁻¹) '' Set.uIcc a b ⊆ Set.Icc b⁻¹ a⁻¹ := by
    rw [huIcc]; rintro u ⟨τ, ⟨h1, h2⟩, rfl⟩
    have hτ : 0 < τ := lt_of_lt_of_le ha h1
    exact ⟨inv_anti₀ hτ h2, inv_anti₀ ha h1⟩
  have hf_cont : ContinuousOn (fun τ : ℝ => τ⁻¹) (Set.uIcc a b) := by
    rw [huIcc]; exact continuousOn_inv₀.mono fun τ hτ => (lt_of_lt_of_le ha hτ.1).ne'
  have hf'_cont : ContinuousOn (fun τ : ℝ => -(τ ^ 2)⁻¹) (Set.uIcc a b) := by
    rw [huIcc]
    exact (((continuousOn_id.pow 2).inv₀ fun τ hτ =>
      pow_ne_zero 2 (lt_of_lt_of_le ha hτ.1).ne').neg)
  have hf_deriv : ∀ x ∈ Set.Ioo (min a b) (max a b),
      HasDerivWithinAt (fun τ : ℝ => τ⁻¹) (-(x ^ 2)⁻¹) (Set.Ioi x) x := fun x hx =>
    (hasDerivAt_inv (lt_trans ha (by rw [min_eq_left hab] at hx; exact hx.1)).ne').hasDerivWithinAt
  have hg_div : ContinuousOn (fun t : ℝ => g t / t) ((fun τ : ℝ => τ⁻¹) '' Set.uIcc a b) := by
    refine (hg.mono himg).div continuousOn_id fun t ht => ?_
    have hmem := himg ht
    exact (lt_of_lt_of_le (inv_pos.mpr hb) hmem.1).ne'
  have hsub := intervalIntegral.integral_deriv_smul_comp'' hf_cont hf_deriv hf'_cont hg_div
  have hLHS : (∫ τ in a..b, (-(τ ^ 2)⁻¹) • ((fun t : ℝ => g t / t) ∘ fun τ => τ⁻¹) τ) =
      -(∫ τ in a..b, g τ⁻¹ / τ) := by
    rw [← intervalIntegral.integral_neg]
    refine intervalIntegral.integral_congr fun τ hτ => ?_
    rw [huIcc] at hτ
    have hτ0 : τ ≠ 0 := (lt_of_lt_of_le ha hτ.1).ne'
    simp only [smul_eq_mul, Function.comp_apply]
    field_simp [hτ0]
  rw [hLHS, intervalIntegral.integral_symm b⁻¹ a⁻¹] at hsub
  linarith

private lemma eq_zero_of_continuousOn_nonneg_integral_le_zero {a b : ℝ} (_hab : a < b)
    {h : ℝ → ℝ} (hcont : ContinuousOn h (Set.Icc a b))
    (hnn : ∀ x ∈ Set.Icc a b, 0 ≤ h x) (hint : ∫ x in a..b, h x ≤ 0) :
    ∀ x ∈ Set.Ioo a b, h x = 0 := by
  intro x₀ hx₀
  by_contra hne
  have hpos : 0 < h x₀ := lt_of_le_of_ne (hnn x₀ ⟨hx₀.1.le, hx₀.2.le⟩) (Ne.symm hne)
  rw [Metric.continuousOn_iff] at hcont
  obtain ⟨δ, hδ, hclose⟩ := hcont x₀ ⟨hx₀.1.le, hx₀.2.le⟩ (h x₀ / 2) (by positivity)
  let r : ℝ := min (δ / 2) (min (x₀ - a) (b - x₀))
  have hr : 0 < r := lt_min (by positivity) (lt_min (by linarith [hx₀.1]) (by linarith [hx₀.2]))
  have hr_δ : r ≤ δ / 2 := min_le_left _ _
  have hr_a : a ≤ x₀ - r := by
    have : r ≤ x₀ - a := le_trans (min_le_right (δ / 2) _) (min_le_left (x₀ - a) (b - x₀))
    linarith
  have hr_b : x₀ + r ≤ b := by
    have : r ≤ b - x₀ := le_trans (min_le_right (δ / 2) _) (min_le_right (x₀ - a) (b - x₀))
    linarith
  have hsub_l : Set.Icc a (x₀ - r) ⊆ Set.Icc a b := Set.Icc_subset_Icc_right (by linarith)
  have hsub_m : Set.Icc (x₀ - r) (x₀ + r) ⊆ Set.Icc a b := Set.Icc_subset_Icc hr_a hr_b
  have hsub_r : Set.Icc (x₀ + r) b ⊆ Set.Icc a b := Set.Icc_subset_Icc_left (by linarith)
  have hcont_orig : ContinuousOn h (Set.Icc a b) := Metric.continuousOn_iff.mpr hcont
  have hi_l : IntervalIntegrable h MeasureTheory.volume a (x₀ - r) :=
    (hcont_orig.mono hsub_l).intervalIntegrable_of_Icc hr_a
  have hi_m : IntervalIntegrable h MeasureTheory.volume (x₀ - r) (x₀ + r) :=
    (hcont_orig.mono hsub_m).intervalIntegrable_of_Icc (by linarith)
  have hi_r : IntervalIntegrable h MeasureTheory.volume (x₀ + r) b :=
    (hcont_orig.mono hsub_r).intervalIntegrable_of_Icc hr_b
  have hi_lm : IntervalIntegrable h MeasureTheory.volume a (x₀ + r) := hi_l.trans hi_m
  have hsplit : (∫ x in a..b, h x) =
      (∫ x in a..(x₀ - r), h x) + (∫ x in (x₀ - r)..(x₀ + r), h x) + ∫ x in (x₀ + r)..b, h x := by
    rw [← intervalIntegral.integral_add_adjacent_intervals hi_lm hi_r,
      ← intervalIntegral.integral_add_adjacent_intervals hi_l hi_m]
  have hI_l : 0 ≤ ∫ x in a..(x₀ - r), h x :=
    intervalIntegral.integral_nonneg hr_a fun x hx => hnn x (hsub_l hx)
  have hI_r : 0 ≤ ∫ x in (x₀ + r)..b, h x :=
    intervalIntegral.integral_nonneg hr_b fun x hx => hnn x (hsub_r hx)
  have hI_m : r * h x₀ ≤ ∫ x in (x₀ - r)..(x₀ + r), h x := by
    have hlow : ∀ x ∈ Set.Icc (x₀ - r) (x₀ + r), h x₀ / 2 ≤ h x := fun x hx => by
      have hdist : dist x x₀ < δ := by
        rw [Real.dist_eq, abs_lt]; constructor <;> linarith [hx.1, hx.2, hr_δ, hδ]
      have hdiff := hclose x (hsub_m hx) hdist
      rw [Real.dist_eq, abs_lt] at hdiff; linarith
    have hle := intervalIntegral.integral_mono_on (by linarith) intervalIntegrable_const hi_m hlow
    rw [intervalIntegral.integral_const, smul_eq_mul] at hle
    linarith
  have hprod_pos : 0 < r * h x₀ := mul_pos hr hpos
  linarith

/-! ## Section 5B: Theorem 4.5, Step 1 (`D_4(1, 1, b, b) = 2 + 2 b^2 / (1 + b)`) -/

private def f4 (ctx : StarCtx) (x : ℝ) : ℝ :=
  ΘStar ctx (by omega : 2 < 4) id ![1, 1, x, x]

private lemma f4_eq (ctx : StarCtx) {x : ℝ} (hx : 0 < x) :
    f4 ctx x = D4 ctx ![1, 1, x⁻¹, x⁻¹] - (2 + 2 / (x * (1 + x))) := by
  unfold f4 ΘStar ΔStar D4 starPrice4
  have hinv : (fun i : Fin 4 => (![1, 1, x, x] i)⁻¹) = ![1, 1, x⁻¹, x⁻¹] := by
    funext i; fin_cases i <;> simp
  rw [hinv, DkStar_four_symm (inv_pos.mpr hx)]
  have h1 : 2 * (x⁻¹) ^ 2 / (1 + x⁻¹) = 2 / (x * (1 + x)) := by
    have h1x : (1 : ℝ) + x ≠ 0 := by linarith
    have h1xi : (1 : ℝ) + x⁻¹ ≠ 0 := by positivity
    field_simp [hx.ne', h1x, h1xi]; ring
  rw [h1]; rfl

private lemma f4_eq_split (ctx : StarCtx) {x : ℝ} (hx : 0 < x) :
    f4 ctx x = D4 ctx ![1, 1, x⁻¹, x⁻¹] - 2 - 2 / x + 2 / (1 + x) := by
  rw [f4_eq ctx hx]
  have h1x : (1 : ℝ) + x ≠ 0 := by linarith
  field_simp [hx.ne', h1x]; ring

private lemma f4_nonneg (ctx : StarCtx) {x : ℝ} (hx : 0 < x) : 0 ≤ f4 ctx x := by
  have ha : ∀ i : Fin 4, 0 < (![1, 1, x⁻¹, x⁻¹] : Fin 4 → ℝ) i := fun i => by
    fin_cases i <;> simp [inv_pos.mpr hx]
  obtain ⟨H, _hH, hscale, hdist⟩ := starPrice4_some ctx ha
  have hlow := SimpleOmega94.kstar_upper_and_rigidity.2.1.2.1 ctx.F H x⁻¹ (inv_pos.mpr hx) hdist
  rw [f4_eq ctx hx, ← hscale]
  have h1 : 2 * (x⁻¹) ^ 2 / (1 + x⁻¹) = 2 / (x * (1 + x)) := by
    have h1x : (1 : ℝ) + x ≠ 0 := by linarith
    have h1xi : (1 : ℝ) + x⁻¹ ≠ 0 := by positivity
    field_simp [hx.ne', h1x, h1xi]; ring
  linarith

private lemma f4_one (ctx : StarCtx) : f4 ctx 1 = 0 := by
  refine le_antisymm ?_ (f4_nonneg ctx one_pos)
  rw [f4_eq ctx one_pos]
  have hvec : (fun i : Fin 4 => ctx.ray i (![1, 1, (1 : ℝ)⁻¹, (1 : ℝ)⁻¹] i)) =
      fun i : Fin 4 => ctx.ray i 1 := by
    funext i; fin_cases i <;> simp
  have hD : D4 ctx ![1, 1, (1 : ℝ)⁻¹, (1 : ℝ)⁻¹] ≤ 3 := by
    unfold D4 starPrice4; rw [hvec]; exact ctx.hTight
  linarith

private lemma f4_le (ctx : StarCtx) {x : ℝ} (hx : 0 < x) : f4 ctx x ≤ 2 / (1 + x) := by
  rw [f4_eq_split ctx hx]
  have hsum := ray_scale_le_sum ctx (by omega : 2 < 4) id (w := ![1, 1, x⁻¹, x⁻¹])
    (fun i => by fin_cases i <;> simp [inv_nonneg.mpr hx.le])
  have hsum_val : (∑ i : Fin 4, (![1, 1, x⁻¹, x⁻¹] : Fin 4 → ℝ) i) = 2 + 2 / x := by
    rw [Fin.sum_univ_four]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
    rw [div_eq_mul_inv]; ring
  change D4 ctx ![1, 1, x⁻¹, x⁻¹] ≤ _ at hsum
  linarith

private lemma f4_continuousOn (ctx : StarCtx) : ContinuousOn (f4 ctx) (Set.Ioi (0 : ℝ)) := by
  have hvec : Continuous (fun x : ℝ => (![1, 1, x, x] : Fin 4 → ℝ)) :=
    continuous_pi fun i => by fin_cases i <;> [exact continuous_const; exact continuous_const; exact continuous_id; exact continuous_id]
  exact (ΘStar_continuousOn ctx (by omega : 2 < 4) id Function.injective_id).comp hvec.continuousOn
    fun x hx i => by fin_cases i <;> simp [Set.mem_Ioi.mp hx]

private lemma f4_inv (ctx : StarCtx) {x : ℝ} (hx : 0 < x) : f4 ctx x⁻¹ = x * f4 ctx x := by
  rw [f4_eq ctx (inv_pos.mpr hx), f4_eq ctx hx, inv_inv]
  let σ : Equiv.Perm (Fin 4) := Equiv.swap 0 2 * Equiv.swap 1 3
  have hperm := D4_perm ctx σ ![1, 1, x, x] (fun i => by fin_cases i <;> simp [hx.le])
  have hcomp : (![1, 1, x, x] : Fin 4 → ℝ) ∘ σ = ![x, x, 1, 1] := by
    funext i; fin_cases i <;> simp [σ, Equiv.swap_apply_def]
  rw [hcomp] at hperm
  have hhom := D4_homog ctx ![1, 1, x⁻¹, x⁻¹] (fun i => by fin_cases i <;> simp [inv_nonneg.mpr hx.le]) hx
  have hmul : (fun i : Fin 4 => x * (![1, 1, x⁻¹, x⁻¹] : Fin 4 → ℝ) i) = ![x, x, 1, 1] := by
    funext i; fin_cases i <;> simp [mul_inv_cancel₀ hx.ne']
  rw [hmul] at hhom
  rw [← hperm, hhom]
  have h1x : (1 : ℝ) + x ≠ 0 := by linarith
  have h1xi : (1 : ℝ) + x⁻¹ ≠ 0 := by positivity
  field_simp [hx.ne', h1x, h1xi]; ring

private lemma f4_lip (ctx : StarCtx) {y c : ℝ} (hy : 0 < y) (hc : 0 ≤ c) :
    |f4 ctx (y + c) - f4 ctx y| ≤ 2 * c / y ^ 2 := by
  have hyc : 0 < y + c := by linarith
  let u₁ : ℝ := (y + c)⁻¹
  let u₂ : ℝ := y⁻¹
  have hu₁ : 0 < u₁ := inv_pos.mpr hyc
  have hu₂ : 0 < u₂ := inv_pos.mpr hy
  have hu_le : u₁ ≤ u₂ := inv_anti₀ hy (by linarith)
  have hdu : u₂ - u₁ = c / (y * (y + c)) := by
    dsimp only [u₁, u₂]; field_simp [hy.ne', hyc.ne']; ring
  have hdu_le : u₂ - u₁ ≤ c / y ^ 2 := by
    rw [hdu]
    exact div_le_div_of_nonneg_left hc (by positivity) (by nlinarith)
  have hD_nn : 0 ≤ D4 ctx ![1, 1, u₂, u₂] - D4 ctx ![1, 1, u₁, u₁] := by
    have hm := D4_mono ctx (a := ![1, 1, u₁, u₁]) (b := ![1, 1, u₂, u₂])
      (fun i => by fin_cases i <;> simp [hu₁])
      (fun i => by fin_cases i <;> simp [hu_le])
    linarith
  have hD_le : D4 ctx ![1, 1, u₂, u₂] - D4 ctx ![1, 1, u₁, u₁] ≤ 2 * (u₂ - u₁) := by
    have hsub := ray_scale_sub_le ctx (by omega : 2 < 4) id Function.injective_id
      (a := ![1, 1, u₁, u₁]) (b := ![1, 1, u₂, u₂])
      (fun i => by fin_cases i <;> simp [hu₁]) (fun i => by fin_cases i <;> simp [hu₂])
    rw [Fin.sum_univ_four] at hsub
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, sub_self, abs_zero, zero_add] at hsub
    rw [abs_of_nonneg (sub_nonneg.mpr hu_le)] at hsub
    have h2 := le_of_abs_le hsub
    change D4 ctx ![1, 1, u₂, u₂] - D4 ctx ![1, 1, u₁, u₁] ≤ _ at h2
    linarith
  let g : ℝ → ℝ := fun u => 2 + 2 * u ^ 2 / (1 + u)
  have hg_diff : g u₂ - g u₁ = 2 * (u₂ - u₁) * (u₁ + u₂ + u₁ * u₂) / ((1 + u₁) * (1 + u₂)) := by
    dsimp only [g]; field_simp [(by linarith : (1 : ℝ) + u₁ ≠ 0), (by linarith : (1 : ℝ) + u₂ ≠ 0)]; ring
  have hg_nn : 0 ≤ g u₂ - g u₁ := by
    rw [hg_diff]; positivity
  have hg_le : g u₂ - g u₁ ≤ 2 * (u₂ - u₁) := by
    rw [hg_diff, div_le_iff₀ (by positivity : (0 : ℝ) < (1 + u₁) * (1 + u₂))]
    nlinarith [hu₁, hu₂, hu_le]
  have hf_eq1 : f4 ctx (y + c) = D4 ctx ![1, 1, u₁, u₁] - g u₁ := by
    rw [f4_eq ctx hyc]; dsimp only [g, u₁]
    have h1 : 2 * ((y + c)⁻¹) ^ 2 / (1 + (y + c)⁻¹) = 2 / ((y + c) * (1 + (y + c))) := by
      field_simp [hyc.ne', (by linarith : (1 : ℝ) + (y + c) ≠ 0), (by positivity : (1 : ℝ) + (y + c)⁻¹ ≠ 0)]; ring
    rw [h1]
  have hf_eq2 : f4 ctx y = D4 ctx ![1, 1, u₂, u₂] - g u₂ := by
    rw [f4_eq ctx hy]; dsimp only [g, u₂]
    have h1 : 2 * (y⁻¹) ^ 2 / (1 + y⁻¹) = 2 / (y * (1 + y)) := by
      field_simp [hy.ne', (by linarith : (1 : ℝ) + y ≠ 0), (by positivity : (1 : ℝ) + y⁻¹ ≠ 0)]; ring
    rw [h1]
  have h2du : 2 * (u₂ - u₁) ≤ 2 * c / y ^ 2 := by
    have : 2 * (c / y ^ 2) = 2 * c / y ^ 2 := by ring
    linarith
  rw [hf_eq1, hf_eq2, abs_le]
  constructor <;> linarith

private lemma f4_lip_symm (ctx : StarCtx) {x y : ℝ} (hx : 0 < x) (hy : 0 < y) :
    |f4 ctx x - f4 ctx y| ≤ 2 * |x - y| / (min x y) ^ 2 := by
  rcases le_total x y with hxy | hyx
  · rw [abs_sub_comm (f4 ctx x), abs_sub_comm x, abs_of_nonneg (sub_nonneg.mpr hxy), min_eq_left hxy]
    have := f4_lip ctx hx (sub_nonneg.mpr hxy)
    rwa [add_sub_cancel] at this
  · rw [abs_of_nonneg (sub_nonneg.mpr hyx), min_eq_right hyx]
    have := f4_lip ctx hy (sub_nonneg.mpr hyx)
    rwa [add_sub_cancel] at this

private def f4Tilde (ctx : StarCtx) (x : ℝ) : ℝ :=
  f4 ctx x + 16 * x ^ 2

private lemma f4_tilde_convexOn (ctx : StarCtx) :
    ConvexOn ℝ (Set.Icc (1 / 2 : ℝ) 3) (f4Tilde ctx) := by
  refine ⟨convex_Icc (1 / 2) 3, fun x hx y hy a b ha hb hab => ?_⟩
  have hx0 : 0 < x := by linarith [hx.1]
  have hy0 : 0 < y := by linarith [hy.1]
  let m : ℝ := a * x + b * y
  have hm_lo : (1 / 2 : ℝ) ≤ m := by dsimp only [m]; nlinarith [hx.1, hy.1]
  have hm0 : 0 < m := by linarith
  have hm_ne : a * x + b * y ≠ 0 := hm0.ne'
  -- Piece 1: `D4 ![1, 1, x⁻¹, x⁻¹]` is convex on `(0, ∞)`
  have hinv_conv : m⁻¹ ≤ a * x⁻¹ + b * y⁻¹ := by
    have hdiff : a * x⁻¹ + b * y⁻¹ - m⁻¹ = a * b * (x - y) ^ 2 / (x * y * m) := by
      dsimp only [m]
      field_simp [hx0.ne', hy0.ne', hm_ne]
      have : a = 1 - b := by linarith
      subst this; ring
    have hnn : 0 ≤ a * b * (x - y) ^ 2 / (x * y * m) := by positivity
    linarith
  have hD_conv : D4 ctx ![1, 1, m⁻¹, m⁻¹] ≤
      a * D4 ctx ![1, 1, x⁻¹, x⁻¹] + b * D4 ctx ![1, 1, y⁻¹, y⁻¹] := by
    have hm1 := D4_mono ctx (a := ![1, 1, m⁻¹, m⁻¹]) (b := ![1, 1, a * x⁻¹ + b * y⁻¹, a * x⁻¹ + b * y⁻¹])
      (fun i => by fin_cases i <;> simp [inv_pos.mpr hm0])
      (fun i => by fin_cases i <;> simp [hinv_conv])
    have hc := D4_convex ctx ![1, 1, x⁻¹, x⁻¹] ![1, 1, y⁻¹, y⁻¹]
      (fun i => by fin_cases i <;> simp [inv_nonneg.mpr hx0.le])
      (fun i => by fin_cases i <;> simp [inv_nonneg.mpr hy0.le]) hb (by linarith)
    have ha_eq : 1 - b = a := by linarith
    rw [ha_eq] at hc
    have hcomb : (fun i : Fin 4 => a * (![1, 1, x⁻¹, x⁻¹] : Fin 4 → ℝ) i + b * (![1, 1, y⁻¹, y⁻¹] : Fin 4 → ℝ) i) =
        ![1, 1, a * x⁻¹ + b * y⁻¹, a * x⁻¹ + b * y⁻¹] := by
      funext i; fin_cases i <;> simp [hab]
    rw [hcomb] at hc
    exact hm1.trans hc
  -- Piece 2: `16 * x ^ 2 - 2 / x` is convex on `[1/2, 3]`
  have h2_conv : 16 * m ^ 2 - 2 / m ≤ a * (16 * x ^ 2 - 2 / x) + b * (16 * y ^ 2 - 2 / y) := by
    have hid : a * (16 * x ^ 2 - 2 / x) + b * (16 * y ^ 2 - 2 / y) - (16 * m ^ 2 - 2 / m) =
        2 * a * b * (x - y) ^ 2 * (8 * x * y * m - 1) / (x * y * m) := by
      dsimp only [m]
      field_simp [hx0.ne', hy0.ne', hm_ne]
      have : a = 1 - b := by linarith
      subst this; ring
    have hxy4 : (1 / 4 : ℝ) ≤ x * y := by nlinarith [hx.1, hy.1]
    have h8 : 0 ≤ 8 * x * y * m - 1 := by nlinarith [hxy4, hm_lo]
    have hnn : 0 ≤ 2 * a * b * (x - y) ^ 2 * (8 * x * y * m - 1) / (x * y * m) := by positivity
    linarith
  -- Piece 3: `2 / (1 + x)` is convex on `[1/2, 3]`
  have h3_conv : 2 / (1 + m) ≤ a * (2 / (1 + x)) + b * (2 / (1 + y)) := by
    have hid : a * (2 / (1 + x)) + b * (2 / (1 + y)) - 2 / (1 + m) =
        2 * a * b * (x - y) ^ 2 / ((1 + x) * (1 + y) * (1 + m)) := by
      dsimp only [m]
      field_simp [(by linarith : (1 : ℝ) + x ≠ 0), (by linarith : (1 : ℝ) + y ≠ 0),
        (by linarith : (1 : ℝ) + (a * x + b * y) ≠ 0)]
      have : a = 1 - b := by linarith
      subst this; ring
    have hnn : 0 ≤ 2 * a * b * (x - y) ^ 2 / ((1 + x) * (1 + y) * (1 + m)) := by positivity
    linarith
  simp only [smul_eq_mul, f4Tilde]
  change f4 ctx m + 16 * m ^ 2 ≤ a * (f4 ctx x + 16 * x ^ 2) + b * (f4 ctx y + 16 * y ^ 2)
  rw [f4_eq_split ctx hm0, f4_eq_split ctx hx0, f4_eq_split ctx hy0]
  linarith

private lemma f4Tilde_slope_mono (ctx : StarCtx) {u v w : ℝ}
    (hu : (1 / 2 : ℝ) ≤ u) (huv : u < v) (hvw : v < w) (hw : w ≤ 3) :
    (f4Tilde ctx v - f4Tilde ctx u) / (v - u) ≤ (f4Tilde ctx w - f4Tilde ctx u) / (w - u) ∧
    (f4Tilde ctx w - f4Tilde ctx u) / (w - u) ≤ (f4Tilde ctx w - f4Tilde ctx v) / (w - v) := by
  have hconv := f4_tilde_convexOn ctx
  let a : ℝ := (w - v) / (w - u)
  let b : ℝ := (v - u) / (w - u)
  have hwu : 0 < w - u := by linarith
  have ha : 0 ≤ a := div_nonneg (by linarith) hwu.le
  have hb : 0 ≤ b := div_nonneg (by linarith) hwu.le
  have hab : a + b = 1 := by dsimp only [a, b]; field_simp [hwu.ne']; ring
  have hv_eq : a • u + b • w = v := by
    simp only [smul_eq_mul, a, b]; field_simp [hwu.ne']; ring
  have hineq := hconv.2 ⟨hu, by linarith⟩ ⟨by linarith, hw⟩ ha hb hab
  rw [hv_eq] at hineq
  simp only [smul_eq_mul, a, b] at hineq
  have hcross : (w - u) * f4Tilde ctx v ≤ (w - v) * f4Tilde ctx u + (v - u) * f4Tilde ctx w := by
    have := mul_le_mul_of_nonneg_left hineq hwu.le
    have hmul : (w - u) * ((w - v) / (w - u) * f4Tilde ctx u + (v - u) / (w - u) * f4Tilde ctx w) =
        (w - v) * f4Tilde ctx u + (v - u) * f4Tilde ctx w := by field_simp [hwu.ne']
    linarith
  constructor
  · rw [div_le_div_iff₀ (by linarith) hwu]; nlinarith
  · rw [div_le_div_iff₀ hwu (by linarith)]; nlinarith

private def f4_D_plus (ctx : StarCtx) : ℝ :=
  sInf ((fun h : ℝ => (f4Tilde ctx (1 + h) - f4Tilde ctx 1) / h) '' Set.Ioc (0 : ℝ) 1) - 32

private lemma f4Tilde_secant_eq (ctx : StarCtx) {h : ℝ} (hh : h ≠ 0) :
    (f4Tilde ctx (1 + h) - f4Tilde ctx 1) / h = f4 ctx (1 + h) / h + 32 + 16 * h := by
  unfold f4Tilde
  rw [f4_one ctx]
  field_simp [hh]; ring

private lemma f4_D_plus_nonneg (ctx : StarCtx) : 0 ≤ f4_D_plus ctx := by
  unfold f4_D_plus
  have hne : ((fun h : ℝ => (f4Tilde ctx (1 + h) - f4Tilde ctx 1) / h) '' Set.Ioc (0 : ℝ) 1).Nonempty :=
    ⟨_, ⟨1, ⟨zero_lt_one, le_refl 1⟩, rfl⟩⟩
  have hlb : 32 ≤ sInf ((fun h : ℝ => (f4Tilde ctx (1 + h) - f4Tilde ctx 1) / h) '' Set.Ioc (0 : ℝ) 1) := by
    refine le_csInf hne ?_
    rintro _ ⟨h, ⟨hh0, _⟩, rfl⟩
    dsimp only; rw [f4Tilde_secant_eq ctx hh0.ne']
    have hf := f4_nonneg ctx (by linarith : 0 < 1 + h)
    have hdiv : 0 ≤ f4 ctx (1 + h) / h := div_nonneg hf hh0.le
    linarith
  linarith

private lemma f4_ge_D_plus (ctx : StarCtx) {h : ℝ} (hh0 : 0 < h) (hh1 : h ≤ 1) :
    f4_D_plus ctx * h - 16 * h ^ 2 ≤ f4 ctx (1 + h) := by
  have hbdd : BddBelow ((fun t : ℝ => (f4Tilde ctx (1 + t) - f4Tilde ctx 1) / t) '' Set.Ioc (0 : ℝ) 1) := by
    refine ⟨32, ?_⟩; rintro _ ⟨t, ⟨ht0, _⟩, rfl⟩
    dsimp only; rw [f4Tilde_secant_eq ctx ht0.ne']
    linarith [div_nonneg (f4_nonneg ctx (by linarith : 0 < 1 + t)) ht0.le]
  have hle : f4_D_plus ctx + 32 ≤ (f4Tilde ctx (1 + h) - f4Tilde ctx 1) / h := by
    unfold f4_D_plus
    have := csInf_le hbdd ⟨h, ⟨hh0, hh1⟩, rfl⟩
    linarith
  rw [f4Tilde_secant_eq ctx hh0.ne'] at hle
  have hmul := mul_le_mul_of_nonneg_right hle hh0.le
  rw [add_mul, add_mul, add_mul, div_mul_cancel₀ _ hh0.ne'] at hmul
  linarith

private lemma f4_right_secant_tendsto (ctx : StarCtx) :
    Tendsto (fun h : ℝ => f4 ctx (1 + h) / h) (𝓝[>] (0 : ℝ)) (𝓝 (f4_D_plus ctx)) := by
  let S := (fun h : ℝ => (f4Tilde ctx (1 + h) - f4Tilde ctx 1) / h) '' Set.Ioc (0 : ℝ) 1
  have hne : S.Nonempty := ⟨_, ⟨1, ⟨zero_lt_one, le_refl 1⟩, rfl⟩⟩
  have hbdd : BddBelow S := by
    refine ⟨32, ?_⟩; rintro _ ⟨t, ⟨ht0, _⟩, rfl⟩
    dsimp only; rw [f4Tilde_secant_eq ctx ht0.ne']
    linarith [div_nonneg (f4_nonneg ctx (by linarith : 0 < 1 + t)) ht0.le]
  have htend_tilde : Tendsto (fun h : ℝ => (f4Tilde ctx (1 + h) - f4Tilde ctx 1) / h)
      (𝓝[>] (0 : ℝ)) (𝓝 (sInf S)) := by
    rw [Metric.tendsto_nhds]
    intro ε hε
    obtain ⟨_, ⟨h₀, ⟨hh₀0, hh₀1⟩, rfl⟩, hlt⟩ := Real.lt_sInf_add_pos hne hε
    filter_upwards [Ioo_mem_nhdsGT hh₀0] with h ⟨hh0, hlt0⟩
    have hh1 : h ≤ 1 := le_trans hlt0.le hh₀1
    have hlow : sInf S ≤ (f4Tilde ctx (1 + h) - f4Tilde ctx 1) / h :=
      csInf_le hbdd ⟨h, ⟨hh0, hh1⟩, rfl⟩
    have hmono := (f4Tilde_slope_mono ctx (u := 1) (v := 1 + h) (w := 1 + h₀)
      (by norm_num) (by linarith) (by linarith) (by linarith)).1
    have hsub1 : (1 + h) - 1 = h := by ring
    have hsub2 : (1 + h₀) - 1 = h₀ := by ring
    rw [hsub1, hsub2] at hmono
    rw [Real.dist_eq, abs_lt]; constructor <;> linarith
  have hid0 : Tendsto (fun h : ℝ => h) (𝓝[>] (0 : ℝ)) (𝓝 (0 : ℝ)) :=
    tendsto_nhdsWithin_of_tendsto_nhds tendsto_id
  have hlin : Tendsto (fun h : ℝ => (32 : ℝ) + 16 * h) (𝓝[>] (0 : ℝ)) (𝓝 (32 : ℝ)) := by
    simpa using (tendsto_const_nhds (x := (32 : ℝ))).add (hid0.const_mul 16)
  have hdiff := htend_tilde.sub hlin
  refine hdiff.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with h (hh : 0 < h)
  rw [f4Tilde_secant_eq ctx hh.ne']; ring

private lemma f4_secant_lower (ctx : StarCtx) {α β : ℝ}
    (hα : 1 ≤ α) (hαβ : α ≤ β) (hβ : β ≤ 3) :
    -16 * ((β - 1) + (α - 1)) * (β - α) ≤ f4 ctx β - f4 ctx α := by
  rcases eq_or_lt_of_le hαβ with rfl | hlt
  · simp
  rcases eq_or_lt_of_le hα with rfl | hα1
  · rw [f4_one ctx, sub_zero]
    have hnn : 0 ≤ f4 ctx β := f4_nonneg ctx (by linarith)
    nlinarith [sq_nonneg (β - 1)]
  have hmono := f4Tilde_slope_mono ctx (u := 1) (v := α) (w := β) (by norm_num) hα1 hlt hβ
  have hsec1 : 32 ≤ (f4Tilde ctx α - f4Tilde ctx 1) / (α - 1) := by
    have h1 : (f4Tilde ctx α - f4Tilde ctx 1) / (α - 1) =
        (f4Tilde ctx (1 + (α - 1)) - f4Tilde ctx 1) / (α - 1) := by congr 2; ring
    rw [h1, f4Tilde_secant_eq ctx (by linarith : α - 1 ≠ 0)]
    have : 0 ≤ f4 ctx (1 + (α - 1)) / (α - 1) :=
      div_nonneg (f4_nonneg ctx (by linarith)) (by linarith)
    linarith
  have hsec2 : 32 ≤ (f4Tilde ctx β - f4Tilde ctx α) / (β - α) :=
    le_trans hsec1 (le_trans hmono.1 hmono.2)
  have hmul := (le_div_iff₀ (by linarith : 0 < β - α)).mp hsec2
  unfold f4Tilde at hmul
  nlinarith

private lemma f4_ray_dom_bound (ctx : StarCtx) {ε : ℝ} (hε : 0 < ε) (hε4 : ε ≤ 1 / 4)
    {ε' t : ℝ} (hε' : 0 < ε') (hε'1 : ε' ≤ 1) (ht : 0 < t) :
    let x : ℝ := 1 + ε
    let a : Fin 4 → ℝ := ![1, 1, x⁻¹, x⁻¹]
    ‖ΘStar ctx (by omega : 2 < 4) id (fun i => (![ε', ε', 1, 1] : Fin 4 → ℝ) i + t * (a i)⁻¹) -
      ΘStar ctx (by omega : 2 < 4) id (fun i => (![1, 1, ε', ε'] : Fin 4 → ℝ) i + t * (a i)⁻¹)‖ ≤
      if t ≤ 1 then 2 else 34 * (t ^ 2)⁻¹ := by
  intro x a
  have hx1 : 1 < x := by dsimp only [x]; linarith
  have hx54 : x ≤ 5 / 4 := by dsimp only [x]; linarith
  have hx0 : 0 < x := by linarith
  have h1 : (fun i : Fin 4 => (![ε', ε', 1, 1] : Fin 4 → ℝ) i + t * (a i)⁻¹) =
      fun i => (ε' + t) * (![1, 1, (1 + t * x) / (ε' + t), (1 + t * x) / (ε' + t)] : Fin 4 → ℝ) i := by
    funext i; fin_cases i <;> simp [a, mul_div_cancel₀ _ (by linarith : ε' + t ≠ 0)]
  have h2 : (fun i : Fin 4 => (![1, 1, ε', ε'] : Fin 4 → ℝ) i + t * (a i)⁻¹) =
      fun i => (1 + t) * (![1, 1, (ε' + t * x) / (1 + t), (ε' + t * x) / (1 + t)] : Fin 4 → ℝ) i := by
    funext i; fin_cases i <;> simp [a, mul_div_cancel₀ _ (by linarith : 1 + t ≠ 0)]
  have hr1_pos : 0 < (1 + t * x) / (ε' + t) := by positivity
  have hr2_pos : 0 < (ε' + t * x) / (1 + t) := by positivity
  rw [h1, h2,
    ΘStar_scale ctx (by omega) id _ (fun i => by fin_cases i <;> simp [hr1_pos]) (by linarith),
    ΘStar_scale ctx (by omega) id _ (fun i => by fin_cases i <;> simp [hr2_pos]) (by linarith),
    Real.norm_eq_abs]
  change |(ε' + t)⁻¹ * f4 ctx ((1 + t * x) / (ε' + t)) -
    (1 + t)⁻¹ * f4 ctx ((ε' + t * x) / (1 + t))| ≤ _
  split_ifs with ht1
  · have h1_nn : 0 ≤ (ε' + t)⁻¹ * f4 ctx ((1 + t * x) / (ε' + t)) :=
      mul_nonneg (by positivity) (f4_nonneg ctx hr1_pos)
    have h1_le : (ε' + t)⁻¹ * f4 ctx ((1 + t * x) / (ε' + t)) ≤ 2 := by
      calc (ε' + t)⁻¹ * f4 ctx ((1 + t * x) / (ε' + t))
          ≤ (ε' + t)⁻¹ * (2 / (1 + (1 + t * x) / (ε' + t))) :=
            mul_le_mul_of_nonneg_left (f4_le ctx hr1_pos) (by positivity)
        _ = 2 / (ε' + t + 1 + t * x) := by field_simp [(by linarith : ε' + t ≠ 0)]; ring
        _ ≤ 2 / 1 := div_le_div_of_nonneg_left (by norm_num) one_pos (by nlinarith)
        _ = 2 := by norm_num
    have h2_nn : 0 ≤ (1 + t)⁻¹ * f4 ctx ((ε' + t * x) / (1 + t)) :=
      mul_nonneg (by positivity) (f4_nonneg ctx hr2_pos)
    have h2_le : (1 + t)⁻¹ * f4 ctx ((ε' + t * x) / (1 + t)) ≤ 2 := by
      calc (1 + t)⁻¹ * f4 ctx ((ε' + t * x) / (1 + t))
          ≤ (1 + t)⁻¹ * (2 / (1 + (ε' + t * x) / (1 + t))) :=
            mul_le_mul_of_nonneg_left (f4_le ctx hr2_pos) (by positivity)
        _ = 2 / (1 + t + ε' + t * x) := by field_simp [(by linarith : 1 + t ≠ 0)]; ring
        _ ≤ 2 / 1 := div_le_div_of_nonneg_left (by norm_num) one_pos (by nlinarith)
        _ = 2 := by norm_num
    rw [abs_le]; constructor <;> linarith
  · push Not at ht1
    let r₁ := (1 + t * x) / (ε' + t)
    let r₂ := (ε' + t * x) / (1 + t)
    have hr1_ge : 1 ≤ r₁ := by dsimp only [r₁]; rw [one_le_div (by linarith)]; nlinarith
    have hr2_ge : (1 / 2 : ℝ) ≤ r₂ := by dsimp only [r₂]; rw [le_div_iff₀ (by linarith)]; nlinarith
    have hfr1_le : f4 ctx r₁ ≤ 2 := le_trans (f4_le ctx hr1_pos) (by rw [div_le_iff₀ (by linarith)]; linarith)
    have hfr2_le : f4 ctx r₂ ≤ 2 := le_trans (f4_le ctx hr2_pos) (by rw [div_le_iff₀ (by linarith)]; linarith)
    have hdr1 : |r₁ - x| ≤ 3 / t := by
      have hdiff : r₁ - x = (1 - ε' * x) / (ε' + t) := by dsimp only [r₁]; field_simp [(by linarith : ε' + t ≠ 0)]; ring
      rw [hdiff, abs_div, abs_of_pos (by linarith : 0 < ε' + t)]
      calc |1 - ε' * x| / (ε' + t) ≤ 3 / (ε' + t) := by
            refine div_le_div_of_nonneg_right ?_ (by linarith)
            rw [abs_le]; constructor <;> nlinarith
        _ ≤ 3 / t := div_le_div_of_nonneg_left (by norm_num) ht (by linarith)
    have hdr2 : |r₂ - x| ≤ 3 / t := by
      have hdiff : r₂ - x = (ε' - x) / (1 + t) := by dsimp only [r₂]; field_simp [(by linarith : 1 + t ≠ 0)]; ring
      rw [hdiff, abs_div, abs_of_pos (by linarith : 0 < 1 + t)]
      calc |ε' - x| / (1 + t) ≤ 3 / (1 + t) := by
            refine div_le_div_of_nonneg_right ?_ (by linarith)
            rw [abs_le]; constructor <;> linarith
        _ ≤ 3 / t := div_le_div_of_nonneg_left (by norm_num) ht (by linarith)
    have hlip1 : |f4 ctx r₁ - f4 ctx x| ≤ 6 / t := by
      have h1' := f4_lip_symm ctx hr1_pos hx0
      have hmin : (1 : ℝ) ≤ min r₁ x := le_min hr1_ge hx1.le
      calc |f4 ctx r₁ - f4 ctx x| ≤ 2 * |r₁ - x| / (min r₁ x) ^ 2 := h1'
        _ ≤ 2 * (3 / t) / 1 ^ 2 := div_le_div₀ (by positivity) (by linarith) (by positivity) (by nlinarith)
        _ = 6 / t := by ring
    have hlip2 : |f4 ctx r₂ - f4 ctx x| ≤ 24 / t := by
      have h1' := f4_lip_symm ctx hr2_pos hx0
      have hmin : (1 / 2 : ℝ) ≤ min r₂ x := le_min hr2_ge (by linarith)
      calc |f4 ctx r₂ - f4 ctx x| ≤ 2 * |r₂ - x| / (min r₂ x) ^ 2 := h1'
        _ ≤ 2 * (3 / t) / (1 / 2 : ℝ) ^ 2 := div_le_div₀ (by positivity) (by linarith) (by norm_num) (by nlinarith)
        _ = 24 / t := by ring
    have hc1 : |(ε' + t)⁻¹ - t⁻¹| ≤ (t ^ 2)⁻¹ := by
      have hdiff : (ε' + t)⁻¹ - t⁻¹ = -(ε' / (t * (ε' + t))) := by field_simp [ht.ne', (by linarith : ε' + t ≠ 0)]; ring
      rw [hdiff, abs_neg, abs_of_pos (by positivity), inv_eq_one_div, div_le_div_iff₀ (by positivity) (by positivity)]
      nlinarith
    have hc2 : |(1 + t)⁻¹ - t⁻¹| ≤ (t ^ 2)⁻¹ := by
      have hdiff : (1 + t)⁻¹ - t⁻¹ = -(1 / (t * (1 + t))) := by field_simp [ht.ne', (by linarith : 1 + t ≠ 0)]; ring
      rw [hdiff, abs_neg, abs_of_pos (by positivity), inv_eq_one_div, div_le_div_iff₀ (by positivity) (by positivity)]
      nlinarith
    have ht1_b : |(ε' + t)⁻¹ * f4 ctx r₁ - t⁻¹ * f4 ctx x| ≤ 8 * (t ^ 2)⁻¹ := by
      have htri : (ε' + t)⁻¹ * f4 ctx r₁ - t⁻¹ * f4 ctx x =
          ((ε' + t)⁻¹ - t⁻¹) * f4 ctx r₁ + t⁻¹ * (f4 ctx r₁ - f4 ctx x) := by ring
      rw [htri]
      calc |((ε' + t)⁻¹ - t⁻¹) * f4 ctx r₁ + t⁻¹ * (f4 ctx r₁ - f4 ctx x)|
          ≤ |((ε' + t)⁻¹ - t⁻¹) * f4 ctx r₁| + |t⁻¹ * (f4 ctx r₁ - f4 ctx x)| := abs_add_le _ _
        _ = |(ε' + t)⁻¹ - t⁻¹| * f4 ctx r₁ + t⁻¹ * |f4 ctx r₁ - f4 ctx x| := by
          rw [abs_mul, abs_mul, abs_of_nonneg (f4_nonneg ctx hr1_pos), abs_of_pos (inv_pos.mpr ht)]
        _ ≤ (t ^ 2)⁻¹ * 2 + t⁻¹ * (6 / t) :=
          add_le_add (mul_le_mul hc1 hfr1_le (f4_nonneg ctx hr1_pos) (by positivity))
            (mul_le_mul_of_nonneg_left hlip1 (by positivity))
        _ = 8 * (t ^ 2)⁻¹ := by field_simp [ht.ne']; ring
    have ht2_b : |(1 + t)⁻¹ * f4 ctx r₂ - t⁻¹ * f4 ctx x| ≤ 26 * (t ^ 2)⁻¹ := by
      have htri : (1 + t)⁻¹ * f4 ctx r₂ - t⁻¹ * f4 ctx x =
          ((1 + t)⁻¹ - t⁻¹) * f4 ctx r₂ + t⁻¹ * (f4 ctx r₂ - f4 ctx x) := by ring
      rw [htri]
      calc |((1 + t)⁻¹ - t⁻¹) * f4 ctx r₂ + t⁻¹ * (f4 ctx r₂ - f4 ctx x)|
          ≤ |((1 + t)⁻¹ - t⁻¹) * f4 ctx r₂| + |t⁻¹ * (f4 ctx r₂ - f4 ctx x)| := abs_add_le _ _
        _ = |(1 + t)⁻¹ - t⁻¹| * f4 ctx r₂ + t⁻¹ * |f4 ctx r₂ - f4 ctx x| := by
          rw [abs_mul, abs_mul, abs_of_nonneg (f4_nonneg ctx hr2_pos), abs_of_pos (inv_pos.mpr ht)]
        _ ≤ (t ^ 2)⁻¹ * 2 + t⁻¹ * (24 / t) :=
          add_le_add (mul_le_mul hc2 hfr2_le (f4_nonneg ctx hr2_pos) (by positivity))
            (mul_le_mul_of_nonneg_left hlip2 (by positivity))
        _ = 26 * (t ^ 2)⁻¹ := by field_simp [ht.ne']; ring
    have hsub_tri : (ε' + t)⁻¹ * f4 ctx r₁ - (1 + t)⁻¹ * f4 ctx r₂ =
        ((ε' + t)⁻¹ * f4 ctx r₁ - t⁻¹ * f4 ctx x) - ((1 + t)⁻¹ * f4 ctx r₂ - t⁻¹ * f4 ctx x) := by ring
    rw [hsub_tri]
    calc |((ε' + t)⁻¹ * f4 ctx r₁ - t⁻¹ * f4 ctx x) - ((1 + t)⁻¹ * f4 ctx r₂ - t⁻¹ * f4 ctx x)|
        ≤ |(ε' + t)⁻¹ * f4 ctx r₁ - t⁻¹ * f4 ctx x| + |(1 + t)⁻¹ * f4 ctx r₂ - t⁻¹ * f4 ctx x| := abs_sub _ _
      _ ≤ 8 * (t ^ 2)⁻¹ + 26 * (t ^ 2)⁻¹ := add_le_add ht1_b ht2_b
      _ = 34 * (t ^ 2)⁻¹ := by ring

private lemma f4_ray_int_eval (ctx : StarCtx) {ε : ℝ} (hε : 0 < ε) (hε4 : ε ≤ 1 / 4)
    {ε' : ℝ} (hε' : 0 < ε') (hε'1 : ε' ≤ 1)
    (G : (Fin 4 → ℝ) → ℝ)
    (hG_scale : ∀ (s : Fin 4 → ℝ), (∀ i, 0 < s i) → ∀ lam : ℝ, 0 < lam →
      G (fun i => lam * s i) = G s - ΔStar ctx (by omega : 2 < 4) id ![1, 1, (1 + ε)⁻¹, (1 + ε)⁻¹] * Real.log lam)
    (hG_cont : ContinuousOn G { s : Fin 4 → ℝ | ∀ i, 0 < s i })
    (hG_ray : ∀ (s : Fin 4 → ℝ), (∀ i, 0 < s i) → ∀ T : ℝ, 0 ≤ T →
      G (fun i => s i + T * ((![1, 1, (1 + ε)⁻¹, (1 + ε)⁻¹] : Fin 4 → ℝ) i)⁻¹) - G s =
        -(∫ t in (0 : ℝ)..T, ΘStar ctx (by omega : 2 < 4) id (fun i => s i + t * ((![1, 1, (1 + ε)⁻¹, (1 + ε)⁻¹] : Fin 4 → ℝ) i)⁻¹))) :
    let a : Fin 4 → ℝ := ![1, 1, (1 + ε)⁻¹, (1 + ε)⁻¹]
    let F (t : ℝ) : ℝ :=
      ΘStar ctx (by omega : 2 < 4) id (fun i => (![ε', ε', 1, 1] : Fin 4 → ℝ) i + t * (a i)⁻¹) -
      ΘStar ctx (by omega : 2 < 4) id (fun i => (![1, 1, ε', ε'] : Fin 4 → ℝ) i + t * (a i)⁻¹)
    ContinuousOn F (Set.Ioi (0 : ℝ)) ∧
    (∫ t in Set.Ioi (0 : ℝ), F t) =
      G ![ε', ε', 1, 1] -
      G ![1, 1, ε', ε'] := by
  intro a F
  have hx0 : 0 < 1 + ε := by linarith
  have ha : ∀ i : Fin 4, 0 < a i := fun i => by fin_cases i <;> simp [a, inv_pos.mpr hx0]
  have hF_cont : ContinuousOn F (Set.Ioi (0 : ℝ)) := by
    have hθ := ΘStar_continuousOn ctx (by omega : 2 < 4) id Function.injective_id
    have h1 : ContinuousOn (fun t : ℝ => ΘStar ctx (by omega : 2 < 4) id (fun i => (![ε', ε', 1, 1] : Fin 4 → ℝ) i + t * (a i)⁻¹))
        (Set.Ioi (0 : ℝ)) :=
      hθ.comp (continuous_pi fun i => continuous_const.add (continuous_id.mul continuous_const)).continuousOn
        fun t ht i => by
          have ht0 : 0 < t := ht
          have hti : 0 < (![ε', ε', 1, 1] : Fin 4 → ℝ) i := by fin_cases i <;> simp [hε']
          have hai : 0 < (a i)⁻¹ := inv_pos.mpr (ha i)
          exact add_pos hti (mul_pos ht0 hai)
    have h2 : ContinuousOn (fun t : ℝ => ΘStar ctx (by omega : 2 < 4) id (fun i => (![1, 1, ε', ε'] : Fin 4 → ℝ) i + t * (a i)⁻¹))
        (Set.Ioi (0 : ℝ)) :=
      hθ.comp (continuous_pi fun i => continuous_const.add (continuous_id.mul continuous_const)).continuousOn
        fun t ht i => by
          have ht0 : 0 < t := ht
          have hti : 0 < (![1, 1, ε', ε'] : Fin 4 → ℝ) i := by fin_cases i <;> simp [hε']
          have hai : 0 < (a i)⁻¹ := inv_pos.mpr (ha i)
          exact add_pos hti (mul_pos ht0 hai)
    exact h1.sub h2
  refine ⟨hF_cont, ?_⟩
  have hF_int : MeasureTheory.IntegrableOn F (Set.Ioi (0 : ℝ)) MeasureTheory.volume := by
    refine (integrableOn_step_inv_sq_Ioi 2 34).mono' (hF_cont.aestronglyMeasurable measurableSet_Ioi) ?_
    filter_upwards [MeasureTheory.ae_restrict_mem measurableSet_Ioi] with t ht
    exact f4_ray_dom_bound ctx hε hε4 hε' hε'1 ht
  have hlim_int := MeasureTheory.intervalIntegral_tendsto_integral_Ioi (a := (0 : ℝ)) hF_int tendsto_id
  have hlim_rhs : Tendsto (fun T : ℝ =>
      (G ![ε', ε', 1, 1] - G ![1, 1, ε', ε']) -
      (G (fun i => (![ε', ε', 1, 1] : Fin 4 → ℝ) i + T * (a i)⁻¹) -
       G (fun i => (![1, 1, ε', ε'] : Fin 4 → ℝ) i + T * (a i)⁻¹)))
      atTop (𝓝 (G ![ε', ε', 1, 1] -
        G ![1, 1, ε', ε'])) := by
    have hopen_pos : IsOpen { s : Fin 4 → ℝ | ∀ i, 0 < s i } := by
      have hset : { s : Fin 4 → ℝ | ∀ i, 0 < s i } = ⋂ i : Fin 4, { s : Fin 4 → ℝ | 0 < s i } := by
        ext s; simp
      rw [hset]
      exact isOpen_iInter_of_finite fun i => isOpen_lt continuous_const (continuous_apply i)
    have hGcont := hG_cont.continuousAt
      (hopen_pos.mem_nhds fun i => inv_pos.mpr (ha i))
    have ht1 : Tendsto (fun T : ℝ => fun i : Fin 4 => T⁻¹ * (![ε', ε', 1, 1] : Fin 4 → ℝ) i + (a i)⁻¹)
        atTop (𝓝 (fun i => (a i)⁻¹)) :=
      tendsto_pi_nhds.mpr fun i => by simpa using ((tendsto_inv_atTop_zero (𝕜 := ℝ)).mul_const _).add_const (a i)⁻¹
    have ht2 : Tendsto (fun T : ℝ => fun i : Fin 4 => T⁻¹ * (![1, 1, ε', ε'] : Fin 4 → ℝ) i + (a i)⁻¹)
        atTop (𝓝 (fun i => (a i)⁻¹)) :=
      tendsto_pi_nhds.mpr fun i => by simpa using ((tendsto_inv_atTop_zero (𝕜 := ℝ)).mul_const _).add_const (a i)⁻¹
    have hdiff0 : Tendsto (fun T : ℝ =>
        G (fun i => T⁻¹ * (![ε', ε', 1, 1] : Fin 4 → ℝ) i + (a i)⁻¹) -
        G (fun i => T⁻¹ * (![1, 1, ε', ε'] : Fin 4 → ℝ) i + (a i)⁻¹))
        atTop (𝓝 0) := by
      simpa only [sub_self, Function.comp_apply] using (hGcont.tendsto.comp ht1).sub (hGcont.tendsto.comp ht2)
    have hmain := (tendsto_const_nhds (x := G ![ε', ε', 1, 1] -
      G ![1, 1, ε', ε'])).sub hdiff0
    rw [sub_zero] at hmain
    refine hmain.congr' ?_
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with T (hT : 0 < T)
    have hs1 : (fun i : Fin 4 => (![ε', ε', 1, 1] : Fin 4 → ℝ) i + T * (a i)⁻¹) =
        fun i => T * (T⁻¹ * (![ε', ε', 1, 1] : Fin 4 → ℝ) i + (a i)⁻¹) := by
      funext i; field_simp [hT.ne']
    have hs2 : (fun i : Fin 4 => (![1, 1, ε', ε'] : Fin 4 → ℝ) i + T * (a i)⁻¹) =
        fun i => T * (T⁻¹ * (![1, 1, ε', ε'] : Fin 4 → ℝ) i + (a i)⁻¹) := by
      funext i; field_simp [hT.ne']
    have hp1 : ∀ i : Fin 4, 0 < T⁻¹ * (![ε', ε', 1, 1] : Fin 4 → ℝ) i + (a i)⁻¹ := fun i => by
      have hti : 0 < (![ε', ε', 1, 1] : Fin 4 → ℝ) i := by fin_cases i <;> simp [hε']
      exact add_pos (mul_pos (inv_pos.mpr hT) hti) (inv_pos.mpr (ha i))
    have hp2 : ∀ i : Fin 4, 0 < T⁻¹ * (![1, 1, ε', ε'] : Fin 4 → ℝ) i + (a i)⁻¹ := fun i => by
      have hti : 0 < (![1, 1, ε', ε'] : Fin 4 → ℝ) i := by fin_cases i <;> simp [hε']
      exact add_pos (mul_pos (inv_pos.mpr hT) hti) (inv_pos.mpr (ha i))
    rw [hs1, hs2,
      hG_scale _ hp1 T hT,
      hG_scale _ hp2 T hT]
    ring
  have heq_ev : (fun T : ℝ => ∫ t in (0 : ℝ)..T, F t) =ᶠ[atTop]
      fun T : ℝ =>
        (G ![ε', ε', 1, 1] - G ![1, 1, ε', ε']) -
        (G (fun i => (![ε', ε', 1, 1] : Fin 4 → ℝ) i + T * (a i)⁻¹) -
         G (fun i => (![1, 1, ε', ε'] : Fin 4 → ℝ) i + T * (a i)⁻¹)) := by
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with T (hT : 0 < T)
    have hray1 := hG_ray ![ε', ε', 1, 1] (fun i => by fin_cases i <;> simp [hε']) T hT.le
    have hray2 := hG_ray ![1, 1, ε', ε'] (fun i => by fin_cases i <;> simp [hε']) T hT.le
    have hi1 : IntervalIntegrable (fun t => ΘStar ctx (by omega : 2 < 4) id (fun i => (![ε', ε', 1, 1] : Fin 4 → ℝ) i + t * (a i)⁻¹))
        MeasureTheory.volume 0 T := by
      refine ((ΘStar_continuousOn ctx (by omega : 2 < 4) id Function.injective_id).comp
        (continuous_pi fun i => continuous_const.add (continuous_id.mul continuous_const)).continuousOn
        fun t ht i => ?_).intervalIntegrable_of_Icc hT.le
      have hti : 0 < (![ε', ε', 1, 1] : Fin 4 → ℝ) i := by fin_cases i <;> simp [hε']
      have htn : 0 ≤ t * (a i)⁻¹ := mul_nonneg ht.1 (inv_nonneg.mpr (ha i).le)
      exact add_pos_of_pos_of_nonneg hti htn
    have hi2 : IntervalIntegrable (fun t => ΘStar ctx (by omega : 2 < 4) id (fun i => (![1, 1, ε', ε'] : Fin 4 → ℝ) i + t * (a i)⁻¹))
        MeasureTheory.volume 0 T := by
      refine ((ΘStar_continuousOn ctx (by omega : 2 < 4) id Function.injective_id).comp
        (continuous_pi fun i => continuous_const.add (continuous_id.mul continuous_const)).continuousOn
        fun t ht i => ?_).intervalIntegrable_of_Icc hT.le
      have hti : 0 < (![1, 1, ε', ε'] : Fin 4 → ℝ) i := by fin_cases i <;> simp [hε']
      have htn : 0 ≤ t * (a i)⁻¹ := mul_nonneg ht.1 (inv_nonneg.mpr (ha i).le)
      exact add_pos_of_pos_of_nonneg hti htn
    dsimp only [F]
    rw [intervalIntegral.integral_sub hi1 hi2]
    linarith
  exact tendsto_nhds_unique hlim_int (hlim_rhs.congr' heq_ev.symm)

private lemma f4_ray_int_bound (ctx : StarCtx) :
    ∃ K₀ : ℝ, 0 < K₀ ∧ ∀ {ε : ℝ}, 0 < ε → ε ≤ 1 / 4 →
      MeasureTheory.IntegrableOn
        (fun t : ℝ => (f4 ctx (1 + ε + t⁻¹) - (1 + ε)⁻¹ * f4 ctx ((1 + t⁻¹) / (1 + ε))) / t)
        (Set.Ioi (0 : ℝ)) MeasureTheory.volume ∧
      (∫ t in Set.Ioi (0 : ℝ),
        (f4 ctx (1 + ε + t⁻¹) - (1 + ε)⁻¹ * f4 ctx ((1 + t⁻¹) / (1 + ε))) / t) ≤
        K₀ * f4 ctx (1 + ε) := by
  obtain ⟨K_rig, hK_pos, hK_spec⟩ := SimpleOmega94.kstar_upper_and_rigidity.2.2.1 4 (by omega : 2 < 4)
  refine ⟨2 * K_rig (1 / 3) + 3, by linarith [hK_pos (1 / 3) (by norm_num) (by norm_num)], ?_⟩
  intro ε hε hε4
  let x : ℝ := 1 + ε
  have hx1 : 1 < x := by dsimp only [x]; linarith
  have hx54 : x ≤ 5 / 4 := by dsimp only [x]; linarith
  have hx0 : 0 < x := by linarith
  let b : ℝ := x⁻¹
  have hb0 : 0 < b := inv_pos.mpr hx0
  have hb45 : 4 / 5 ≤ b := by dsimp only [b]; rw [le_inv_comm₀ (by norm_num) hx0]; linarith
  have hb1 : b < 1 := inv_lt_one_of_one_lt₀ hx1
  let a : Fin 4 → ℝ := ![1, 1, b, b]
  have ha : ∀ i : Fin 4, 0 < a i := fun i => by fin_cases i <;> simp [a, hb0]
  obtain ⟨H, hH_eq, hH_scale, hH_dist⟩ := starPrice4_some ctx ha
  have hH_dist_pos : ∀ i j : Fin 4, i ≠ j → 0 < Price.dist (some H) i j := fun i j hij => by
    rw [hH_dist i j hij]; linarith [ha i, ha j]
  obtain ⟨P_prof, c_asymp, β, hPlim, _hPindep, _hPmono, hPcont, _hPscale, _hPeval, _hPdiag, _h2b, h2c, h2d, h2e⟩ :=
    hK_spec ctx.F H hH_dist_pos
  have hsym_eval : ∀ (σ : Equiv.Perm (Fin 4)), a ∘ σ = a →
      ∀ X : MME.TensorObj ctx.F 4, X.t ≠ 0 →
        Price.eval (some H) (relabelObj ctx.F σ X) = Price.eval (some H) X := by
    intro σ hσ X hX
    rw [← hH_eq]; unfold starPrice4
    rw [← ctx.X.price_relabel (by omega) (by omega) σ _ X hX]
    have hcomp : (fun i : Fin 4 => ctx.ray i (a i)) ∘ σ = fun i => ctx.ray (σ i) (a i) := by
      funext i; simp only [Function.comp_apply]; rw [← congrFun hσ i]; rfl
    rw [hcomp]
    exact ctx.hSymm (by omega) σ id a (fun i => (ha i).le) X hX
  have hsym23 : ∀ (t : Fin 4 → ℝ), (∀ j, 0 < t j) →
      c_asymp 0 1 (t ∘ (Equiv.swap (2 : Fin 4) 3)) = c_asymp 0 1 t := fun t ht => by
    have h23 := (h2d (Equiv.swap (2 : Fin 4) 3) (hsym_eval _ (by funext i; fin_cases i <;> simp [a, Equiv.swap_apply_def]))).2
      0 1 (by decide) t ht
    simpa only [Equiv.swap_apply_of_ne_of_ne (by decide : (0 : Fin 4) ≠ 2) (by decide : (0 : Fin 4) ≠ 3),
      Equiv.swap_apply_of_ne_of_ne (by decide : (1 : Fin 4) ≠ 2) (by decide : (1 : Fin 4) ≠ 3),
      Equiv.symm_swap] using h23
  have hsym01 : ∀ (t : Fin 4 → ℝ), (∀ j, 0 < t j) →
      c_asymp 2 3 (t ∘ (Equiv.swap (0 : Fin 4) 1)) = c_asymp 2 3 t := fun t ht => by
    have h01 := (h2d (Equiv.swap (0 : Fin 4) 1) (hsym_eval _ (by funext i; fin_cases i <;> simp [a, Equiv.swap_apply_def]))).2
      2 3 (by decide) t ht
    simpa only [Equiv.swap_apply_of_ne_of_ne (by decide : (2 : Fin 4) ≠ 0) (by decide : (2 : Fin 4) ≠ 1),
      Equiv.swap_apply_of_ne_of_ne (by decide : (3 : Fin 4) ≠ 0) (by decide : (3 : Fin 4) ≠ 1),
      Equiv.symm_swap] using h01
  obtain ⟨G, hG_scale, hG_cont, hG_ray, hG_lim23, hG_lim01⟩ := star4_singular_integral_exists ctx hb0
  have hlim23 := hG_lim23 H hH_eq P_prof c_asymp β
    hPlim (hPcont 0) (h2c 0 1 (by decide)).1 (h2c 0 1 (by decide)).2.1
    (h2c 0 1 (by decide)).2.2.2.2.1 (h2c 1 0 (by decide)).2.2.2.2.2.1
    (h2c 1 0 (by decide)).2.2.2.2.2.2 (h2c 0 1 (by decide)).2.2.2.2.2.2 hsym23
  have hlim01 := hG_lim01 H hH_eq P_prof c_asymp β
    hPlim (hPcont 2) (h2c 2 3 (by decide)).1 (h2c 2 3 (by decide)).2.1
    (h2c 2 3 (by decide)).2.2.2.2.1 (h2c 3 2 (by decide)).2.2.2.2.2.1
    (h2c 3 2 (by decide)).2.2.2.2.2.2 (h2c 2 3 (by decide)).2.2.2.2.2.2 hsym01
  let F (ε' t : ℝ) : ℝ :=
    ΘStar ctx (by omega : 2 < 4) id (fun i => (![ε', ε', 1, 1] : Fin 4 → ℝ) i + t * (a i)⁻¹) -
    ΘStar ctx (by omega : 2 < 4) id (fun i => (![1, 1, ε', ε'] : Fin 4 → ℝ) i + t * (a i)⁻¹)
  let g (t : ℝ) : ℝ := (f4 ctx (x + t⁻¹) - x⁻¹ * f4 ctx ((1 + t⁻¹) / x)) / t
  have hF_pw : ∀ t ∈ Set.Ioi (0 : ℝ), Tendsto (fun ε' => F ε' t) (𝓝[>] (0 : ℝ)) (𝓝 (g t)) := by
    intro t ht
    rw [Set.mem_Ioi] at ht
    have hid0 : Tendsto (fun ε' : ℝ => ε') (𝓝[>] (0 : ℝ)) (𝓝 (0 : ℝ)) :=
      tendsto_nhdsWithin_of_tendsto_nhds tendsto_id
    have ht1_arg : Tendsto (fun ε' : ℝ => (1 + t * x) / (ε' + t)) (𝓝[>] (0 : ℝ)) (𝓝 (x + t⁻¹)) := by
      have hden : Tendsto (fun ε' : ℝ => ε' + t) (𝓝[>] (0 : ℝ)) (𝓝 t) := by
        simpa using hid0.add_const t
      have hdiv : Tendsto (fun ε' : ℝ => (1 + t * x) / (ε' + t)) (𝓝[>] (0 : ℝ)) (𝓝 ((1 + t * x) / t)) :=
        ((tendsto_const_nhds (x := 1 + t * x)).div hden ht.ne').congr fun _ => rfl
      have heq : (1 + t * x) / t = x + t⁻¹ := by field_simp [ht.ne']; ring
      rwa [heq] at hdiv
    have ht2_arg : Tendsto (fun ε' : ℝ => (ε' + t * x) / (1 + t)) (𝓝[>] (0 : ℝ)) (𝓝 (t * x / (1 + t))) :=
      (by simpa using hid0.add_const (t * x) : Tendsto (fun ε' : ℝ => ε' + t * x) _ _).div_const (1 + t)
    have hf1 := ((f4_continuousOn ctx).continuousAt (isOpen_Ioi.mem_nhds (by positivity : 0 < x + t⁻¹))).tendsto.comp ht1_arg
    have hf2 := ((f4_continuousOn ctx).continuousAt (isOpen_Ioi.mem_nhds (by positivity : 0 < t * x / (1 + t)))).tendsto.comp ht2_arg
    have hinv1 : Tendsto (fun ε' : ℝ => (ε' + t)⁻¹) (𝓝[>] (0 : ℝ)) (𝓝 t⁻¹) :=
      ((continuousAt_inv₀ ht.ne').tendsto).comp (by simpa using hid0.add_const t)
    have hlim := (hinv1.mul hf1).sub (hf2.const_mul (1 + t)⁻¹)
    have hval_eq : t⁻¹ * f4 ctx (x + t⁻¹) - (1 + t)⁻¹ * f4 ctx (t * x / (1 + t)) = g t := by
      have hinv_f := f4_inv ctx (x := (1 + t⁻¹) / x) (by positivity)
      have hinv_arg : ((1 + t⁻¹) / x)⁻¹ = t * x / (1 + t) := by field_simp [ht.ne', hx0.ne']; ring
      rw [hinv_arg] at hinv_f
      rw [hinv_f]
      dsimp only [g]; field_simp [ht.ne', hx0.ne', (by linarith : (1 : ℝ) + t ≠ 0)]; ring
    rw [hval_eq] at hlim
    refine hlim.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with ε' (hε' : 0 < ε')
    dsimp only [F]
    have h1 : (fun i : Fin 4 => (![ε', ε', 1, 1] : Fin 4 → ℝ) i + t * (a i)⁻¹) =
        fun i => (ε' + t) * (![1, 1, (1 + t * x) / (ε' + t), (1 + t * x) / (ε' + t)] : Fin 4 → ℝ) i := by
      funext i; fin_cases i <;> simp [a, b, mul_div_cancel₀ _ (by linarith : ε' + t ≠ 0)]
    have h2 : (fun i : Fin 4 => (![1, 1, ε', ε'] : Fin 4 → ℝ) i + t * (a i)⁻¹) =
        fun i => (1 + t) * (![1, 1, (ε' + t * x) / (1 + t), (ε' + t * x) / (1 + t)] : Fin 4 → ℝ) i := by
      funext i; fin_cases i <;> simp [a, b, mul_div_cancel₀ _ (by linarith : 1 + t ≠ 0)]
    have hpos1 : ∀ i : Fin 4, 0 < (![1, 1, (1 + t * x) / (ε' + t), (1 + t * x) / (ε' + t)] : Fin 4 → ℝ) i :=
      fun i => by fin_cases i <;> [exact zero_lt_one; exact zero_lt_one; exact div_pos (by positivity) (by linarith); exact div_pos (by positivity) (by linarith)]
    have hpos2 : ∀ i : Fin 4, 0 < (![1, 1, (ε' + t * x) / (1 + t), (ε' + t * x) / (1 + t)] : Fin 4 → ℝ) i :=
      fun i => by fin_cases i <;> [exact zero_lt_one; exact zero_lt_one; exact div_pos (by positivity) (by linarith); exact div_pos (by positivity) (by linarith)]
    rw [h1, h2, ΘStar_scale ctx (by omega) id _ hpos1 (by linarith), ΘStar_scale ctx (by omega) id _ hpos2 (by linarith)]
    rfl
  let B (t : ℝ) : ℝ := if t ≤ 1 then 2 else 34 * (t ^ 2)⁻¹
  have hB_int : MeasureTheory.IntegrableOn B (Set.Ioi (0 : ℝ)) MeasureTheory.volume :=
    integrableOn_step_inv_sq_Ioi 2 34
  have hdom_tend : Tendsto (fun ε' => ∫ t in Set.Ioi (0 : ℝ), F ε' t) (𝓝[>] (0 : ℝ))
      (𝓝 (∫ t in Set.Ioi (0 : ℝ), g t)) := by
    refine MeasureTheory.tendsto_integral_filter_of_dominated_convergence B ?_ ?_ hB_int ?_
    · filter_upwards [Ioo_mem_nhdsGT zero_lt_one] with ε' ⟨hε', hε'1⟩
      exact (f4_ray_int_eval ctx hε hε4 hε' hε'1.le G hG_scale hG_cont hG_ray).1.aestronglyMeasurable measurableSet_Ioi
    · filter_upwards [Ioo_mem_nhdsGT zero_lt_one] with ε' ⟨hε', hε'1⟩
      filter_upwards [MeasureTheory.ae_restrict_mem measurableSet_Ioi] with t ht
      exact f4_ray_dom_bound ctx hε hε4 hε' hε'1.le ht
    · filter_upwards [MeasureTheory.ae_restrict_mem measurableSet_Ioi] with t ht
      exact hF_pw t ht
  have hg_cont : ContinuousOn g (Set.Ioi (0 : ℝ)) := by
    have hinv_c : ContinuousOn (fun t : ℝ => t⁻¹) (Set.Ioi (0 : ℝ)) :=
      continuousOn_id.inv₀ fun t ht => (Set.mem_Ioi.mp ht).ne'
    have h1 : ContinuousOn (fun t : ℝ => f4 ctx (x + t⁻¹)) (Set.Ioi (0 : ℝ)) :=
      (f4_continuousOn ctx).comp (continuousOn_const.add hinv_c)
        fun t ht => by show 0 < x + t⁻¹; have := Set.mem_Ioi.mp ht; positivity
    have h2 : ContinuousOn (fun t : ℝ => x⁻¹ * f4 ctx ((1 + t⁻¹) / x)) (Set.Ioi (0 : ℝ)) :=
      continuousOn_const.mul ((f4_continuousOn ctx).comp
        ((continuousOn_const.add hinv_c).div_const x)
        fun t ht => by show 0 < (1 + t⁻¹) / x; have := Set.mem_Ioi.mp ht; positivity)
    exact (h1.sub h2).div continuousOn_id fun t ht => (Set.mem_Ioi.mp ht).ne'
  have hg_int : MeasureTheory.IntegrableOn g (Set.Ioi (0 : ℝ)) MeasureTheory.volume := by
    refine hB_int.mono' (hg_cont.aestronglyMeasurable measurableSet_Ioi) ?_
    filter_upwards [MeasureTheory.ae_restrict_mem measurableSet_Ioi] with t ht
    refine le_of_tendsto (hF_pw t ht).norm ?_
    filter_upwards [Ioo_mem_nhdsGT zero_lt_one] with ε' ⟨hε', hε'1⟩
    exact f4_ray_dom_bound ctx hε hε4 hε' hε'1.le ht
  have hInt_eq : (∫ t in Set.Ioi (0 : ℝ), g t) =
      (c_asymp 0 1 (uStar a) + (H.scale - 2) * Real.log (1 + (H.scale - (2 + 2 * b ^ 2 / (1 + b))) / (2 * b ^ 2 / (1 + b)))) -
      (c_asymp 2 3 (uStar a) + (H.scale - 2 * b) * Real.log (1 + (H.scale - (2 + 2 * b ^ 2 / (1 + b))) / (2 / (1 + b)))) := by
    have hdiff := hlim23.sub hlim01
    have hsub_eq : (fun ε' => ∫ t in Set.Ioi (0 : ℝ), F ε' t) =ᶠ[𝓝[>] (0 : ℝ)]
        fun ε' => G ![ε', ε', 1, 1] -
          G ![1, 1, ε', ε'] := by
      filter_upwards [Ioo_mem_nhdsGT zero_lt_one] with ε' ⟨hε', hε'1⟩
      exact (f4_ray_int_eval ctx hε hε4 hε' hε'1.le G hG_scale hG_cont hG_ray).2
    have heq := tendsto_nhds_unique (hdom_tend.congr' hsub_eq) hdiff
    linarith
  let Δ₄ : ℝ := H.scale - (2 + 2 * b ^ 2 / (1 + b))
  have hΔ₄_eq : Δ₄ = f4 ctx x := by
    dsimp only [Δ₄]; rw [hH_scale, f4_eq ctx hx0]
    have h1 : 2 * b ^ 2 / (1 + b) = 2 / (x * (1 + x)) := by
      dsimp only [b]; field_simp [hx0.ne', (by linarith : (1 : ℝ) + x ≠ 0), (by positivity : (1 : ℝ) + x⁻¹ ≠ 0)]; ring
    rw [h1]
  have hΔ₄_nn : 0 ≤ Δ₄ := by rw [hΔ₄_eq]; exact f4_nonneg ctx hx0
  have hu_ge : ∀ i : Fin 4, (1 / 3 : ℝ) ≤ uStar a i := fun i => by
    rw [uStar_four_symm hb0]
    fin_cases i
    · change (1 / 3 : ℝ) ≤ 1 / (1 + b); rw [div_le_div_iff₀ (by norm_num) (by linarith)]; linarith
    · change (1 / 3 : ℝ) ≤ 1 / (1 + b); rw [div_le_div_iff₀ (by norm_num) (by linarith)]; linarith
    · change (1 / 3 : ℝ) ≤ b / (1 + b); rw [div_le_div_iff₀ (by norm_num) (by linarith)]; linarith
    · change (1 / 3 : ℝ) ≤ b / (1 + b); rw [div_le_div_iff₀ (by norm_num) (by linarith)]; linarith
  obtain ⟨C, hC⟩ := h2e a ha hH_dist (1 / 3) (by norm_num) (by norm_num) hu_ge
  have hC01 := hC 0 1 (by decide)
  have hC23 := hC 2 3 (by decide)
  have hDk_eq : (∑ i : Fin 4, a i) - (((4 : ℕ) : ℝ) - 2) ^ 2 * (∑ i : Fin 4, (a i)⁻¹)⁻¹ =
      2 + 2 * b ^ 2 / (1 + b) := by
    simpa only [DkStar, Hk] using DkStar_four_symm hb0
  rw [hDk_eq] at hC01 hC23
  have hc_diff : c_asymp 0 1 (uStar a) - c_asymp 2 3 (uStar a) ≤ 2 * K_rig (1 / 3) * Δ₄ := by
    have htri : |c_asymp 0 1 (uStar a) - c_asymp 2 3 (uStar a)| ≤
        |c_asymp 0 1 (uStar a) - C| + |c_asymp 2 3 (uStar a) - C| := by
      have : c_asymp 0 1 (uStar a) - c_asymp 2 3 (uStar a) =
          (c_asymp 0 1 (uStar a) - C) - (c_asymp 2 3 (uStar a) - C) := by ring
      rw [this]; exact abs_sub _ _
    have hle := le_trans (le_abs_self _) htri
    have h01 : |c_asymp 0 1 (uStar a) - C| ≤ K_rig (1 / 3) * Δ₄ := hC01
    have h23 : |c_asymp 2 3 (uStar a) - C| ≤ K_rig (1 / 3) * Δ₄ := hC23
    linarith
  let b₂₃ : ℝ := 2 * b ^ 2 / (1 + b)
  let b₀₁ : ℝ := 2 / (1 + b)
  have hb₂₃_pos : 0 < b₂₃ := by positivity
  have hb₀₁_pos : 0 < b₀₁ := by positivity
  have hB₀₁_nn : 0 ≤ (H.scale - 2 * b) * Real.log (1 + Δ₄ / b₀₁) := by
    have hB : 0 ≤ H.scale - 2 * b := by
      have h1 : H.scale = 2 + b₂₃ + Δ₄ := by dsimp only [Δ₄, b₂₃]; ring
      linarith
    have hlog : 0 ≤ Real.log (1 + Δ₄ / b₀₁) := Real.log_nonneg (by linarith [div_nonneg hΔ₄_nn hb₀₁_pos.le])
    exact mul_nonneg hB hlog
  have hB₂₃_le : (H.scale - 2) * Real.log (1 + Δ₄ / b₂₃) ≤ 3 * Δ₄ := by
    have hB_eq : H.scale - 2 = b₂₃ + Δ₄ := by dsimp only [Δ₄, b₂₃]; ring
    have hlog_le : Real.log (1 + Δ₄ / b₂₃) ≤ Δ₄ / b₂₃ := by
      have h1 := Real.log_le_sub_one_of_pos (by positivity : 0 < 1 + Δ₄ / b₂₃)
      linarith
    have hrat_le : Δ₄ / b₂₃ ≤ 2 := by
      have hΔ_le : Δ₄ ≤ 2 * b / (1 + b) := by
        rw [hΔ₄_eq]
        calc f4 ctx x ≤ 2 / (1 + x) := f4_le ctx hx0
          _ = 2 * b / (1 + b) := by dsimp only [b]; field_simp [hx0.ne', (by linarith : (1 : ℝ) + x ≠ 0), (by positivity : (1 : ℝ) + x⁻¹ ≠ 0)]; ring
      rw [div_le_iff₀ hb₂₃_pos]
      have : 2 * b₂₃ = 4 * b ^ 2 / (1 + b) := by dsimp only [b₂₃]; ring
      rw [this]
      calc Δ₄ ≤ 2 * b / (1 + b) := hΔ_le
        _ ≤ 4 * b ^ 2 / (1 + b) := div_le_div_of_nonneg_right (by nlinarith) (by linarith)
    calc (H.scale - 2) * Real.log (1 + Δ₄ / b₂₃)
        ≤ (b₂₃ + Δ₄) * (Δ₄ / b₂₃) := by
          rw [hB_eq]; exact mul_le_mul_of_nonneg_left hlog_le (by linarith)
      _ = (1 + Δ₄ / b₂₃) * Δ₄ := by field_simp [hb₂₃_pos.ne']
      _ ≤ (1 + 2) * Δ₄ := mul_le_mul_of_nonneg_right (by linarith) hΔ₄_nn
      _ = 3 * Δ₄ := by ring
  refine ⟨hg_int, ?_⟩
  rw [hInt_eq, ← hΔ₄_eq]
  dsimp only [b₂₃, b₀₁] at hB₀₁_nn hB₂₃_le
  linarith

private lemma f4_g_eps_small_lower (ctx : StarCtx) {ε τ : ℝ}
    (hε0 : 0 < ε) (hε4 : ε ≤ 1 / 4) (hτ0 : 0 < τ) (hτ1 : τ ≤ 1) :
    -192 * ε * τ ≤ f4 ctx (1 + ε + τ) - (1 + ε)⁻¹ * f4 ctx ((1 + τ) / (1 + ε)) := by
  let β : ℝ := 1 + ε + τ
  have hβ1 : 1 < β := by dsimp only [β]; linarith
  have hβ3 : β ≤ 3 := by dsimp only [β]; linarith
  by_cases hετ : ε ≤ τ
  · let α : ℝ := (1 + τ) / (1 + ε)
    have hα1 : 1 ≤ α := by dsimp only [α]; rw [one_le_div (by linarith)]; linarith
    have hα0 : 0 < α := by linarith
    have hβα : β - α = ε * (2 + ε + τ) / (1 + ε) := by
      dsimp only [α, β]; field_simp [(by linarith : (1 : ℝ) + ε ≠ 0)]; ring
    have hαβ : α ≤ β := by
      have : 0 ≤ ε * (2 + ε + τ) / (1 + ε) := by positivity
      linarith
    have hβα_le : β - α ≤ 4 * ε := by
      rw [hβα, div_le_iff₀ (by linarith : (0 : ℝ) < 1 + ε)]; nlinarith
    have hsum_le : (β - 1) + (α - 1) ≤ 3 * τ := by
      have hα_sub : α - 1 ≤ τ := by
        dsimp only [α]; rw [sub_le_iff_le_add, div_le_iff₀ (by linarith : (0 : ℝ) < 1 + ε)]; nlinarith
      dsimp only [β]; linarith
    have hsec := f4_secant_lower ctx hα1 hαβ hβ3
    have hbonus : 0 ≤ (ε / (1 + ε)) * f4 ctx α := mul_nonneg (by positivity) (f4_nonneg ctx hα0)
    have hdecomp : f4 ctx β - (1 + ε)⁻¹ * f4 ctx α = (f4 ctx β - f4 ctx α) + (ε / (1 + ε)) * f4 ctx α := by
      field_simp [(by linarith : (1 : ℝ) + ε ≠ 0)]; ring
    rw [hdecomp]
    have hprod : ((β - 1) + (α - 1)) * (β - α) ≤ 12 * ε * τ := by
      calc ((β - 1) + (α - 1)) * (β - α)
          ≤ (3 * τ) * (4 * ε) := mul_le_mul hsum_le hβα_le (by linarith) (by linarith)
        _ = 12 * ε * τ := by ring
    nlinarith
  · push Not at hετ
    let γ : ℝ := (1 + ε) / (1 + τ)
    have hγ1 : 1 ≤ γ := by dsimp only [γ]; rw [one_le_div (by linarith)]; linarith
    have hγ0 : 0 < γ := by linarith
    have hinv_eq : (1 + ε)⁻¹ * f4 ctx ((1 + τ) / (1 + ε)) = (1 + τ)⁻¹ * f4 ctx γ := by
      have h := f4_inv ctx hγ0
      have harg : γ⁻¹ = (1 + τ) / (1 + ε) := by dsimp only [γ]; rw [inv_div]
      rw [harg] at h; rw [h]; dsimp only [γ]; field_simp [(by linarith : (1 : ℝ) + ε ≠ 0), (by linarith : (1 : ℝ) + τ ≠ 0)]
    rw [hinv_eq]
    have hβγ : β - γ = τ * (2 + ε + τ) / (1 + τ) := by
      dsimp only [γ, β]; field_simp [(by linarith : (1 : ℝ) + τ ≠ 0)]; ring
    have hγβ : γ ≤ β := by
      have : 0 ≤ τ * (2 + ε + τ) / (1 + τ) := by positivity
      linarith
    have hβγ_le : β - γ ≤ 4 * τ := by
      rw [hβγ, div_le_iff₀ (by linarith : (0 : ℝ) < 1 + τ)]; nlinarith
    have hsum_le : (β - 1) + (γ - 1) ≤ 3 * ε := by
      have hγ_sub : γ - 1 ≤ ε := by
        dsimp only [γ]; rw [sub_le_iff_le_add, div_le_iff₀ (by linarith : (0 : ℝ) < 1 + τ)]; nlinarith
      dsimp only [β]; linarith
    have hsec := f4_secant_lower ctx hγ1 hγβ hβ3
    have hbonus : 0 ≤ (τ / (1 + τ)) * f4 ctx γ := mul_nonneg (by positivity) (f4_nonneg ctx hγ0)
    have hdecomp : f4 ctx β - (1 + τ)⁻¹ * f4 ctx γ = (f4 ctx β - f4 ctx γ) + (τ / (1 + τ)) * f4 ctx γ := by
      field_simp [(by linarith : (1 : ℝ) + τ ≠ 0)]; ring
    rw [hdecomp]
    have hprod : ((β - 1) + (γ - 1)) * (β - γ) ≤ 12 * ε * τ := by
      calc ((β - 1) + (γ - 1)) * (β - γ)
          ≤ (3 * ε) * (4 * τ) := mul_le_mul hsum_le hβγ_le (by linarith) (by linarith)
        _ = 12 * ε * τ := by ring
    nlinarith

private lemma f4_g_eps_large_lower (ctx : StarCtx) {ε τ : ℝ}
    (hε0 : 0 < ε) (hε4 : ε ≤ 1 / 4) (hτ1 : 1 ≤ τ) :
    -32 * ε / τ ≤ f4 ctx (1 + ε + τ) - (1 + ε)⁻¹ * f4 ctx ((1 + τ) / (1 + ε)) := by
  let α : ℝ := (1 + τ) / (1 + ε)
  let β : ℝ := 1 + ε + τ
  have hα0 : 0 < α := by dsimp only [α]; positivity
  have hα_ge : τ / 2 ≤ α := by
    dsimp only [α]; rw [div_le_div_iff₀ two_pos (by linarith : (0 : ℝ) < 1 + ε)]; nlinarith
  have hβα : β - α = ε * (2 + ε + τ) / (1 + ε) := by
    dsimp only [α, β]; field_simp [(by linarith : (1 : ℝ) + ε ≠ 0)]; ring
  have hαβ : 0 ≤ β - α := by rw [hβα]; positivity
  have hβα_le : β - α ≤ 4 * ε * τ := by
    rw [hβα, div_le_iff₀ (by linarith : (0 : ℝ) < 1 + ε)]
    have : 2 + ε + τ ≤ 4 * τ * (1 + ε) := by nlinarith
    nlinarith
  have hlip := f4_lip ctx hα0 hαβ
  rw [add_sub_cancel] at hlip
  have hlip2 : |f4 ctx β - f4 ctx α| ≤ 32 * ε / τ := by
    calc |f4 ctx β - f4 ctx α| ≤ 2 * (β - α) / α ^ 2 := hlip
      _ ≤ 2 * (4 * ε * τ) / (τ / 2) ^ 2 :=
        div_le_div₀ (by positivity) (by linarith) (by positivity) (by nlinarith)
      _ = 32 * ε / τ := by field_simp [(by linarith : τ ≠ 0)]; ring
  have hbonus : 0 ≤ (ε / (1 + ε)) * f4 ctx α := mul_nonneg (by positivity) (f4_nonneg ctx hα0)
  have hdecomp : f4 ctx β - (1 + ε)⁻¹ * f4 ctx α = (f4 ctx β - f4 ctx α) + (ε / (1 + ε)) * f4 ctx α := by
    field_simp [(by linarith : (1 : ℝ) + ε ≠ 0)]; ring
  rw [hdecomp]
  have hneg : -(32 * ε / τ) = -32 * ε / τ := by ring
  linarith [(abs_le.mp hlip2).1]

private lemma f4_mid_sub_a_bound (ctx : StarCtx) {δ ε : ℝ} (hδ0 : 0 < δ) (hε0 : 0 < ε) (hε_δ : ε < δ) :
    let a₁ : ℝ := (1 + δ) / (1 + ε)
    let a₂ : ℝ := 1 + ε + δ
    (∫ u in a₁..a₂, f4 ctx u / ((1 + ε) * u - 1)) ≤
      ε * (((2 + ε + δ) / (1 + ε)) * (f4 ctx (1 + δ) + 2 * ε * (2 + ε + δ) / (1 + ε)) / δ) := by
  intro a₁ a₂
  have h1ε : 0 < 1 + ε := by linarith
  have ha₁_gt1 : 1 < a₁ := by dsimp only [a₁]; rw [one_lt_div h1ε]; linarith
  have ha₁a₂ : a₁ < a₂ := by dsimp only [a₁, a₂]; rw [div_lt_iff₀ h1ε]; nlinarith
  have hlen : a₂ - a₁ = ε * (2 + ε + δ) / (1 + ε) := by
    dsimp only [a₁, a₂]; field_simp [h1ε.ne']; ring
  have hcont : IntervalIntegrable (fun u : ℝ => f4 ctx u / ((1 + ε) * u - 1)) MeasureTheory.volume a₁ a₂ :=
    ((f4_continuousOn ctx).mono (fun u hu => by show 0 < u; linarith [hu.1, ha₁_gt1]) |>.div
      ((continuous_const.mul continuous_id).sub continuous_const).continuousOn
      fun u hu => by show (1 + ε) * u - 1 ≠ 0; nlinarith [hu.1, ha₁_gt1]).intervalIntegrable_of_Icc ha₁a₂.le
  have hpt : ∀ u ∈ Set.Icc a₁ a₂,
      f4 ctx u / ((1 + ε) * u - 1) ≤ (f4 ctx (1 + δ) + 2 * (a₂ - a₁)) / δ := fun u hu => by
    have hden : δ ≤ (1 + ε) * u - 1 := by
      have h1 := mul_le_mul_of_nonneg_left hu.1 h1ε.le
      have h2 : (1 + ε) * a₁ = 1 + δ := by dsimp only [a₁]; field_simp [h1ε.ne']
      linarith
    have hf_ub : f4 ctx u ≤ f4 ctx (1 + δ) + 2 * (a₂ - a₁) := by
      have hlip := f4_lip_symm ctx (by linarith [hu.1] : 0 < u) (by linarith : 0 < 1 + δ)
      have hmin : (1 : ℝ) ≤ min u (1 + δ) := le_min (by linarith [hu.1]) (by linarith)
      have hdist : |u - (1 + δ)| ≤ a₂ - a₁ := by
        have ha₁_lt : a₁ < 1 + δ := by dsimp only [a₁]; rw [div_lt_iff₀ h1ε]; nlinarith
        have ha₂_gt : 1 + δ < a₂ := by dsimp only [a₂]; linarith
        rw [abs_le]; constructor <;> linarith [hu.1, hu.2]
      have hstep : |f4 ctx u - f4 ctx (1 + δ)| ≤ 2 * (a₂ - a₁) := by
        calc |f4 ctx u - f4 ctx (1 + δ)| ≤ 2 * |u - (1 + δ)| / (min u (1 + δ)) ^ 2 := hlip
          _ ≤ 2 * (a₂ - a₁) / 1 ^ 2 :=
            div_le_div₀ (by linarith) (by linarith) (by positivity) (by nlinarith)
          _ = 2 * (a₂ - a₁) := by ring
      linarith [(abs_le.mp hstep).2]
    calc f4 ctx u / ((1 + ε) * u - 1)
        ≤ (f4 ctx (1 + δ) + 2 * (a₂ - a₁)) / ((1 + ε) * u - 1) :=
          div_le_div_of_nonneg_right hf_ub (by linarith)
      _ ≤ (f4 ctx (1 + δ) + 2 * (a₂ - a₁)) / δ :=
          div_le_div_of_nonneg_left (by linarith [f4_nonneg ctx (by linarith : 0 < 1 + δ)]) hδ0 hden
  have hle := intervalIntegral.integral_mono_on ha₁a₂.le hcont intervalIntegrable_const hpt
  rw [intervalIntegral.integral_const, smul_eq_mul, hlen] at hle
  have heq : ε * (2 + ε + δ) / (1 + ε) * ((f4 ctx (1 + δ) + 2 * (ε * (2 + ε + δ) / (1 + ε))) / δ) =
      ε * (((2 + ε + δ) / (1 + ε)) * (f4 ctx (1 + δ) + 2 * ε * (2 + ε + δ) / (1 + ε)) / δ) := by ring
  linarith

private lemma f4_mid_K_lower (ctx : StarCtx) {δ δ' R' R ε : ℝ}
    (hδ0 : 0 < δ) (_hδδ' : δ < δ') (hδ'R' : δ' < R') (_hR'R : R' < R)
    (hε0 : 0 < ε) (hε_d : ε < δ' - δ) (hε_R : ε * (1 + R') < R - R') :
    let a₂ : ℝ := 1 + ε + δ
    let b₁ : ℝ := (1 + R) / (1 + ε)
    ε * ((1 + ε * (1 + 1 / δ'))⁻¹ * (∫ u in (1 + δ')..(1 + R'), f4 ctx u * (u + 1) / (u - 1) ^ 2)) ≤
      (∫ u in a₂..b₁, f4 ctx u / (u - 1 - ε)) - ∫ u in a₂..b₁, f4 ctx u / ((1 + ε) * u - 1) := by
  intro a₂ b₁
  have h1ε : 0 < 1 + ε := by linarith
  have hδ'0 : 0 < δ' := by linarith
  have ha₂_le : a₂ < 1 + δ' := by dsimp only [a₂]; linarith
  have hR'_le : 1 + R' < b₁ := by dsimp only [b₁]; rw [lt_div_iff₀ h1ε]; nlinarith
  have ha₂_gt : 1 + ε < a₂ := by dsimp only [a₂]; linarith
  have hcont_1 : IntervalIntegrable (fun u : ℝ => f4 ctx u / (u - 1 - ε)) MeasureTheory.volume a₂ b₁ :=
    ((f4_continuousOn ctx).mono (fun u hu => by show 0 < u; linarith [hu.1, ha₂_gt]) |>.div
      ((continuous_id.sub continuous_const).sub continuous_const).continuousOn
      fun u hu => by show u - 1 - ε ≠ 0; linarith [hu.1, ha₂_gt]).intervalIntegrable_of_Icc (by linarith)
  have hcont_2 : IntervalIntegrable (fun u : ℝ => f4 ctx u / ((1 + ε) * u - 1)) MeasureTheory.volume a₂ b₁ :=
    ((f4_continuousOn ctx).mono (fun u hu => by show 0 < u; linarith [hu.1, ha₂_gt]) |>.div
      ((continuous_const.mul continuous_id).sub continuous_const).continuousOn
      fun u hu => by show (1 + ε) * u - 1 ≠ 0; nlinarith [hu.1, ha₂_gt]).intervalIntegrable_of_Icc (by linarith)
  let K (u : ℝ) : ℝ := f4 ctx u * (u + 1) / ((u - 1 - ε) * ((1 + ε) * u - 1))
  have hK_cont : ∀ {p q : ℝ}, a₂ ≤ p → p ≤ q → IntervalIntegrable K MeasureTheory.volume p q := fun {p q} hp hpq =>
    ((((f4_continuousOn ctx).mono (fun u hu => by show 0 < u; linarith [hu.1, hp, ha₂_gt])).mul
      (continuous_id.add continuous_const).continuousOn).div
      (((continuous_id.sub continuous_const).sub continuous_const).mul
        ((continuous_const.mul continuous_id).sub continuous_const)).continuousOn
      fun u hu => by
        show (u - 1 - ε) * ((1 + ε) * u - 1) ≠ 0
        exact mul_ne_zero (by linarith [hu.1, hp, ha₂_gt]) (by nlinarith [hu.1, hp, ha₂_gt])).intervalIntegrable_of_Icc hpq
  have hK_diff : (∫ u in a₂..b₁, f4 ctx u / (u - 1 - ε)) - (∫ u in a₂..b₁, f4 ctx u / ((1 + ε) * u - 1)) =
      ε * ∫ u in a₂..b₁, K u := by
    rw [← intervalIntegral.integral_sub hcont_1 hcont_2, ← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_congr fun u hu => ?_
    rw [Set.uIcc_of_le (by linarith)] at hu
    dsimp only [K]
    have hd1 : u - 1 - ε ≠ 0 := by linarith [hu.1, ha₂_gt]
    have hd2 : (1 + ε) * u - 1 ≠ 0 := by nlinarith [hu.1, ha₂_gt]
    rw [div_sub_div _ _ hd1 hd2, mul_div_assoc']
    congr 1; ring
  have hK_shrink : (∫ u in (1 + δ')..(1 + R'), K u) ≤ ∫ u in a₂..b₁, K u := by
    rw [← intervalIntegral.integral_add_adjacent_intervals (hK_cont le_rfl (by linarith))
        (hK_cont (by linarith) hR'_le.le),
      ← intervalIntegral.integral_add_adjacent_intervals (hK_cont le_rfl ha₂_le.le)
        (hK_cont ha₂_le.le (by linarith))]
    have hnn1 : 0 ≤ ∫ u in a₂..(1 + δ'), K u :=
      intervalIntegral.integral_nonneg ha₂_le.le fun u hu => by
        dsimp only [K]
        exact div_nonneg (mul_nonneg (f4_nonneg ctx (by linarith [hu.1, ha₂_gt])) (by linarith [hu.1, ha₂_gt]))
          (mul_nonneg (by linarith [hu.1, ha₂_gt]) (by nlinarith [hu.1, ha₂_gt]))
    have hnn2 : 0 ≤ ∫ u in (1 + R')..b₁, K u :=
      intervalIntegral.integral_nonneg hR'_le.le fun u hu => by
        dsimp only [K]
        exact div_nonneg (mul_nonneg (f4_nonneg ctx (by linarith [hu.1])) (by linarith [hu.1]))
          (mul_nonneg (by linarith [hu.1]) (by nlinarith [hu.1]))
    linarith
  have hK_low : (1 + ε * (1 + 1 / δ'))⁻¹ * (∫ u in (1 + δ')..(1 + R'), f4 ctx u * (u + 1) / (u - 1) ^ 2) ≤
      ∫ u in (1 + δ')..(1 + R'), K u := by
    rw [← intervalIntegral.integral_const_mul]
    have hi_lim : IntervalIntegrable (fun u : ℝ => (1 + ε * (1 + 1 / δ'))⁻¹ * (f4 ctx u * (u + 1) / (u - 1) ^ 2))
        MeasureTheory.volume (1 + δ') (1 + R') :=
      (continuousOn_const.mul ((((f4_continuousOn ctx).mono (fun u hu => by show 0 < u; linarith [hu.1])).mul
        (continuous_id.add continuous_const).continuousOn).div
        ((continuous_id.sub continuous_const).pow 2).continuousOn
        fun u hu => by show (u - 1) ^ 2 ≠ 0; exact pow_ne_zero 2 (by linarith [hu.1]))).intervalIntegrable_of_Icc (by linarith)
    refine intervalIntegral.integral_mono_on (by linarith) hi_lim (hK_cont ha₂_le.le (by linarith)) fun u hu => ?_
    dsimp only [K]
    have hu1 : 0 < u - 1 := by linarith [hu.1]
    have hden1 : 0 < u - 1 - ε := by linarith [hu.1]
    have hden2 : 0 < (1 + ε) * u - 1 := by nlinarith [hu.1]
    have hfac : 0 < 1 + ε * (1 + 1 / δ') := by positivity
    have hden_le : (u - 1 - ε) * ((1 + ε) * u - 1) ≤ (1 + ε * (1 + 1 / δ')) * (u - 1) ^ 2 := by
      have h1 : u - 1 - ε ≤ u - 1 := by linarith
      have h2 : (1 + ε) * u - 1 ≤ (1 + ε * (1 + 1 / δ')) * (u - 1) := by
        have hinv_le : 1 / (u - 1) ≤ 1 / δ' := div_le_div_of_nonneg_left zero_le_one hδ'0 (by linarith [hu.1])
        have hmul_le : ε * (u - 1) * (1 / (u - 1)) ≤ ε * (u - 1) * (1 / δ') :=
          mul_le_mul_of_nonneg_left hinv_le (by positivity)
        have hcancel : ε * (u - 1) * (1 / (u - 1)) = ε := by field_simp [hu1.ne']
        linarith
      calc (u - 1 - ε) * ((1 + ε) * u - 1)
          ≤ (u - 1) * ((1 + ε * (1 + 1 / δ')) * (u - 1)) :=
            mul_le_mul h1 h2 hden2.le hu1.le
        _ = (1 + ε * (1 + 1 / δ')) * (u - 1) ^ 2 := by ring
    have hnum_nn : 0 ≤ f4 ctx u * (u + 1) := mul_nonneg (f4_nonneg ctx (by linarith [hu.1])) (by linarith [hu.1])
    calc (1 + ε * (1 + 1 / δ'))⁻¹ * (f4 ctx u * (u + 1) / (u - 1) ^ 2)
        = f4 ctx u * (u + 1) / ((1 + ε * (1 + 1 / δ')) * (u - 1) ^ 2) := by field_simp [hfac.ne', hu1.ne']
      _ ≤ f4 ctx u * (u + 1) / ((u - 1 - ε) * ((1 + ε) * u - 1)) :=
        div_le_div_of_nonneg_left hnum_nn (mul_pos hden1 hden2) hden_le
  rw [hK_diff]
  exact mul_le_mul_of_nonneg_left (le_trans hK_low hK_shrink) hε0.le

private lemma f4_mid_interval_bound (ctx : StarCtx) {δ δ' R' R ε : ℝ}
    (hδ0 : 0 < δ) (hδδ' : δ < δ') (hδ'R' : δ' < R') (hR'R : R' < R)
    (hε0 : 0 < ε) (hε_δ : ε < δ) (hε_d : ε < δ' - δ) (hε_R : ε * (1 + R') < R - R') :
    let g_ε (τ : ℝ) := f4 ctx (1 + ε + τ) - (1 + ε)⁻¹ * f4 ctx ((1 + τ) / (1 + ε))
    (1 + ε * (1 + 1 / δ'))⁻¹ * (∫ u in (1 + δ')..(1 + R'), f4 ctx u * (u + 1) / (u - 1) ^ 2) -
      ((2 + ε + δ) / (1 + ε)) * (f4 ctx (1 + δ) + 2 * ε * (2 + ε + δ) / (1 + ε)) / δ ≤
      (1 / ε) * ∫ t in R⁻¹..δ⁻¹, g_ε t⁻¹ / t := by
  intro g_ε
  have hR0 : 0 < R := by linarith
  have hδR : δ ≤ R := by linarith
  have h1ε : 0 < 1 + ε := by linarith
  have h1_cont : ContinuousOn (fun τ : ℝ => f4 ctx (1 + ε + τ)) (Set.Icc δ R) :=
    (f4_continuousOn ctx).comp (continuous_const.add continuous_id).continuousOn
      fun τ hτ => by show 0 < 1 + ε + τ; linarith [hτ.1]
  have h2_cont : ContinuousOn (fun τ : ℝ => (1 + ε)⁻¹ * f4 ctx ((1 + τ) / (1 + ε))) (Set.Icc δ R) :=
    continuousOn_const.mul ((f4_continuousOn ctx).comp
      ((continuous_const.add continuous_id).div_const (1 + ε)).continuousOn
      fun τ hτ => by show 0 < (1 + τ) / (1 + ε); exact div_pos (by linarith [hτ.1]) h1ε)
  have hconv_inv : (∫ t in R⁻¹..δ⁻¹, g_ε t⁻¹ / t) = ∫ τ in δ..R, g_ε τ / τ := by
    have h := intervalIntegral_comp_inv_div (a := R⁻¹) (b := δ⁻¹) (inv_pos.mpr hR0)
      (inv_anti₀ hδ0 hδR) (by rw [inv_inv, inv_inv]; exact h1_cont.sub h2_cont)
    rw [inv_inv, inv_inv] at h; exact h
  rw [hconv_inv]
  have hi_1 : IntervalIntegrable (fun τ : ℝ => f4 ctx (1 + ε + τ) / τ) MeasureTheory.volume δ R :=
    (h1_cont.div continuousOn_id fun τ hτ => (by linarith [hτ.1] : τ ≠ 0)).intervalIntegrable_of_Icc hδR
  have hi_2 : IntervalIntegrable (fun τ : ℝ => (1 + ε)⁻¹ * f4 ctx ((1 + τ) / (1 + ε)) / τ) MeasureTheory.volume δ R :=
    (h2_cont.div continuousOn_id fun τ hτ => (by linarith [hτ.1] : τ ≠ 0)).intervalIntegrable_of_Icc hδR
  have hsplit_g : (∫ τ in δ..R, g_ε τ / τ) =
      (∫ τ in δ..R, f4 ctx (1 + ε + τ) / τ) -
      ∫ τ in δ..R, (1 + ε)⁻¹ * f4 ctx ((1 + τ) / (1 + ε)) / τ := by
    have heq : (fun τ => g_ε τ / τ) = fun τ => f4 ctx (1 + ε + τ) / τ - (1 + ε)⁻¹ * f4 ctx ((1 + τ) / (1 + ε)) / τ :=
      funext fun τ => sub_div _ _ _
    rw [heq, intervalIntegral.integral_sub hi_1 hi_2]
  rw [hsplit_g]
  let a₁ : ℝ := (1 + δ) / (1 + ε)
  let a₂ : ℝ := 1 + ε + δ
  let b₁ : ℝ := (1 + R) / (1 + ε)
  let b₂ : ℝ := 1 + ε + R
  have ha₁_gt1 : 1 < a₁ := by dsimp only [a₁]; rw [one_lt_div h1ε]; linarith
  have ha₁a₂ : a₁ < a₂ := by dsimp only [a₁, a₂]; rw [div_lt_iff₀ h1ε]; nlinarith
  have ha₂b₁ : a₂ < b₁ := by
    have h1 : a₂ < 1 + δ' := by dsimp only [a₂]; linarith
    have h2 : 1 + R' < b₁ := by dsimp only [b₁]; rw [lt_div_iff₀ h1ε]; nlinarith
    linarith
  have hb₁b₂ : b₁ < b₂ := by dsimp only [b₁, b₂]; rw [div_lt_iff₀ h1ε]; nlinarith
  have hI1 : (∫ τ in δ..R, f4 ctx (1 + ε + τ) / τ) = ∫ u in a₂..b₂, f4 ctx u / (u - 1 - ε) := by
    have h := intervalIntegral.integral_comp_add_left (fun u => f4 ctx u / (u - 1 - ε)) (1 + ε) (a := δ) (b := R)
    have heq : (fun τ => f4 ctx (1 + ε + τ) / (1 + ε + τ - 1 - ε)) = fun τ => f4 ctx (1 + ε + τ) / τ :=
      funext fun τ => by congr 1; ring
    rw [heq] at h; exact h
  have hI2 : (∫ τ in δ..R, (1 + ε)⁻¹ * f4 ctx ((1 + τ) / (1 + ε)) / τ) =
      ∫ u in a₁..b₁, f4 ctx u / ((1 + ε) * u - 1) := by
    have h1 := intervalIntegral.integral_comp_add_left
      (fun y => (1 + ε)⁻¹ * (f4 ctx (y / (1 + ε)) / (y - 1))) 1 (a := δ) (b := R)
    have heq1 : (fun τ => (1 + ε)⁻¹ * (f4 ctx ((1 + τ) / (1 + ε)) / (1 + τ - 1))) =
        fun τ => (1 + ε)⁻¹ * f4 ctx ((1 + τ) / (1 + ε)) / τ := funext fun τ => by ring
    rw [heq1] at h1
    rw [h1, intervalIntegral.integral_const_mul]
    have h2 := intervalIntegral.integral_comp_div (fun u => f4 ctx u / ((1 + ε) * u - 1)) h1ε.ne'
      (a := 1 + δ) (b := 1 + R)
    have heq2 : (fun y => f4 ctx (y / (1 + ε)) / ((1 + ε) * (y / (1 + ε)) - 1)) =
        fun y => f4 ctx (y / (1 + ε)) / (y - 1) := funext fun y => by rw [mul_div_cancel₀ _ h1ε.ne']
    rw [heq2] at h2
    rw [h2, smul_eq_mul, inv_mul_cancel_left₀ h1ε.ne']
  rw [hI1, hI2]
  have hcont_1 : ∀ {p q : ℝ}, 1 + ε < p → p ≤ q →
      IntervalIntegrable (fun u : ℝ => f4 ctx u / (u - 1 - ε)) MeasureTheory.volume p q := fun {p q} hp hpq =>
    ((f4_continuousOn ctx).mono (fun u hu => by show 0 < u; linarith [hu.1]) |>.div
      ((continuous_id.sub continuous_const).sub continuous_const).continuousOn
      fun u hu => by show u - 1 - ε ≠ 0; linarith [hu.1]).intervalIntegrable_of_Icc hpq
  have hcont_2 : ∀ {p q : ℝ}, 1 < p → p ≤ q →
      IntervalIntegrable (fun u : ℝ => f4 ctx u / ((1 + ε) * u - 1)) MeasureTheory.volume p q := fun {p q} hp hpq =>
    ((f4_continuousOn ctx).mono (fun u hu => by show 0 < u; linarith [hu.1]) |>.div
      ((continuous_const.mul continuous_id).sub continuous_const).continuousOn
      fun u hu => by show (1 + ε) * u - 1 ≠ 0; nlinarith [hu.1]).intervalIntegrable_of_Icc hpq
  rw [← intervalIntegral.integral_add_adjacent_intervals (hcont_1 (by dsimp only [a₂]; linarith) ha₂b₁.le)
      (hcont_1 (by linarith [show 1 + ε < a₂ by dsimp only [a₂]; linarith]) hb₁b₂.le),
    ← intervalIntegral.integral_add_adjacent_intervals (hcont_2 ha₁_gt1 ha₁a₂.le)
      (hcont_2 (by linarith) ha₂b₁.le)]
  have hdrop_b : 0 ≤ ∫ u in b₁..b₂, f4 ctx u / (u - 1 - ε) :=
    intervalIntegral.integral_nonneg hb₁b₂.le fun u hu =>
      div_nonneg (f4_nonneg ctx (by linarith [hu.1])) (by linarith [hu.1, show 1 + ε < a₂ by dsimp only [a₂]; linarith])
  have hK := f4_mid_K_lower ctx hδ0 hδδ' hδ'R' hR'R hε0 hε_d hε_R
  have hsub := f4_mid_sub_a_bound ctx hδ0 hε0 hε_δ
  have htot : ε * ((1 + ε * (1 + 1 / δ'))⁻¹ * (∫ u in (1 + δ')..(1 + R'), f4 ctx u * (u + 1) / (u - 1) ^ 2) -
      ((2 + ε + δ) / (1 + ε)) * (f4 ctx (1 + δ) + 2 * ε * (2 + ε + δ) / (1 + ε)) / δ) ≤
      (∫ u in a₂..b₁, f4 ctx u / (u - 1 - ε)) + (∫ u in b₁..b₂, f4 ctx u / (u - 1 - ε)) -
      ((∫ u in a₁..a₂, f4 ctx u / ((1 + ε) * u - 1)) + ∫ u in a₂..b₁, f4 ctx u / ((1 + ε) * u - 1)) := by
    dsimp only at hK hsub; linarith
  have hdiv := mul_le_mul_of_nonneg_left htot (by positivity : 0 ≤ 1 / ε)
  have hcancel : (1 / ε) * (ε * ((1 + ε * (1 + 1 / δ'))⁻¹ * (∫ u in (1 + δ')..(1 + R'), f4 ctx u * (u + 1) / (u - 1) ^ 2) -
      ((2 + ε + δ) / (1 + ε)) * (f4 ctx (1 + δ) + 2 * ε * (2 + ε + δ) / (1 + ε)) / δ)) =
      (1 + ε * (1 + 1 / δ'))⁻¹ * (∫ u in (1 + δ')..(1 + R'), f4 ctx u * (u + 1) / (u - 1) ^ 2) -
      ((2 + ε + δ) / (1 + ε)) * (f4 ctx (1 + δ) + 2 * ε * (2 + ε + δ) / (1 + ε)) / δ := by
    field_simp [hε0.ne']
  linarith

private lemma f4_interval_master_bound (ctx : StarCtx) :
    ∃ K₀ : ℝ, 0 < K₀ ∧ ∀ {δ δ' R' R : ℝ},
      0 < δ → δ < δ' → δ' < R' → R' < R → δ ≤ 1 → 1 ≤ R →
      (∫ u in (1 + δ')..(1 + R'), f4 ctx u * (u + 1) / (u - 1) ^ 2) ≤
        ((2 + δ) / δ) * f4 ctx (1 + δ) + 192 * δ + 32 / R + K₀ * f4_D_plus ctx := by
  obtain ⟨K₀, hK₀, hray⟩ := f4_ray_int_bound ctx
  refine ⟨K₀, hK₀, fun {δ δ' R' R} hδ0 hδδ' hδ'R' hR'R hδ1 hR1 => ?_⟩
  have hR0 : 0 < R := by linarith
  let ε₀ : ℝ := min (1 / 4) (min δ (min (δ' - δ) ((R - R') / (1 + R'))))
  have hε₀ : 0 < ε₀ := lt_min (by norm_num) (lt_min hδ0 (lt_min (by linarith) (div_pos (by linarith) (by linarith))))
  let I_val : ℝ := ∫ u in (1 + δ')..(1 + R'), f4 ctx u * (u + 1) / (u - 1) ^ 2
  let LHS (ε : ℝ) : ℝ :=
    (1 + ε * (1 + 1 / δ'))⁻¹ * I_val -
      ((2 + ε + δ) / (1 + ε)) * (f4 ctx (1 + δ) + 2 * ε * (2 + ε + δ) / (1 + ε)) / δ -
      192 * δ - 32 / R
  let RHS (ε : ℝ) : ℝ := K₀ * (f4 ctx (1 + ε) / ε)
  have hid0 : Tendsto (fun ε : ℝ => ε) (𝓝[>] (0 : ℝ)) (𝓝 (0 : ℝ)) :=
    tendsto_nhdsWithin_of_tendsto_nhds tendsto_id
  have hLHS_tend : Tendsto LHS (𝓝[>] (0 : ℝ))
      (𝓝 (I_val - ((2 + δ) / δ) * f4 ctx (1 + δ) - 192 * δ - 32 / R)) := by
    have h1 : Tendsto (fun ε : ℝ => (1 + ε * (1 + 1 / δ'))⁻¹ * I_val) (𝓝[>] (0 : ℝ)) (𝓝 I_val) := by
      have hden : Tendsto (fun ε : ℝ => 1 + ε * (1 + 1 / δ')) (𝓝[>] (0 : ℝ)) (𝓝 1) := by
        simpa using (tendsto_const_nhds (x := (1 : ℝ))).add (hid0.mul_const (1 + 1 / δ'))
      simpa using ((continuousAt_inv₀ one_ne_zero).tendsto.comp hden).mul_const I_val
    have h2a : Tendsto (fun ε : ℝ => (2 + ε + δ) / (1 + ε)) (𝓝[>] (0 : ℝ)) (𝓝 (2 + δ)) := by
      have hnum : Tendsto (fun ε : ℝ => 2 + ε + δ) (𝓝[>] (0 : ℝ)) (𝓝 (2 + δ)) := by
        simpa [add_assoc] using ((tendsto_const_nhds (x := (2 : ℝ))).add hid0).add_const δ
      have hden : Tendsto (fun ε : ℝ => 1 + ε) (𝓝[>] (0 : ℝ)) (𝓝 1) := by
        simpa using (tendsto_const_nhds (x := (1 : ℝ))).add hid0
      have hdiv : Tendsto (fun ε : ℝ => (2 + ε + δ) / (1 + ε)) (𝓝[>] (0 : ℝ)) (𝓝 ((2 + δ) / 1)) :=
        hnum.div hden one_ne_zero
      rwa [div_one] at hdiv
    have h2b : Tendsto (fun ε : ℝ => f4 ctx (1 + δ) + 2 * ε * (2 + ε + δ) / (1 + ε))
        (𝓝[>] (0 : ℝ)) (𝓝 (f4 ctx (1 + δ))) := by
      have hterm : Tendsto (fun ε : ℝ => 2 * ε * ((2 + ε + δ) / (1 + ε))) (𝓝[>] (0 : ℝ)) (𝓝 0) := by
        simpa using (hid0.const_mul 2).mul h2a
      have hsum : Tendsto (fun ε : ℝ => f4 ctx (1 + δ) + 2 * ε * ((2 + ε + δ) / (1 + ε)))
          (𝓝[>] (0 : ℝ)) (𝓝 (f4 ctx (1 + δ))) := by
        simpa using (tendsto_const_nhds (x := f4 ctx (1 + δ))).add hterm
      exact hsum.congr fun ε => by ring
    have h2 : Tendsto (fun ε : ℝ => ((2 + ε + δ) / (1 + ε)) * (f4 ctx (1 + δ) + 2 * ε * (2 + ε + δ) / (1 + ε)) / δ)
        (𝓝[>] (0 : ℝ)) (𝓝 (((2 + δ) / δ) * f4 ctx (1 + δ))) := by
      have := (h2a.mul h2b).div_const δ
      have heq : (2 + δ) * f4 ctx (1 + δ) / δ = ((2 + δ) / δ) * f4 ctx (1 + δ) := by ring
      rwa [heq] at this
    exact ((h1.sub h2).sub_const (192 * δ)).sub_const (32 / R)
  have hRHS_tend : Tendsto RHS (𝓝[>] (0 : ℝ)) (𝓝 (K₀ * f4_D_plus ctx)) :=
    (f4_right_secant_tendsto ctx).const_mul K₀
  have hle_lim : I_val - ((2 + δ) / δ) * f4 ctx (1 + δ) - 192 * δ - 32 / R ≤ K₀ * f4_D_plus ctx := by
    refine le_of_tendsto_of_tendsto hLHS_tend hRHS_tend ?_
    filter_upwards [Ioo_mem_nhdsGT hε₀] with ε ⟨hε0, hε_lt⟩
    have hε4 : ε ≤ 1 / 4 := le_trans hε_lt.le (min_le_left _ _)
    have hε_δ : ε < δ := lt_of_lt_of_le hε_lt (le_trans (min_le_right _ _) (min_le_left _ _))
    have hε_d : ε < δ' - δ :=
      lt_of_lt_of_le hε_lt (le_trans (min_le_right _ _) (le_trans (min_le_right _ _) (min_le_left _ _)))
    have hε_R : ε * (1 + R') < R - R' := by
      have h1 : ε < (R - R') / (1 + R') :=
        lt_of_lt_of_le hε_lt (le_trans (min_le_right _ _) (le_trans (min_le_right _ _) (min_le_right _ _)))
      exact (lt_div_iff₀ (by linarith)).mp h1
    obtain ⟨hint, hbound⟩ := hray hε0 hε4
    let g_ε (τ : ℝ) : ℝ := f4 ctx (1 + ε + τ) - (1 + ε)⁻¹ * f4 ctx ((1 + τ) / (1 + ε))
    let h (t : ℝ) : ℝ := g_ε t⁻¹ / t
    -- Split `∫ t in Ioi 0, h t` into `(0, R⁻¹]`, `(R⁻¹, δ⁻¹]`, `(δ⁻¹, ∞)`
    have hRinv : 0 < R⁻¹ := inv_pos.mpr hR0
    have hinv_le : R⁻¹ ≤ δ⁻¹ := inv_anti₀ hδ0 (by linarith)
    have hδinv : 0 < δ⁻¹ := inv_pos.mpr hδ0
    have hsplit1 : (∫ t in Set.Ioi (0 : ℝ), h t) =
        (∫ t in Set.Ioc (0 : ℝ) R⁻¹, h t) + ∫ t in Set.Ioi R⁻¹, h t := by
      have hu : Set.Ioi (0 : ℝ) = Set.Ioc (0 : ℝ) R⁻¹ ∪ Set.Ioi R⁻¹ := by
        ext t; simp only [Set.mem_Ioi, Set.mem_union, Set.mem_Ioc]
        constructor
        · intro ht; by_cases h1 : t ≤ R⁻¹; exact Or.inl ⟨ht, h1⟩; exact Or.inr (lt_of_not_ge h1)
        · rintro (⟨ht, _⟩ | ht); exact ht; linarith
      rw [hu, MeasureTheory.setIntegral_union (Set.Ioc_disjoint_Ioi_same) measurableSet_Ioi
        (hint.mono_set Set.Ioc_subset_Ioi_self) (hint.mono_set (Set.Ioi_subset_Ioi hRinv.le))]
    have hsplit2 : (∫ t in Set.Ioi R⁻¹, h t) =
        (∫ t in Set.Ioc R⁻¹ δ⁻¹, h t) + ∫ t in Set.Ioi δ⁻¹, h t := by
      have hu : Set.Ioi R⁻¹ = Set.Ioc R⁻¹ δ⁻¹ ∪ Set.Ioi δ⁻¹ := by
        ext t; simp only [Set.mem_Ioi, Set.mem_union, Set.mem_Ioc]
        constructor
        · intro ht; by_cases h1 : t ≤ δ⁻¹; exact Or.inl ⟨ht, h1⟩; exact Or.inr (lt_of_not_ge h1)
        · rintro (⟨ht, _⟩ | ht); exact ht; linarith
      rw [hu, MeasureTheory.setIntegral_union (Set.Ioc_disjoint_Ioi_same) measurableSet_Ioi
        ((hint.mono_set (Set.Ioi_subset_Ioi hRinv.le)).mono_set Set.Ioc_subset_Ioi_self)
        (hint.mono_set (Set.Ioi_subset_Ioi hδinv.le))]
    -- Tail 1: `(0, R⁻¹]` lower bound `-32 * ε / R`
    have htail1 : -32 * ε / R ≤ ∫ t in Set.Ioc (0 : ℝ) R⁻¹, h t := by
      have hconst_int : MeasureTheory.IntegrableOn (fun _ : ℝ => -32 * ε) (Set.Ioc (0 : ℝ) R⁻¹) MeasureTheory.volume :=
        MeasureTheory.integrableOn_const (by simp)
      have hle := MeasureTheory.setIntegral_mono_on hconst_int (hint.mono_set Set.Ioc_subset_Ioi_self)
        measurableSet_Ioc fun t ht => by
          have ht0 : 0 < t := ht.1
          have hτ1 : 1 ≤ t⁻¹ := le_trans hR1 ((le_inv_comm₀ ht0 hR0).mp ht.2)
          have hlow := f4_g_eps_large_lower ctx hε0 hε4 hτ1
          rw [le_div_iff₀ ht0]
          have : -32 * ε / t⁻¹ = -32 * ε * t := by field_simp [ht0.ne']
          linarith
      rw [MeasureTheory.setIntegral_const, smul_eq_mul, MeasureTheory.Measure.real_def,
        Real.volume_Ioc, ENNReal.toReal_ofReal (by linarith), sub_zero] at hle
      have : R⁻¹ * (-32 * ε) = -32 * ε / R := by ring
      linarith
    -- Tail 2: `(δ⁻¹, ∞)` lower bound `-192 * ε * δ`
    have htail2 : -192 * ε * δ ≤ ∫ t in Set.Ioi δ⁻¹, h t := by
      have hsq_int : MeasureTheory.IntegrableOn (fun t : ℝ => (-192 * ε) * (t ^ 2)⁻¹)
          (Set.Ioi δ⁻¹) MeasureTheory.volume := (integrableOn_inv_sq_Ioi hδinv).const_mul (-192 * ε)
      have hle := MeasureTheory.setIntegral_mono_on hsq_int
        (hint.mono_set (Set.Ioi_subset_Ioi hδinv.le)) measurableSet_Ioi fun t ht => by
          have ht0 : 0 < t := lt_trans hδinv ht
          have hτ0 : 0 < t⁻¹ := inv_pos.mpr ht0
          have hτ1 : t⁻¹ ≤ 1 := le_trans (by rw [inv_le_comm₀ ht0 hδ0]; exact (Set.mem_Ioi.mp ht).le) hδ1
          have hlow := f4_g_eps_small_lower ctx hε0 hε4 hτ0 hτ1
          have h1 : (-192 * ε) * (t ^ 2)⁻¹ = (-192 * ε * t⁻¹) / t := by field_simp [ht0.ne']
          rw [h1]
          exact div_le_div_of_nonneg_right hlow ht0.le
      rw [MeasureTheory.integral_const_mul, integral_inv_sq_Ioi hδinv, inv_inv] at hle
      linarith
    -- Middle `(R⁻¹, δ⁻¹]` = interval integral
    have hmid_eq : (∫ t in Set.Ioc R⁻¹ δ⁻¹, h t) = ∫ t in R⁻¹..δ⁻¹, g_ε t⁻¹ / t :=
      (intervalIntegral.integral_of_le hinv_le).symm
    have hmid_lb := f4_mid_interval_bound ctx hδ0 hδδ' hδ'R' hR'R hε0 hε_δ hε_d hε_R
    have hcomb : (1 / ε) * (∫ t in R⁻¹..δ⁻¹, g_ε t⁻¹ / t) - 192 * δ - 32 / R ≤ K₀ * (f4 ctx (1 + ε) / ε) := by
      have h1 : (∫ t in R⁻¹..δ⁻¹, g_ε t⁻¹ / t) + (-32 * ε / R) + (-192 * ε * δ) ≤ K₀ * f4 ctx (1 + ε) := by
        have htot_eq : (∫ t in Set.Ioi (0 : ℝ), h t) =
            (∫ t in Set.Ioc (0 : ℝ) R⁻¹, h t) + (∫ t in R⁻¹..δ⁻¹, g_ε t⁻¹ / t) + ∫ t in Set.Ioi δ⁻¹, h t := by
          rw [hsplit1, hsplit2, hmid_eq]; ring
        have hb' : (∫ t in Set.Ioi (0 : ℝ), h t) ≤ K₀ * f4 ctx (1 + ε) := hbound
        linarith
      have h2 := mul_le_mul_of_nonneg_left h1 (by positivity : 0 ≤ 1 / ε)
      have hl : (1 / ε) * ((∫ t in R⁻¹..δ⁻¹, g_ε t⁻¹ / t) + -32 * ε / R + -192 * ε * δ) =
          (1 / ε) * (∫ t in R⁻¹..δ⁻¹, g_ε t⁻¹ / t) - 32 / R - 192 * δ := by
        field_simp [hε0.ne']; ring
      have hr : (1 / ε) * (K₀ * f4 ctx (1 + ε)) = K₀ * (f4 ctx (1 + ε) / ε) := by ring
      linarith
    dsimp only [LHS, RHS, I_val]
    linarith
  linarith

private lemma f4_D_plus_eq_zero (ctx : StarCtx) : f4_D_plus ctx = 0 := by
  by_contra hne
  have hDpos : 0 < f4_D_plus ctx := lt_of_le_of_ne (f4_D_plus_nonneg ctx) (Ne.symm hne)
  obtain ⟨K₀, _hK₀, hmaster⟩ := f4_interval_master_bound ctx
  let L (δ : ℝ) : ℝ := 2 * f4_D_plus ctx * Real.log (1 / (2 * δ)) - 48
  let U (δ : ℝ) : ℝ := (2 + δ) * (f4 ctx (1 + δ) / δ) + 192 * δ + 16 + K₀ * f4_D_plus ctx
  have hLU : ∀ᶠ δ in 𝓝[>] (0 : ℝ), L δ ≤ U δ := by
    filter_upwards [Ioo_mem_nhdsGT (by norm_num : (0 : ℝ) < 1 / 4)] with δ ⟨hδ0, hδ4⟩
    have hm := hmaster (δ := δ) (δ' := 2 * δ) (R' := 1) (R := 2)
      hδ0 (by linarith) (by linarith) (by norm_num) (by linarith) (by norm_num)
    have hlow_int : L δ ≤ ∫ u in (1 + 2 * δ)..(1 + 1), f4 ctx u * (u + 1) / (u - 1) ^ 2 := by
      have hcomp := intervalIntegral.integral_comp_add_left
        (fun u => f4 ctx u * (u + 1) / (u - 1) ^ 2) 1 (a := 2 * δ) (b := 1)
      have heq : (fun h => f4 ctx (1 + h) * (1 + h + 1) / (1 + h - 1) ^ 2) =
          fun h => f4 ctx (1 + h) * (2 + h) / h ^ 2 := funext fun h => by ring
      rw [heq] at hcomp
      rw [← hcomp]
      have hi1_inv : IntervalIntegrable (fun h : ℝ => 2 * f4_D_plus ctx * h⁻¹) MeasureTheory.volume (2 * δ) 1 :=
        (continuousOn_const.mul ((continuousOn_id : ContinuousOn (fun h : ℝ => h) (Set.Icc (2 * δ) 1)).inv₀
          fun h hh => (by linarith [hh.1] : h ≠ 0))).intervalIntegrable_of_Icc (by linarith)
      have hi1 : IntervalIntegrable (fun h : ℝ => 2 * f4_D_plus ctx * h⁻¹ - 48) MeasureTheory.volume (2 * δ) 1 :=
        hi1_inv.sub intervalIntegrable_const
      have hi2 : IntervalIntegrable (fun h : ℝ => f4 ctx (1 + h) * (2 + h) / h ^ 2) MeasureTheory.volume (2 * δ) 1 :=
        ((((f4_continuousOn ctx).comp (continuous_const.add continuous_id).continuousOn
          fun h hh => by show 0 < 1 + h; linarith [hh.1]).mul (continuous_const.add continuous_id).continuousOn).div
          (continuous_id.pow 2).continuousOn fun h hh => by show h ^ 2 ≠ 0; exact pow_ne_zero 2 (by linarith [hh.1])).intervalIntegrable_of_Icc (by linarith)
      have hpt : ∀ h ∈ Set.Icc (2 * δ) 1,
          2 * f4_D_plus ctx * h⁻¹ - 48 ≤ f4 ctx (1 + h) * (2 + h) / h ^ 2 := fun h hh => by
        have hh0 : 0 < h := by linarith [hh.1]
        have hf := f4_ge_D_plus ctx hh0 hh.2
        have hstep : (f4_D_plus ctx * h - 16 * h ^ 2) * (2 + h) / h ^ 2 ≤ f4 ctx (1 + h) * (2 + h) / h ^ 2 :=
          div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right hf (by linarith)) (by positivity)
        have hstep2 : 2 * f4_D_plus ctx * h⁻¹ - 48 ≤ (f4_D_plus ctx * h - 16 * h ^ 2) * (2 + h) / h ^ 2 := by
          have hid : (f4_D_plus ctx * h - 16 * h ^ 2) * (2 + h) / h ^ 2 =
              f4_D_plus ctx * (2 + h) / h - 16 * (2 + h) := by field_simp [hh0.ne']
          rw [hid]
          have h1 : 2 * f4_D_plus ctx * h⁻¹ ≤ f4_D_plus ctx * (2 + h) / h := by
            rw [le_div_iff₀ hh0]
            have hcancel : 2 * f4_D_plus ctx * h⁻¹ * h = 2 * f4_D_plus ctx := by field_simp [hh0.ne']
            nlinarith
          linarith [hh.2]
        exact le_trans hstep2 hstep
      have hle := intervalIntegral.integral_mono_on (by linarith) hi1 hi2 hpt
      have hcalc : (∫ h in (2 * δ)..(1 : ℝ), (2 * f4_D_plus ctx * h⁻¹ - 48)) =
          2 * f4_D_plus ctx * Real.log (1 / (2 * δ)) - 48 * (1 - 2 * δ) := by
        rw [intervalIntegral.integral_sub hi1_inv intervalIntegrable_const,
          intervalIntegral.integral_const_mul, integral_inv_of_pos (by linarith) one_pos,
          intervalIntegral.integral_const, smul_eq_mul]; ring
      rw [hcalc] at hle
      dsimp only [L]; linarith
    have hrhs_eq : ((2 + δ) / δ) * f4 ctx (1 + δ) + 192 * δ + 32 / 2 + K₀ * f4_D_plus ctx = U δ := by
      dsimp only [U]; ring
    linarith
  have hU_tend : Tendsto U (𝓝[>] (0 : ℝ)) (𝓝 ((2 + K₀) * f4_D_plus ctx + 16)) := by
    have hid0 : Tendsto (fun δ : ℝ => δ) (𝓝[>] (0 : ℝ)) (𝓝 (0 : ℝ)) :=
      tendsto_nhdsWithin_of_tendsto_nhds tendsto_id
    have h1 := ((tendsto_const_nhds (x := (2 : ℝ))).add hid0).mul (f4_right_secant_tendsto ctx)
    have h2 := hid0.const_mul 192
    have h3 := ((h1.add h2).add_const 16).add_const (K₀ * f4_D_plus ctx)
    have hval : (2 + 0) * f4_D_plus ctx + 192 * 0 + 16 + K₀ * f4_D_plus ctx = (2 + K₀) * f4_D_plus ctx + 16 := by ring
    rwa [hval] at h3
  have hL_top : Tendsto L (𝓝[>] (0 : ℝ)) atTop := by
    have hinv_top : Tendsto (fun δ : ℝ => 1 / (2 * δ)) (𝓝[>] (0 : ℝ)) atTop := by
      have hid0 : Tendsto (fun δ : ℝ => δ) (𝓝[>] (0 : ℝ)) (𝓝 (0 : ℝ)) :=
        tendsto_nhdsWithin_of_tendsto_nhds tendsto_id
      have h2δ : Tendsto (fun δ : ℝ => 2 * δ) (𝓝[>] (0 : ℝ)) (𝓝[>] (0 : ℝ)) := by
        refine tendsto_nhdsWithin_iff.mpr ⟨?_, ?_⟩
        · simpa using hid0.const_mul 2
        · filter_upwards [self_mem_nhdsWithin] with δ (hδ : 0 < δ)
          show 0 < 2 * δ; linarith
      have hcomp : Tendsto (fun δ : ℝ => (2 * δ)⁻¹) (𝓝[>] (0 : ℝ)) atTop :=
        tendsto_inv_nhdsGT_zero.comp h2δ
      exact hcomp.congr fun δ => (one_div (2 * δ)).symm
    have hlog_top : Tendsto (fun δ : ℝ => Real.log (1 / (2 * δ))) (𝓝[>] (0 : ℝ)) atTop :=
      Real.tendsto_log_atTop.comp hinv_top
    exact (hlog_top.const_mul_atTop (by positivity : 0 < 2 * f4_D_plus ctx)).atTop_add tendsto_const_nhds
  have hU_bdd : ∀ᶠ δ in 𝓝[>] (0 : ℝ), U δ < (2 + K₀) * f4_D_plus ctx + 17 :=
    hU_tend.eventually (Iio_mem_nhds (by linarith))
  have hL_gt : ∀ᶠ δ in 𝓝[>] (0 : ℝ), (2 + K₀) * f4_D_plus ctx + 17 < L δ :=
    hL_top.eventually (eventually_gt_atTop _)
  obtain ⟨δ, h1, h2, h3⟩ := (hLU.and (hU_bdd.and hL_gt)).exists
  linarith

private lemma f4_eq_zero (ctx : StarCtx) {x : ℝ} (hx : 0 < x) : f4 ctx x = 0 := by
  suffices hgt1 : ∀ y : ℝ, 1 < y → f4 ctx y = 0 by
    rcases lt_trichotomy x 1 with hx1 | rfl | hx1
    · have hinv : 1 < x⁻¹ := one_lt_inv_iff₀.mpr ⟨hx, hx1⟩
      have h := f4_inv ctx hx
      rw [hgt1 x⁻¹ hinv] at h
      exact (mul_eq_zero.mp h.symm).resolve_left hx.ne'
    · exact f4_one ctx
    · exact hgt1 x hx1
  intro y hy
  obtain ⟨K₀, _hK₀, hmaster⟩ := f4_interval_master_bound ctx
  let δ' : ℝ := (y - 1) / 2
  let R' : ℝ := 2 * (y - 1)
  have hδ'0 : 0 < δ' := by dsimp only [δ']; linarith
  have hδ'R' : δ' < R' := by dsimp only [δ', R']; linarith
  let I_val : ℝ := ∫ u in (1 + δ')..(1 + R'), f4 ctx u * (u + 1) / (u - 1) ^ 2
  have hI_le : I_val ≤ 0 := by
    have hfor_δ : ∀ {δ : ℝ}, 0 < δ → δ < δ' → δ ≤ 1 →
        I_val ≤ ((2 + δ) / δ) * f4 ctx (1 + δ) + 192 * δ := by
      intro δ hδ0 hδδ' hδ1
      have hlim_R : Tendsto (fun R : ℝ => ((2 + δ) / δ) * f4 ctx (1 + δ) + 192 * δ + 32 / R)
          atTop (𝓝 (((2 + δ) / δ) * f4 ctx (1 + δ) + 192 * δ)) := by
        have h1 : Tendsto (fun R : ℝ => ((2 + δ) / δ) * f4 ctx (1 + δ) + 192 * δ + 32 * R⁻¹)
            atTop (𝓝 (((2 + δ) / δ) * f4 ctx (1 + δ) + 192 * δ)) := by
          simpa using (tendsto_const_nhds.add ((tendsto_inv_atTop_zero (𝕜 := ℝ)).const_mul 32))
        exact h1.congr fun R => by ring
      refine ge_of_tendsto hlim_R ?_
      filter_upwards [eventually_gt_atTop (max R' 1)] with R hR
      have hm := hmaster hδ0 hδδ' hδ'R' (lt_of_le_of_lt (le_max_left _ _) hR) hδ1
        (le_of_lt (lt_of_le_of_lt (le_max_right _ _) hR))
      rw [f4_D_plus_eq_zero ctx, mul_zero, add_zero] at hm
      exact hm
    have hid0 : Tendsto (fun δ : ℝ => δ) (𝓝[>] (0 : ℝ)) (𝓝 (0 : ℝ)) :=
      tendsto_nhdsWithin_of_tendsto_nhds tendsto_id
    have hlim_δ : Tendsto (fun δ : ℝ => (2 + δ) * (f4 ctx (1 + δ) / δ) + 192 * δ)
        (𝓝[>] (0 : ℝ)) (𝓝 (0 : ℝ)) := by
      have h1 := ((tendsto_const_nhds (x := (2 : ℝ))).add hid0).mul (f4_right_secant_tendsto ctx)
      rw [f4_D_plus_eq_zero ctx] at h1
      simpa using h1.add (hid0.const_mul 192)
    refine ge_of_tendsto hlim_δ ?_
    filter_upwards [Ioo_mem_nhdsGT (lt_min hδ'0 zero_lt_one)] with δ ⟨hδ0, hδm⟩
    have h1 := hfor_δ hδ0 (lt_of_lt_of_le hδm (min_le_left _ _)) (le_trans hδm.le (min_le_right _ _))
    have heq : ((2 + δ) / δ) * f4 ctx (1 + δ) + 192 * δ = (2 + δ) * (f4 ctx (1 + δ) / δ) + 192 * δ := by ring
    linarith
  have hcont : ContinuousOn (fun u : ℝ => f4 ctx u * (u + 1) / (u - 1) ^ 2) (Set.Icc (1 + δ') (1 + R')) :=
    (((f4_continuousOn ctx).mono (fun u hu => by show 0 < u; linarith [hu.1])).mul
      (continuous_id.add continuous_const).continuousOn).div
      ((continuous_id.sub continuous_const).pow 2).continuousOn
      fun u hu => by show (u - 1) ^ 2 ≠ 0; exact pow_ne_zero 2 (by linarith [hu.1])
  have hnn : ∀ u ∈ Set.Icc (1 + δ') (1 + R'), 0 ≤ f4 ctx u * (u + 1) / (u - 1) ^ 2 := fun u hu =>
    div_nonneg (mul_nonneg (f4_nonneg ctx (by linarith [hu.1])) (by linarith [hu.1])) (sq_nonneg _)
  have hzero := eq_zero_of_continuousOn_nonneg_integral_le_zero (by linarith) hcont hnn hI_le
    y ⟨by dsimp only [δ']; linarith, by dsimp only [R']; linarith⟩
  have hfac : (y + 1) / (y - 1) ^ 2 ≠ 0 := div_ne_zero (by linarith) (pow_ne_zero 2 (by linarith))
  have hmul : f4 ctx y * ((y + 1) / (y - 1) ^ 2) = 0 := by rw [← mul_div_assoc]; exact hzero
  exact (mul_eq_zero.mp hmul).resolve_right hfac

private lemma D4_symm_exact (ctx : StarCtx) {b : ℝ} (hb : 0 < b) :
    D4 ctx ![1, 1, b, b] = 2 + 2 * b ^ 2 / (1 + b) := by
  have h := f4_eq_zero ctx (inv_pos.mpr hb)
  rw [f4_eq ctx (inv_pos.mpr hb), inv_inv] at h
  have h1 : 2 / (b⁻¹ * (1 + b⁻¹)) = 2 * b ^ 2 / (1 + b) := by
    field_simp [hb.ne', (by linarith : (1 : ℝ) + b ≠ 0), (by positivity : (1 : ℝ) + b⁻¹ ≠ 0)]; ring
  linarith

/-! ## Section 5C: Theorem 4.5, Step 2 (`D_3(1, 1, 1) = 8 / 3`) -/

private def Θ3 (ctx : StarCtx) (w : Fin 3 → ℝ) : ℝ :=
  ΘStar ctx (by omega : 2 < 3) Fin.castSucc w

private lemma Θ3_eq (ctx : StarCtx) (w : Fin 3 → ℝ) :
    Θ3 ctx w = D3 ctx (fun i => (w i)⁻¹) - (∑ i : Fin 3, (w i)⁻¹) + (∑ i : Fin 3, w i)⁻¹ := by
  unfold Θ3 ΘStar ΔStar DkStar D3 starPrice3
  rw [Hk_inv_vec w]
  have h3 : (((3 : ℕ) : ℝ) - 2) ^ 2 = 1 := by norm_num
  rw [h3, one_mul]; ring

private lemma Θ3_nonneg (ctx : StarCtx) {w : Fin 3 → ℝ} (hw : ∀ i, 0 < w i) : 0 ≤ Θ3 ctx w := by
  let a : Fin 3 → ℝ := fun i => (w i)⁻¹
  have ha : ∀ i, 0 < a i := fun i => inv_pos.mpr (hw i)
  obtain ⟨H, _hH, hscale, hdist⟩ := starPrice3_some ctx ha
  have hlow := SimpleOmega94.kstar_upper_and_rigidity.2.1.1 ctx.F (by omega : 2 < 3) H a ha hdist
    (uStar_three_pos ha)
  unfold Θ3 ΘStar ΔStar DkStar
  change 0 ≤ D3 ctx a - _
  rw [← hscale]
  exact sub_nonneg.mpr hlow

private lemma Θ3_le_inv_sum (ctx : StarCtx) {w : Fin 3 → ℝ} (hw : ∀ i, 0 < w i) :
    Θ3 ctx w ≤ (∑ i : Fin 3, w i)⁻¹ := by
  rw [Θ3_eq]
  have hsum := ray_scale_le_sum ctx (by omega : 2 < 3) Fin.castSucc (w := fun i => (w i)⁻¹)
    (fun i => inv_nonneg.mpr (hw i).le)
  change D3 ctx (fun i => (w i)⁻¹) ≤ ∑ i : Fin 3, (w i)⁻¹ at hsum
  linarith

private lemma Θ3_scale (ctx : StarCtx) {w : Fin 3 → ℝ} (hw : ∀ i, 0 < w i) {c : ℝ} (hc : 0 < c) :
    Θ3 ctx (fun i => c * w i) = c⁻¹ * Θ3 ctx w :=
  ΘStar_scale ctx (by omega : 2 < 3) Fin.castSucc w hw hc

private lemma Θ3_perm (ctx : StarCtx) (σ : Equiv.Perm (Fin 3)) {w : Fin 3 → ℝ} (hw : ∀ i, 0 < w i) :
    Θ3 ctx (w ∘ σ) = Θ3 ctx w := by
  rw [Θ3_eq, Θ3_eq]
  have hD := D3_perm ctx σ (fun i => (w i)⁻¹) (fun i => inv_nonneg.mpr (hw i).le)
  have hsum1 : ∑ i : Fin 3, (w (σ i))⁻¹ = ∑ i : Fin 3, (w i)⁻¹ := Equiv.sum_comp σ (fun i => (w i)⁻¹)
  have hsum2 : ∑ i : Fin 3, w (σ i) = ∑ i : Fin 3, w i := Equiv.sum_comp σ w
  change D3 ctx ((fun i => (w i)⁻¹) ∘ σ) - _ + _ = _
  rw [hD]; simp only [Function.comp_apply]; rw [hsum1, hsum2]

private lemma Θ3_continuousOn (ctx : StarCtx) :
    ContinuousOn (Θ3 ctx) { w : Fin 3 → ℝ | ∀ i, 0 < w i } :=
  ΘStar_continuousOn ctx (by omega : 2 < 3) Fin.castSucc (Fin.castSucc_injective 3)

private lemma Θ3_update_bounds (ctx : StarCtx) {w : Fin 3 → ℝ} (hw : ∀ i, 0 < w i)
    (i₀ : Fin 3) {c : ℝ} (hc : 0 ≤ c) :
    let w' : Fin 3 → ℝ := Function.update w i₀ (w i₀ + c)
    (Θ3 ctx w - (∑ i, w i)⁻¹ ≤ Θ3 ctx w' - (∑ i, w' i)⁻¹) ∧
    -(c / (∑ i, w i) ^ 2) ≤ Θ3 ctx w' - Θ3 ctx w ∧
    Θ3 ctx w' - Θ3 ctx w ≤ c / (w i₀) ^ 2 ∧
    |Θ3 ctx w' - Θ3 ctx w| ≤ c / (w i₀) ^ 2 := by
  intro w'
  have hw' : ∀ i, 0 < w' i := fun i => by
    dsimp only [w']; by_cases h : i = i₀
    · subst h; rw [Function.update_self]; linarith [hw i]
    · rw [Function.update_of_ne h]; exact hw i
  let u₁ : ℝ := (w i₀ + c)⁻¹
  let u₂ : ℝ := (w i₀)⁻¹
  have hu₁ : 0 < u₁ := inv_pos.mpr (by linarith [hw i₀])
  have hu₂ : 0 < u₂ := inv_pos.mpr (hw i₀)
  have hu_le : u₁ ≤ u₂ := inv_anti₀ (hw i₀) (by linarith)
  have hwi₀ : 0 < w i₀ := hw i₀
  have hdu_le : u₂ - u₁ ≤ c / (w i₀) ^ 2 := by
    have hdu : u₂ - u₁ = c / (w i₀ * (w i₀ + c)) := by
      dsimp only [u₁, u₂]; field_simp [hwi₀.ne', (by linarith : w i₀ + c ≠ 0)]; ring
    rw [hdu]; exact div_le_div_of_nonneg_left hc (by positivity) (by nlinarith)
  have hD_nn : 0 ≤ D3 ctx (fun i => (w i)⁻¹) - D3 ctx (fun i => (w' i)⁻¹) := by
    have hm := D3_mono ctx (a := fun i => (w' i)⁻¹) (b := fun i => (w i)⁻¹)
      (fun i => inv_pos.mpr (hw' i)) (fun i => by
        dsimp only [w']; by_cases h : i = i₀
        · subst h; rw [Function.update_self]; exact hu_le
        · rw [Function.update_of_ne h])
    linarith
  have hD_le : D3 ctx (fun i => (w i)⁻¹) - D3 ctx (fun i => (w' i)⁻¹) ≤ u₂ - u₁ := by
    have hsub := ray_scale_sub_le ctx (by omega : 2 < 3) Fin.castSucc (Fin.castSucc_injective 3)
      (a := fun i => (w' i)⁻¹) (b := fun i => (w i)⁻¹)
      (fun i => inv_pos.mpr (hw' i)) (fun i => inv_pos.mpr (hw i))
    have hsum : ∑ i : Fin 3, |(w i)⁻¹ - (w' i)⁻¹| = u₂ - u₁ := by
      rw [Finset.sum_eq_single i₀]
      · dsimp only [w', u₁, u₂]; rw [Function.update_self, abs_of_nonneg (sub_nonneg.mpr hu_le)]
      · intro i _ hi; dsimp only [w']; rw [Function.update_of_ne hi, sub_self, abs_zero]
      · intro h; exact absurd (Finset.mem_univ _) h
    rw [hsum] at hsub
    have h1 := le_of_abs_le hsub
    change D3 ctx (fun i => (w i)⁻¹) - D3 ctx (fun i => (w' i)⁻¹) ≤ u₂ - u₁ at h1
    exact h1
  have hsum_inv : (∑ i : Fin 3, (w' i)⁻¹) - (∑ i : Fin 3, (w i)⁻¹) = -(u₂ - u₁) := by
    rw [← Finset.add_sum_erase Finset.univ (fun i => (w' i)⁻¹) (Finset.mem_univ i₀),
      ← Finset.add_sum_erase Finset.univ (fun i => (w i)⁻¹) (Finset.mem_univ i₀)]
    have hrest : ∑ i ∈ Finset.univ.erase i₀, (w' i)⁻¹ = ∑ i ∈ Finset.univ.erase i₀, (w i)⁻¹ :=
      Finset.sum_congr rfl fun i hi => by dsimp only [w']; rw [Function.update_of_ne (Finset.ne_of_mem_erase hi)]
    rw [hrest]; dsimp only [w', u₁, u₂]; rw [Function.update_self]; ring
  have hsum_w : ∑ i : Fin 3, w' i = (∑ i : Fin 3, w i) + c := by
    rw [← Finset.add_sum_erase Finset.univ w' (Finset.mem_univ i₀),
      ← Finset.add_sum_erase Finset.univ w (Finset.mem_univ i₀)]
    have hrest : ∑ i ∈ Finset.univ.erase i₀, w' i = ∑ i ∈ Finset.univ.erase i₀, w i :=
      Finset.sum_congr rfl fun i hi => by dsimp only [w']; rw [Function.update_of_ne (Finset.ne_of_mem_erase hi)]
    rw [hrest]; dsimp only [w']; rw [Function.update_self]; ring
  have hS_pos : 0 < ∑ i : Fin 3, w i := Finset.sum_pos (fun i _ => hw i) Finset.univ_nonempty
  have hS_ge : w i₀ ≤ ∑ i : Fin 3, w i :=
    Finset.single_le_sum (fun i _ => (hw i).le) (Finset.mem_univ i₀)
  have hSinv_le : (∑ i : Fin 3, w' i)⁻¹ - (∑ i : Fin 3, w i)⁻¹ ≤ 0 := by
    rw [hsum_w]; have := inv_anti₀ hS_pos (by linarith : ∑ i : Fin 3, w i ≤ (∑ i : Fin 3, w i) + c); linarith
  have hSinv_ge : -(c / (∑ i : Fin 3, w i) ^ 2) ≤ (∑ i : Fin 3, w' i)⁻¹ - (∑ i : Fin 3, w i)⁻¹ := by
    rw [hsum_w]
    have hdiff : (∑ i : Fin 3, w i)⁻¹ - ((∑ i : Fin 3, w i) + c)⁻¹ =
        c / ((∑ i : Fin 3, w i) * ((∑ i : Fin 3, w i) + c)) := by
      field_simp [hS_pos.ne', (by linarith : (∑ i : Fin 3, w i) + c ≠ 0)]; ring
    have hle : c / ((∑ i : Fin 3, w i) * ((∑ i : Fin 3, w i) + c)) ≤ c / (∑ i : Fin 3, w i) ^ 2 :=
      div_le_div_of_nonneg_left hc (by positivity) (by nlinarith)
    linarith
  have hS_cmp : c / (∑ i : Fin 3, w i) ^ 2 ≤ c / (w i₀) ^ 2 :=
    div_le_div_of_nonneg_left hc (by positivity) (by nlinarith)
  have hΘ_diff : (Θ3 ctx w' - (∑ i, w' i)⁻¹) - (Θ3 ctx w - (∑ i, w i)⁻¹) =
      (u₂ - u₁) - (D3 ctx (fun i => (w i)⁻¹) - D3 ctx (fun i => (w' i)⁻¹)) := by
    rw [Θ3_eq, Θ3_eq]; linarith
  refine ⟨by linarith, by linarith, by linarith, ?_⟩
  rw [abs_le]; constructor <;> linarith

private lemma Θ3_symm_le_two_div_cube (ctx : StarCtx) {R : ℝ} (hR : 1 ≤ R) :
    Θ3 ctx ![1, 1, R] ≤ 2 / R ^ 3 := by
  have hR0 : 0 < R := by linarith
  have hinv : (fun i : Fin 3 => (![1, 1, R] : Fin 3 → ℝ) i)⁻¹ = ![1, 1, R⁻¹] := by
    funext i; fin_cases i <;> simp
  have hD3_le : D3 ctx ![1, 1, R⁻¹] ≤ D4 ctx ![1, 1, R⁻¹, R⁻¹] := by
    have h := D3_le_D4 ctx ![1, 1, R⁻¹, R⁻¹]
    have hvec : (fun i : Fin 3 => (![1, 1, R⁻¹, R⁻¹] : Fin 4 → ℝ) i.castSucc) = ![1, 1, R⁻¹] := by
      funext i; fin_cases i <;> rfl
    rwa [hvec] at h
  have hD4_eq := D4_symm_exact ctx (inv_pos.mpr hR0)
  unfold Θ3 ΘStar ΔStar
  have hvec2 : (fun i : Fin 3 => ((![1, 1, R] : Fin 3 → ℝ) i)⁻¹) = ![1, 1, R⁻¹] := by
    funext i; fin_cases i <;> simp
  change D3 ctx (fun i => ((![1, 1, R] : Fin 3 → ℝ) i)⁻¹) - DkStar (fun i => ((![1, 1, R] : Fin 3 → ℝ) i)⁻¹) ≤ _
  rw [hvec2, DkStar_three_symm (inv_pos.mpr hR0)]
  have hdiff_eq : (2 + 2 * (R⁻¹) ^ 2 / (1 + R⁻¹)) - (2 + 2 * (R⁻¹) ^ 2 / (1 + 2 * R⁻¹)) =
      2 / (R * (R + 1) * (R + 2)) := by
    field_simp [hR0.ne', (by positivity : (1 : ℝ) + R⁻¹ ≠ 0), (by positivity : (1 : ℝ) + 2 * R⁻¹ ≠ 0),
      (by linarith : R + 1 ≠ 0), (by linarith : R + 2 ≠ 0)]; ring
  have hle_cube : 2 / (R * (R + 1) * (R + 2)) ≤ 2 / R ^ 3 :=
    div_le_div_of_nonneg_left (by norm_num) (by positivity) (by nlinarith)
  linarith

private def Θ3_bar (ctx : StarCtx) (w₀ w₁ : ℝ) : ℝ :=
  sInf ((fun r : ℝ => Θ3 ctx ![w₀, w₁, r] - (w₀ + w₁ + r)⁻¹) '' Set.Ioi (0 : ℝ)) + (w₀ + w₁)⁻¹

private lemma Θ3_tendsto_bar (ctx : StarCtx) {w₀ w₁ : ℝ} (hw₀ : 0 < w₀) (hw₁ : 0 < w₁) :
    Tendsto (fun r : ℝ => Θ3 ctx ![w₀, w₁, r]) (𝓝[>] (0 : ℝ)) (𝓝 (Θ3_bar ctx w₀ w₁)) := by
  let g (r : ℝ) : ℝ := Θ3 ctx ![w₀, w₁, r] - (w₀ + w₁ + r)⁻¹
  let S : Set ℝ := g '' Set.Ioi (0 : ℝ)
  have hne : S.Nonempty := ⟨g 1, ⟨1, Set.mem_Ioi.mpr (zero_lt_one (α := ℝ)), rfl⟩⟩
  have hbdd : BddBelow S := by
    refine ⟨-(w₀ + w₁)⁻¹, ?_⟩
    rintro _ ⟨r, hr, rfl⟩
    have hr0 : 0 < r := hr
    have hnn := Θ3_nonneg ctx (w := ![w₀, w₁, r]) (fun i => by fin_cases i <;> simp [hw₀, hw₁, hr0])
    have hinv : (w₀ + w₁ + r)⁻¹ ≤ (w₀ + w₁)⁻¹ := inv_anti₀ (by linarith) (by linarith)
    dsimp only [g]; linarith
  have hmono : ∀ {r₁ r₂ : ℝ}, 0 < r₁ → r₁ ≤ r₂ → g r₁ ≤ g r₂ := fun {r₁ r₂} hr₁ hle => by
    have hb := (Θ3_update_bounds ctx (w := ![w₀, w₁, r₁])
      (fun i => by fin_cases i <;> simp [hw₀, hw₁, hr₁]) (2 : Fin 3) (sub_nonneg.mpr hle)).1
    have hupd : Function.update (![w₀, w₁, r₁] : Fin 3 → ℝ) 2 ((![w₀, w₁, r₁] : Fin 3 → ℝ) 2 + (r₂ - r₁)) =
        ![w₀, w₁, r₂] := by funext i; fin_cases i <;> simp
    have hs1 : ∑ i : Fin 3, (![w₀, w₁, r₁] : Fin 3 → ℝ) i = w₀ + w₁ + r₁ := by
      rw [Fin.sum_univ_three]; simp
    have hs2 : ∑ i : Fin 3, (![w₀, w₁, r₂] : Fin 3 → ℝ) i = w₀ + w₁ + r₂ := by
      rw [Fin.sum_univ_three]; simp
    rw [hupd, hs1, hs2] at hb; exact hb
  have hg_tend : Tendsto g (𝓝[>] (0 : ℝ)) (𝓝 (sInf S)) := by
    rw [Metric.tendsto_nhds]
    intro ε hε
    obtain ⟨_, ⟨r₀, hr₀, rfl⟩, hlt⟩ := Real.lt_sInf_add_pos hne hε
    filter_upwards [Ioo_mem_nhdsGT hr₀] with r ⟨hr0, hr_lt⟩
    have hlow : sInf S ≤ g r := csInf_le hbdd ⟨r, hr0, rfl⟩
    have hup : g r ≤ g r₀ := hmono hr0 hr_lt.le
    rw [Real.dist_eq, abs_lt]; constructor <;> linarith
  have hinv_tend : Tendsto (fun r : ℝ => (w₀ + w₁ + r)⁻¹) (𝓝[>] (0 : ℝ)) (𝓝 (w₀ + w₁)⁻¹) := by
    have hid0 : Tendsto (fun r : ℝ => r) (𝓝[>] (0 : ℝ)) (𝓝 (0 : ℝ)) :=
      tendsto_nhdsWithin_of_tendsto_nhds tendsto_id
    have hsum : Tendsto (fun r : ℝ => w₀ + w₁ + r) (𝓝[>] (0 : ℝ)) (𝓝 (w₀ + w₁)) := by
      simpa using (tendsto_const_nhds (x := w₀ + w₁)).add hid0
    exact (continuousAt_inv₀ (by linarith : w₀ + w₁ ≠ 0)).tendsto.comp hsum
  have hadd := hg_tend.add hinv_tend
  refine hadd.congr fun r => ?_
  dsimp only [g]; ring

private lemma Θ3_bar_nonneg (ctx : StarCtx) {w₀ w₁ : ℝ} (hw₀ : 0 < w₀) (hw₁ : 0 < w₁) :
    0 ≤ Θ3_bar ctx w₀ w₁ := by
  refine ge_of_tendsto (Θ3_tendsto_bar ctx hw₀ hw₁) ?_
  filter_upwards [self_mem_nhdsWithin] with r (hr : 0 < r)
  exact Θ3_nonneg ctx fun i => by fin_cases i <;> simp [hw₀, hw₁, hr]

private lemma Θ3_bar_symm (ctx : StarCtx) {w₀ w₁ : ℝ} (hw₀ : 0 < w₀) (hw₁ : 0 < w₁) :
    Θ3_bar ctx w₁ w₀ = Θ3_bar ctx w₀ w₁ := by
  have h1 := Θ3_tendsto_bar ctx hw₁ hw₀
  have h2 := Θ3_tendsto_bar ctx hw₀ hw₁
  have heq : (fun r : ℝ => Θ3 ctx ![w₁, w₀, r]) =ᶠ[𝓝[>] (0 : ℝ)] fun r => Θ3 ctx ![w₀, w₁, r] := by
    filter_upwards [self_mem_nhdsWithin] with r (hr : 0 < r)
    have hp := Θ3_perm ctx (Equiv.swap (0 : Fin 3) 1) (w := ![w₀, w₁, r])
      (fun i => by fin_cases i <;> simp [hw₀, hw₁, hr])
    have hcomp : (![w₀, w₁, r] : Fin 3 → ℝ) ∘ ⇑(Equiv.swap (0 : Fin 3) 1) = ![w₁, w₀, r] := by
      funext i; fin_cases i <;> simp [Equiv.swap_apply_def]
    rwa [hcomp] at hp
  exact tendsto_nhds_unique (h1.congr' heq) h2

private lemma Θ3_bar_continuousOn_left (ctx : StarCtx) {w₁ : ℝ} (hw₁ : 0 < w₁) :
    ContinuousOn (fun w₀ : ℝ => Θ3_bar ctx w₀ w₁) (Set.Ioi (0 : ℝ)) := by
  rw [Metric.continuousOn_iff]
  intro w₀ hw₀ ε hε
  have hw₀0 : 0 < w₀ := hw₀
  let δ : ℝ := min (w₀ / 2) (ε * (w₀ / 2) ^ 2 / 2)
  have hδ : 0 < δ := lt_min (by positivity) (by positivity)
  refine ⟨δ, hδ, fun y hy hdist => ?_⟩
  have hy0 : 0 < y := hy
  have hmin : w₀ / 2 ≤ min w₀ y := by
    rw [Real.dist_eq, abs_lt] at hdist
    have hδ1 : δ ≤ w₀ / 2 := min_le_left _ _
    exact le_min (by linarith) (by linarith)
  have hlip_r : ∀ r : ℝ, 0 < r → |Θ3 ctx ![y, w₁, r] - Θ3 ctx ![w₀, w₁, r]| ≤ |y - w₀| / (w₀ / 2) ^ 2 := by
    intro r hr
    rcases le_total w₀ y with hwy | hyw
    · have hb := (Θ3_update_bounds ctx (w := ![w₀, w₁, r])
        (fun i => by fin_cases i <;> simp [hw₀0, hw₁, hr]) (0 : Fin 3) (sub_nonneg.mpr hwy)).2.2.2
      have hupd : Function.update (![w₀, w₁, r] : Fin 3 → ℝ) 0 ((![w₀, w₁, r] : Fin 3 → ℝ) 0 + (y - w₀)) =
          ![y, w₁, r] := by funext i; fin_cases i <;> simp
      rw [hupd] at hb
      simp only [Matrix.cons_val_zero] at hb
      rw [abs_of_nonneg (sub_nonneg.mpr hwy)]
      exact hb.trans (div_le_div_of_nonneg_left (sub_nonneg.mpr hwy) (by positivity) (by nlinarith))
    · have hb := (Θ3_update_bounds ctx (w := ![y, w₁, r])
        (fun i => by fin_cases i <;> simp [hy0, hw₁, hr]) (0 : Fin 3) (sub_nonneg.mpr hyw)).2.2.2
      have hupd : Function.update (![y, w₁, r] : Fin 3 → ℝ) 0 ((![y, w₁, r] : Fin 3 → ℝ) 0 + (w₀ - y)) =
          ![w₀, w₁, r] := by funext i; fin_cases i <;> simp
      rw [hupd] at hb
      simp only [Matrix.cons_val_zero] at hb
      rw [abs_sub_comm (Θ3 ctx ![y, w₁, r]), abs_sub_comm y, abs_of_nonneg (sub_nonneg.mpr hyw)]
      have hy_ge : w₀ / 2 ≤ y := le_trans hmin (min_le_right _ _)
      exact hb.trans (div_le_div_of_nonneg_left (sub_nonneg.mpr hyw) (by positivity) (by nlinarith))
  have hlim : |Θ3_bar ctx y w₁ - Θ3_bar ctx w₀ w₁| ≤ |y - w₀| / (w₀ / 2) ^ 2 := by
    have ht := ((Θ3_tendsto_bar ctx hy0 hw₁).sub (Θ3_tendsto_bar ctx hw₀0 hw₁)).abs
    refine le_of_tendsto ht ?_
    filter_upwards [self_mem_nhdsWithin] with r (hr : 0 < r)
    exact hlip_r r hr
  rw [Real.dist_eq] at hdist ⊢
  have hδ2 : δ ≤ ε * (w₀ / 2) ^ 2 / 2 := min_le_right _ _
  have hlt : |y - w₀| / (w₀ / 2) ^ 2 < ε := by
    rw [div_lt_iff₀ (by positivity)]
    have h1 : |y - w₀| < ε * (w₀ / 2) ^ 2 / 2 := lt_of_lt_of_le hdist hδ2
    have h2 : 0 < ε * (w₀ / 2) ^ 2 := by positivity
    linarith
  exact lt_of_le_of_lt hlim hlt

private lemma Θ3_ray_dom_bound (ctx : StarCtx) {a : Fin 3 → ℝ} (ha : ∀ i, 0 < a i)
    (r₁ r₂ : Fin 3) {ε' t : ℝ} (hε' : 0 < ε') (hε'1 : ε' ≤ 1) (ht : 0 < t) :
    let v : Fin 3 → ℝ := fun i => (a i)⁻¹
    let v_min : ℝ := min (v 0) (min (v 1) (v 2))
    let s₁ : Fin 3 → ℝ := Function.update (fun _ => ε') r₁ 1
    let s₂ : Fin 3 → ℝ := Function.update (fun _ => ε') r₂ 1
    ‖Θ3 ctx (fun i => s₁ i + t * v i) - Θ3 ctx (fun i => s₂ i + t * v i)‖ ≤
      if t ≤ 1 then 1 else (6 / v_min ^ 2) * (t ^ 2)⁻¹ := by
  intro v v_min s₁ s₂
  have hv : ∀ i, 0 < v i := fun i => inv_pos.mpr (ha i)
  have hv_min_pos : 0 < v_min := lt_min (hv 0) (lt_min (hv 1) (hv 2))
  have hv_ge : ∀ i : Fin 3, v_min ≤ v i := fun i => by
    fin_cases i
    · exact min_le_left _ _
    · exact le_trans (min_le_right _ _) (min_le_left _ _)
    · exact le_trans (min_le_right _ _) (min_le_right _ _)
  have hs_pos : ∀ (r : Fin 3) (i : Fin 3), 0 < Function.update (fun _ : Fin 3 => ε') r 1 i := fun r i => by
    by_cases h : i = r
    · subst h; rw [Function.update_self]; exact zero_lt_one
    · rw [Function.update_of_ne h]; exact hε'
  have hs_le1 : ∀ (r : Fin 3) (i : Fin 3), Function.update (fun _ : Fin 3 => ε') r 1 i ≤ 1 := fun r i => by
    by_cases h : i = r
    · subst h; rw [Function.update_self]
    · rw [Function.update_of_ne h]; exact hε'1
  rw [Real.norm_eq_abs]
  split_ifs with ht1
  · have h1_nn : 0 ≤ Θ3 ctx (fun i => s₁ i + t * v i) :=
      Θ3_nonneg ctx fun i => add_pos (hs_pos r₁ i) (mul_pos ht (hv i))
    have h2_nn : 0 ≤ Θ3 ctx (fun i => s₂ i + t * v i) :=
      Θ3_nonneg ctx fun i => add_pos (hs_pos r₂ i) (mul_pos ht (hv i))
    have h1_le : Θ3 ctx (fun i => s₁ i + t * v i) ≤ 1 := by
      have hsum : 1 ≤ ∑ i : Fin 3, (s₁ i + t * v i) := by
        have hsing := Finset.single_le_sum (f := fun i : Fin 3 => s₁ i + t * v i)
          (fun i _ => (add_pos (hs_pos r₁ i) (mul_pos ht (hv i))).le) (Finset.mem_univ r₁)
        dsimp only [s₁] at hsing; rw [Function.update_self] at hsing
        linarith [mul_pos ht (hv r₁)]
      exact (Θ3_le_inv_sum ctx fun i => add_pos (hs_pos r₁ i) (mul_pos ht (hv i))).trans
        (by simpa using inv_anti₀ one_pos hsum)
    have h2_le : Θ3 ctx (fun i => s₂ i + t * v i) ≤ 1 := by
      have hsum : 1 ≤ ∑ i : Fin 3, (s₂ i + t * v i) := by
        have hsing := Finset.single_le_sum (f := fun i : Fin 3 => s₂ i + t * v i)
          (fun i _ => (add_pos (hs_pos r₂ i) (mul_pos ht (hv i))).le) (Finset.mem_univ r₂)
        dsimp only [s₂] at hsing; rw [Function.update_self] at hsing
        linarith [mul_pos ht (hv r₂)]
      exact (Θ3_le_inv_sum ctx fun i => add_pos (hs_pos r₂ i) (mul_pos ht (hv i))).trans
        (by simpa using inv_anti₀ one_pos hsum)
    rw [abs_le]; constructor <;> linarith
  · have hstep3 : ∀ (s : Fin 3 → ℝ), (∀ i, 0 < s i) → (∀ i, s i ≤ 1) →
        |Θ3 ctx (fun i => v i + t⁻¹ * s i) - Θ3 ctx v| ≤ 3 * t⁻¹ / v_min ^ 2 := by
      intro s hs0 hs1
      let w0 := v
      let w1 := Function.update w0 0 (w0 0 + t⁻¹ * s 0)
      let w2 := Function.update w1 1 (w1 1 + t⁻¹ * s 1)
      let w3 := Function.update w2 2 (w2 2 + t⁻¹ * s 2)
      have hw1 : ∀ i, 0 < w1 i := fun i => by
        fin_cases i <;> simp [w1, w0, hv, mul_pos (inv_pos.mpr ht) (hs0 _), add_pos]
      have hw2 : ∀ i, 0 < w2 i := fun i => by
        fin_cases i <;> simp [w2, w1, w0, hv, mul_pos (inv_pos.mpr ht) (hs0 _), add_pos]
      have hw3_eq : w3 = fun i => v i + t⁻¹ * s i := by
        funext i; fin_cases i <;> simp [w3, w2, w1, w0]
      have hb0 : |Θ3 ctx w1 - Θ3 ctx w0| ≤ t⁻¹ / v_min ^ 2 := by
        have h := (Θ3_update_bounds ctx hv 0 (mul_nonneg (inv_nonneg.mpr ht.le) (hs0 0).le)).2.2.2
        have hle1 : t⁻¹ * s 0 / (v 0) ^ 2 ≤ t⁻¹ / v_min ^ 2 :=
          div_le_div₀ (by positivity) (by nlinarith [hs1 0, inv_pos.mpr ht]) (by positivity)
            (by nlinarith [hv_ge 0, hv_min_pos])
        exact h.trans hle1
      have hb1 : |Θ3 ctx w2 - Θ3 ctx w1| ≤ t⁻¹ / v_min ^ 2 := by
        have h := (Θ3_update_bounds ctx hw1 1 (mul_nonneg (inv_nonneg.mpr ht.le) (hs0 1).le)).2.2.2
        have hv1 : w1 1 = v 1 := by simp [w1, w0]
        rw [hv1] at h
        have hle1 : t⁻¹ * s 1 / (v 1) ^ 2 ≤ t⁻¹ / v_min ^ 2 :=
          div_le_div₀ (by positivity) (by nlinarith [hs1 1, inv_pos.mpr ht]) (by positivity)
            (by nlinarith [hv_ge 1, hv_min_pos])
        exact h.trans hle1
      have hb2 : |Θ3 ctx w3 - Θ3 ctx w2| ≤ t⁻¹ / v_min ^ 2 := by
        have h := (Θ3_update_bounds ctx hw2 2 (mul_nonneg (inv_nonneg.mpr ht.le) (hs0 2).le)).2.2.2
        have hv2 : w2 2 = v 2 := by simp [w2, w1, w0]
        rw [hv2] at h
        have hle1 : t⁻¹ * s 2 / (v 2) ^ 2 ≤ t⁻¹ / v_min ^ 2 :=
          div_le_div₀ (by positivity) (by nlinarith [hs1 2, inv_pos.mpr ht]) (by positivity)
            (by nlinarith [hv_ge 2, hv_min_pos])
        exact h.trans hle1
      rw [← hw3_eq]
      have htri : Θ3 ctx w3 - Θ3 ctx w0 =
          (Θ3 ctx w3 - Θ3 ctx w2) + ((Θ3 ctx w2 - Θ3 ctx w1) + (Θ3 ctx w1 - Θ3 ctx w0)) := by ring
      rw [htri]
      have h1 := abs_add_le (Θ3 ctx w3 - Θ3 ctx w2) ((Θ3 ctx w2 - Θ3 ctx w1) + (Θ3 ctx w1 - Θ3 ctx w0))
      have h2 := abs_add_le (Θ3 ctx w2 - Θ3 ctx w1) (Θ3 ctx w1 - Θ3 ctx w0)
      have h3sum : t⁻¹ / v_min ^ 2 + t⁻¹ / v_min ^ 2 + t⁻¹ / v_min ^ 2 = 3 * t⁻¹ / v_min ^ 2 := by ring
      linarith
    have hsc1 : Θ3 ctx (fun i => s₁ i + t * v i) = t⁻¹ * Θ3 ctx (fun i => v i + t⁻¹ * s₁ i) := by
      have heq : (fun i : Fin 3 => s₁ i + t * v i) = fun i => t * (v i + t⁻¹ * s₁ i) := by
        funext i; field_simp [ht.ne']; ring
      rw [heq]; exact Θ3_scale ctx (fun i => add_pos (hv i) (mul_pos (inv_pos.mpr ht) (hs_pos r₁ i))) ht
    have hsc2 : Θ3 ctx (fun i => s₂ i + t * v i) = t⁻¹ * Θ3 ctx (fun i => v i + t⁻¹ * s₂ i) := by
      have heq : (fun i : Fin 3 => s₂ i + t * v i) = fun i => t * (v i + t⁻¹ * s₂ i) := by
        funext i; field_simp [ht.ne']; ring
      rw [heq]; exact Θ3_scale ctx (fun i => add_pos (hv i) (mul_pos (inv_pos.mpr ht) (hs_pos r₂ i))) ht
    rw [hsc1, hsc2, ← mul_sub, abs_mul, abs_of_pos (inv_pos.mpr ht)]
    have hsub : Θ3 ctx (fun i => v i + t⁻¹ * s₁ i) - Θ3 ctx (fun i => v i + t⁻¹ * s₂ i) =
        (Θ3 ctx (fun i => v i + t⁻¹ * s₁ i) - Θ3 ctx v) - (Θ3 ctx (fun i => v i + t⁻¹ * s₂ i) - Θ3 ctx v) := by ring
    rw [hsub]
    have h1 := abs_sub (Θ3 ctx (fun i => v i + t⁻¹ * s₁ i) - Θ3 ctx v)
      (Θ3 ctx (fun i => v i + t⁻¹ * s₂ i) - Θ3 ctx v)
    have hb1 := hstep3 s₁ (hs_pos r₁) (hs_le1 r₁)
    have hb2 := hstep3 s₂ (hs_pos r₂) (hs_le1 r₂)
    calc t⁻¹ * |(Θ3 ctx (fun i => v i + t⁻¹ * s₁ i) - Θ3 ctx v) - (Θ3 ctx (fun i => v i + t⁻¹ * s₂ i) - Θ3 ctx v)|
        ≤ t⁻¹ * (3 * t⁻¹ / v_min ^ 2 + 3 * t⁻¹ / v_min ^ 2) :=
          mul_le_mul_of_nonneg_left (by linarith) (inv_nonneg.mpr ht.le)
      _ = (6 / v_min ^ 2) * (t ^ 2)⁻¹ := by field_simp [ht.ne', hv_min_pos.ne']; ring

private lemma Θ3_ray_int_eval (ctx : StarCtx) {a : Fin 3 → ℝ} (ha : ∀ i, 0 < a i)
    (r₁ r₂ : Fin 3) {ε' : ℝ} (hε' : 0 < ε') (hε'1 : ε' ≤ 1)
    (G : (Fin 3 → ℝ) → ℝ)
    (hG_scale : ∀ (s : Fin 3 → ℝ), (∀ i, 0 < s i) → ∀ lam : ℝ, 0 < lam →
      G (fun i => lam * s i) = G s - ΔStar ctx (by omega : 2 < 3) Fin.castSucc a * Real.log lam)
    (hG_cont : ContinuousOn G { s : Fin 3 → ℝ | ∀ i, 0 < s i })
    (hG_ray : ∀ (s : Fin 3 → ℝ), (∀ i, 0 < s i) → ∀ T : ℝ, 0 ≤ T →
      G (fun i => s i + T * (a i)⁻¹) - G s =
        -(∫ t in (0 : ℝ)..T, ΘStar ctx (by omega : 2 < 3) Fin.castSucc (fun i => s i + t * (a i)⁻¹))) :
    let s₁ : Fin 3 → ℝ := Function.update (fun _ => ε') r₁ 1
    let s₂ : Fin 3 → ℝ := Function.update (fun _ => ε') r₂ 1
    let F (t : ℝ) : ℝ :=
      Θ3 ctx (fun i => s₁ i + t * (a i)⁻¹) - Θ3 ctx (fun i => s₂ i + t * (a i)⁻¹)
    ContinuousOn F (Set.Ioi (0 : ℝ)) ∧
    (∫ t in Set.Ioi (0 : ℝ), F t) =
      G s₁ - G s₂ := by
  intro s₁ s₂ F
  have hs_pos : ∀ (r : Fin 3) (i : Fin 3), 0 < Function.update (fun _ : Fin 3 => ε') r 1 i := fun r i => by
    by_cases h : i = r
    · subst h; rw [Function.update_self]; exact zero_lt_one
    · rw [Function.update_of_ne h]; exact hε'
  have hF_cont : ContinuousOn F (Set.Ioi (0 : ℝ)) := by
    have h1 : ContinuousOn (fun t : ℝ => Θ3 ctx (fun i => s₁ i + t * (a i)⁻¹)) (Set.Ioi (0 : ℝ)) :=
      (Θ3_continuousOn ctx).comp (continuous_pi fun i => continuous_const.add (continuous_id.mul continuous_const)).continuousOn
        fun t ht i => add_pos (hs_pos r₁ i) (mul_pos ht (inv_pos.mpr (ha i)))
    have h2 : ContinuousOn (fun t : ℝ => Θ3 ctx (fun i => s₂ i + t * (a i)⁻¹)) (Set.Ioi (0 : ℝ)) :=
      (Θ3_continuousOn ctx).comp (continuous_pi fun i => continuous_const.add (continuous_id.mul continuous_const)).continuousOn
        fun t ht i => add_pos (hs_pos r₂ i) (mul_pos ht (inv_pos.mpr (ha i)))
    exact h1.sub h2
  refine ⟨hF_cont, ?_⟩
  let v_min : ℝ := min (a 0)⁻¹ (min (a 1)⁻¹ (a 2)⁻¹)
  have hF_int : MeasureTheory.IntegrableOn F (Set.Ioi (0 : ℝ)) MeasureTheory.volume := by
    refine (integrableOn_step_inv_sq_Ioi 1 (6 / v_min ^ 2)).mono' (hF_cont.aestronglyMeasurable measurableSet_Ioi) ?_
    filter_upwards [MeasureTheory.ae_restrict_mem measurableSet_Ioi] with t ht
    exact Θ3_ray_dom_bound ctx ha r₁ r₂ hε' hε'1 ht
  have hlim_int := MeasureTheory.intervalIntegral_tendsto_integral_Ioi (a := (0 : ℝ)) hF_int tendsto_id
  have hlim_rhs : Tendsto (fun T : ℝ =>
      (G s₁ - G s₂) -
      (G (fun i => s₁ i + T * (a i)⁻¹) -
       G (fun i => s₂ i + T * (a i)⁻¹)))
      atTop (𝓝 (G s₁ -
        G s₂)) := by
    have hopen_pos : IsOpen { s : Fin 3 → ℝ | ∀ i, 0 < s i } := by
      have hset : { s : Fin 3 → ℝ | ∀ i, 0 < s i } = ⋂ i : Fin 3, { s : Fin 3 → ℝ | 0 < s i } := by ext s; simp
      rw [hset]; exact isOpen_iInter_of_finite fun i => isOpen_lt continuous_const (continuous_apply i)
    have hGcont := hG_cont.continuousAt
      (hopen_pos.mem_nhds fun i => inv_pos.mpr (ha i))
    have ht1 : Tendsto (fun T : ℝ => fun i : Fin 3 => T⁻¹ * s₁ i + (a i)⁻¹) atTop (𝓝 (fun i => (a i)⁻¹)) :=
      tendsto_pi_nhds.mpr fun i => by simpa using ((tendsto_inv_atTop_zero (𝕜 := ℝ)).mul_const _).add_const (a i)⁻¹
    have ht2 : Tendsto (fun T : ℝ => fun i : Fin 3 => T⁻¹ * s₂ i + (a i)⁻¹) atTop (𝓝 (fun i => (a i)⁻¹)) :=
      tendsto_pi_nhds.mpr fun i => by simpa using ((tendsto_inv_atTop_zero (𝕜 := ℝ)).mul_const _).add_const (a i)⁻¹
    have hdiff0 : Tendsto (fun T : ℝ =>
        G (fun i => T⁻¹ * s₁ i + (a i)⁻¹) -
        G (fun i => T⁻¹ * s₂ i + (a i)⁻¹)) atTop (𝓝 0) := by
      simpa only [sub_self, Function.comp_apply] using (hGcont.tendsto.comp ht1).sub (hGcont.tendsto.comp ht2)
    have hmain := (tendsto_const_nhds (x := G s₁ -
      G s₂)).sub hdiff0
    rw [sub_zero] at hmain
    refine hmain.congr' ?_
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with T (hT : 0 < T)
    have hs1_eq : (fun i : Fin 3 => s₁ i + T * (a i)⁻¹) = fun i => T * (T⁻¹ * s₁ i + (a i)⁻¹) := by
      funext i; field_simp [hT.ne']
    have hs2_eq : (fun i : Fin 3 => s₂ i + T * (a i)⁻¹) = fun i => T * (T⁻¹ * s₂ i + (a i)⁻¹) := by
      funext i; field_simp [hT.ne']
    rw [hs1_eq, hs2_eq,
      hG_scale _ (fun i => add_pos (mul_pos (inv_pos.mpr hT) (hs_pos r₁ i)) (inv_pos.mpr (ha i))) T hT,
      hG_scale _ (fun i => add_pos (mul_pos (inv_pos.mpr hT) (hs_pos r₂ i)) (inv_pos.mpr (ha i))) T hT]
    ring
  have heq_ev : (fun T : ℝ => ∫ t in (0 : ℝ)..T, F t) =ᶠ[atTop]
      fun T : ℝ =>
        (G s₁ - G s₂) -
        (G (fun i => s₁ i + T * (a i)⁻¹) -
         G (fun i => s₂ i + T * (a i)⁻¹)) := by
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with T (hT : 0 < T)
    have hray1 := hG_ray s₁ (hs_pos r₁) T hT.le
    have hray2 := hG_ray s₂ (hs_pos r₂) T hT.le
    have hi1 : IntervalIntegrable (fun t => Θ3 ctx (fun i => s₁ i + t * (a i)⁻¹)) MeasureTheory.volume 0 T :=
      ((Θ3_continuousOn ctx).comp
        (continuous_pi fun i => continuous_const.add (continuous_id.mul continuous_const)).continuousOn
        fun t ht i => add_pos_of_pos_of_nonneg (hs_pos r₁ i)
          (mul_nonneg ht.1 (inv_nonneg.mpr (ha i).le))).intervalIntegrable_of_Icc hT.le
    have hi2 : IntervalIntegrable (fun t => Θ3 ctx (fun i => s₂ i + t * (a i)⁻¹)) MeasureTheory.volume 0 T :=
      ((Θ3_continuousOn ctx).comp
        (continuous_pi fun i => continuous_const.add (continuous_id.mul continuous_const)).continuousOn
        fun t ht i => add_pos_of_pos_of_nonneg (hs_pos r₂ i)
          (mul_nonneg ht.1 (inv_nonneg.mpr (ha i).le))).intervalIntegrable_of_Icc hT.le
    dsimp only [F]
    rw [intervalIntegral.integral_sub hi1 hi2]
    change _ - _ = -∫ t in (0 : ℝ)..T, Θ3 ctx (fun i => s₁ i + t * (a i)⁻¹) at hray1
    change _ - _ = -∫ t in (0 : ℝ)..T, Θ3 ctx (fun i => s₂ i + t * (a i)⁻¹) at hray2
    linarith
  exact tendsto_nhds_unique hlim_int (hlim_rhs.congr' heq_ev.symm)

private lemma Θ3_ray_diff_eq_Lambda_diff (ctx : StarCtx) {a : Fin 3 → ℝ} (ha : ∀ i, 0 < a i)
    (H : ScalePrice ctx.F 3 (by omega)) (hH_eq : starPrice3 ctx a = some H)
    (P_prof : Fin 3 → (Fin 3 → ℝ) → ℝ) (c_asymp β : Fin 3 → Fin 3 → (Fin 3 → ℝ) → ℝ)
    (hPlim : ∀ (ℓ : Fin 3) (t : Fin 3 → ℝ), (∀ j, 0 < t j) →
      Tendsto (fun N : ℕ =>
        Price.eval (some H) (polyMulKObj ctx.F ℓ (fun j => max 1 ⌊(N : ℝ) * t j⌋₊)) -
        H.scale * Real.log (N : ℝ)) atTop (𝓝 (P_prof ℓ t)))
    (h2c : ∀ (i ℓ : Fin 3), i ≠ ℓ →
      (∀ (t t' : Fin 3 → ℝ), (∀ j, 0 < t j) → (∀ j, 0 < t' j) →
        (∀ j, j ≠ i → j ≠ ℓ → t j = t' j) → c_asymp i ℓ t = c_asymp i ℓ t') ∧
      (∀ (t : Fin 3 → ℝ), (∀ j, 0 < t j) → c_asymp i ℓ t = c_asymp ℓ i t) ∧
      (∀ (t t' : Fin 3 → ℝ), (∀ j, 0 < t j) → (∀ j, t j ≤ t' j) →
        c_asymp i ℓ t ≤ c_asymp i ℓ t') ∧
      ContinuousOn (c_asymp i ℓ) { t : Fin 3 → ℝ | ∀ j, 0 < t j } ∧
      (∀ (t : Fin 3 → ℝ), (∀ j, 0 < t j) → ∀ lam : ℝ, 0 < lam →
        c_asymp i ℓ (fun j => lam * t j) =
          c_asymp i ℓ t + (H.scale - Price.dist (some H) i ℓ) * Real.log lam) ∧
      (∀ (t : Fin 3 → ℝ), (∀ j, 0 < t j) →
        Tendsto (fun m : ℝ => P_prof ℓ (Function.update t i m) - Price.dist (some H) i ℓ * Real.log m)
          atTop (𝓝 (c_asymp i ℓ t))) ∧
      (∀ (t : Fin 3 → ℝ), (∀ j, 0 < t j) →
        0 ≤ β i ℓ t ∧ β i ℓ t + β ℓ i t ≤ 1 ∧
        P_prof ℓ t ≤ c_asymp i ℓ t + Price.dist (some H) i ℓ *
          Real.log (t i + β i ℓ t * ∑ j ∈ (Finset.univ.erase i).erase ℓ, t j)))
    {p q r : Fin 3} (hpq : p ≠ q) (hpr : p ≠ r) (hqr : q ≠ r) :
    let v : Fin 3 → ℝ := fun i => (a i)⁻¹
    let Δ₃ : ℝ := H.scale - DkStar a
    let g (t : ℝ) : ℝ :=
      (Θ3 ctx (Function.update v r (v r + t⁻¹)) - Θ3 ctx (Function.update v p (v p + t⁻¹))) / t
    MeasureTheory.IntegrableOn g (Set.Ioi (0 : ℝ)) MeasureTheory.volume ∧
    (∫ t in Set.Ioi (0 : ℝ), g t) =
      (c_asymp p q (uStar a) + (H.scale - (a p + a q)) * Real.log (1 + Δ₃ / (a r * uStar a r))) -
      (c_asymp r q (uStar a) + (H.scale - (a r + a q)) * Real.log (1 + Δ₃ / (a p * uStar a p))) := by
  intro v Δ₃ g
  have hv : ∀ i, 0 < v i := fun i => inv_pos.mpr (ha i)
  let s₁ (ε' : ℝ) : Fin 3 → ℝ := Function.update (fun _ => ε') r 1
  let s₂ (ε' : ℝ) : Fin 3 → ℝ := Function.update (fun _ => ε') p 1
  have hs1_eq : ∀ ε' : ℝ, s₁ ε' = fun j => if j = p ∨ j = q then ε' else 1 := fun ε' => by
    funext j; dsimp only [s₁]
    by_cases hjr : j = r
    · subst hjr; rw [Function.update_self, if_neg (by rintro (h | h); exact hpr h.symm; exact hqr h.symm)]
    · rw [Function.update_of_ne hjr, if_pos (by omega)]
  have hs2_eq : ∀ ε' : ℝ, s₂ ε' = fun j => if j = r ∨ j = q then ε' else 1 := fun ε' => by
    funext j; dsimp only [s₂]
    by_cases hjp : j = p
    · subst hjp; rw [Function.update_self, if_neg (by rintro (h | h); exact hpr h; exact hpq h)]
    · rw [Function.update_of_ne hjp, if_pos (by omega)]
  obtain ⟨G, hG_scale, hG_cont, hG_ray, hG_lim⟩ := star3_singular_integral_exists ctx ha
  have hlim1 := hG_lim p q r hpq hpr hqr H hH_eq P_prof c_asymp β
    hPlim (h2c p q hpq).1 (h2c p q hpq).2.1 (h2c p q hpq).2.2.2.2.1
    (h2c q p hpq.symm).2.2.2.2.2.1 (h2c q p hpq.symm).2.2.2.2.2.2 (h2c p q hpq).2.2.2.2.2.2
  have hlim2 := hG_lim r q p hqr.symm hpr.symm hpq.symm H hH_eq P_prof c_asymp β
    hPlim (h2c r q hqr.symm).1 (h2c r q hqr.symm).2.1 (h2c r q hqr.symm).2.2.2.2.1
    (h2c q r hqr).2.2.2.2.2.1 (h2c q r hqr).2.2.2.2.2.2 (h2c r q hqr.symm).2.2.2.2.2.2
  let F (ε' t : ℝ) : ℝ :=
    Θ3 ctx (fun i => s₁ ε' i + t * v i) - Θ3 ctx (fun i => s₂ ε' i + t * v i)
  have hopen_pos : IsOpen { w : Fin 3 → ℝ | ∀ i, 0 < w i } := by
    have hset : { w : Fin 3 → ℝ | ∀ i, 0 < w i } = ⋂ i : Fin 3, { w : Fin 3 → ℝ | 0 < w i } := by ext w; simp
    rw [hset]; exact isOpen_iInter_of_finite fun i => isOpen_lt continuous_const (continuous_apply i)
  have hF_pw : ∀ t ∈ Set.Ioi (0 : ℝ), Tendsto (fun ε' => F ε' t) (𝓝[>] (0 : ℝ)) (𝓝 (g t)) := by
    intro t ht
    have ht0 : 0 < t := ht
    have hid0 : Tendsto (fun ε' : ℝ => ε') (𝓝[>] (0 : ℝ)) (𝓝 (0 : ℝ)) :=
      tendsto_nhdsWithin_of_tendsto_nhds tendsto_id
    have harg1 : Tendsto (fun ε' : ℝ => fun i : Fin 3 => s₁ ε' i + t * v i) (𝓝[>] (0 : ℝ))
        (𝓝 (fun i => t * Function.update v r (v r + t⁻¹) i)) := by
      refine tendsto_pi_nhds.mpr fun i => ?_
      dsimp only [s₁]
      by_cases hir : i = r
      · subst hir; simp_rw [Function.update_self]
        have heq : 1 + t * v i = t * (v i + t⁻¹) := by field_simp [ht0.ne']; ring
        rw [heq]; exact tendsto_const_nhds
      · simp_rw [Function.update_of_ne hir]
        simpa using hid0.add_const (t * v i)
    have harg2 : Tendsto (fun ε' : ℝ => fun i : Fin 3 => s₂ ε' i + t * v i) (𝓝[>] (0 : ℝ))
        (𝓝 (fun i => t * Function.update v p (v p + t⁻¹) i)) := by
      refine tendsto_pi_nhds.mpr fun i => ?_
      dsimp only [s₂]
      by_cases hip : i = p
      · subst hip; simp_rw [Function.update_self]
        have heq : 1 + t * v i = t * (v i + t⁻¹) := by field_simp [ht0.ne']; ring
        rw [heq]; exact tendsto_const_nhds
      · simp_rw [Function.update_of_ne hip]
        simpa using hid0.add_const (t * v i)
    have hw1_pos : ∀ i, 0 < Function.update v r (v r + t⁻¹) i := fun i => by
      by_cases h : i = r; subst h; rw [Function.update_self]; exact add_pos (hv i) (inv_pos.mpr ht0)
      rw [Function.update_of_ne h]; exact hv i
    have hw2_pos : ∀ i, 0 < Function.update v p (v p + t⁻¹) i := fun i => by
      by_cases h : i = p; subst h; rw [Function.update_self]; exact add_pos (hv i) (inv_pos.mpr ht0)
      rw [Function.update_of_ne h]; exact hv i
    have hc1 := ((Θ3_continuousOn ctx).continuousAt (hopen_pos.mem_nhds fun i => mul_pos ht0 (hw1_pos i))).tendsto.comp harg1
    have hc2 := ((Θ3_continuousOn ctx).continuousAt (hopen_pos.mem_nhds fun i => mul_pos ht0 (hw2_pos i))).tendsto.comp harg2
    have hdiff := hc1.sub hc2
    rw [Θ3_scale ctx hw1_pos ht0, Θ3_scale ctx hw2_pos ht0] at hdiff
    have heq : t⁻¹ * Θ3 ctx (Function.update v r (v r + t⁻¹)) -
        t⁻¹ * Θ3 ctx (Function.update v p (v p + t⁻¹)) = g t := by
      dsimp only [g]; rw [← mul_sub, inv_mul_eq_div]
    rwa [heq] at hdiff
  let v_min : ℝ := min (v 0) (min (v 1) (v 2))
  let B (t : ℝ) : ℝ := if t ≤ 1 then 1 else (6 / v_min ^ 2) * (t ^ 2)⁻¹
  have hB_int : MeasureTheory.IntegrableOn B (Set.Ioi (0 : ℝ)) MeasureTheory.volume :=
    integrableOn_step_inv_sq_Ioi 1 (6 / v_min ^ 2)
  have hdom_tend : Tendsto (fun ε' => ∫ t in Set.Ioi (0 : ℝ), F ε' t) (𝓝[>] (0 : ℝ))
      (𝓝 (∫ t in Set.Ioi (0 : ℝ), g t)) := by
    refine MeasureTheory.tendsto_integral_filter_of_dominated_convergence B ?_ ?_ hB_int ?_
    · filter_upwards [Ioo_mem_nhdsGT zero_lt_one] with ε' ⟨hε', hε'1⟩
      exact (Θ3_ray_int_eval ctx ha r p hε' hε'1.le G hG_scale hG_cont hG_ray).1.aestronglyMeasurable measurableSet_Ioi
    · filter_upwards [Ioo_mem_nhdsGT zero_lt_one] with ε' ⟨hε', hε'1⟩
      filter_upwards [MeasureTheory.ae_restrict_mem measurableSet_Ioi] with t ht
      exact Θ3_ray_dom_bound ctx ha r p hε' hε'1.le ht
    · filter_upwards [MeasureTheory.ae_restrict_mem measurableSet_Ioi] with t ht
      exact hF_pw t ht
  have hg_cont : ContinuousOn g (Set.Ioi (0 : ℝ)) := by
    have hinv_c : ContinuousOn (fun t : ℝ => t⁻¹) (Set.Ioi (0 : ℝ)) :=
      continuousOn_id.inv₀ fun t ht => (Set.mem_Ioi.mp ht).ne'
    have h1 : ContinuousOn (fun t : ℝ => Θ3 ctx (Function.update v r (v r + t⁻¹))) (Set.Ioi (0 : ℝ)) := by
      refine (Θ3_continuousOn ctx).comp (continuousOn_pi.mpr fun i => ?_) fun t ht i => by
        by_cases h : i = r
        · subst h; rw [Function.update_self]; exact add_pos (hv i) (inv_pos.mpr ht)
        · rw [Function.update_of_ne h]; exact hv i
      by_cases h : i = r
      · subst h; simp only [Function.update_self]; exact continuousOn_const.add hinv_c
      · simp only [Function.update_of_ne h]; exact continuousOn_const
    have h2 : ContinuousOn (fun t : ℝ => Θ3 ctx (Function.update v p (v p + t⁻¹))) (Set.Ioi (0 : ℝ)) := by
      refine (Θ3_continuousOn ctx).comp (continuousOn_pi.mpr fun i => ?_) fun t ht i => by
        by_cases h : i = p
        · subst h; rw [Function.update_self]; exact add_pos (hv i) (inv_pos.mpr ht)
        · rw [Function.update_of_ne h]; exact hv i
      by_cases h : i = p
      · subst h; simp only [Function.update_self]; exact continuousOn_const.add hinv_c
      · simp only [Function.update_of_ne h]; exact continuousOn_const
    exact (h1.sub h2).div continuousOn_id fun t ht => (Set.mem_Ioi.mp ht).ne'
  have hg_int : MeasureTheory.IntegrableOn g (Set.Ioi (0 : ℝ)) MeasureTheory.volume := by
    refine hB_int.mono' (hg_cont.aestronglyMeasurable measurableSet_Ioi) ?_
    filter_upwards [MeasureTheory.ae_restrict_mem measurableSet_Ioi] with t ht
    refine le_of_tendsto (hF_pw t ht).norm ?_
    filter_upwards [Ioo_mem_nhdsGT zero_lt_one] with ε' ⟨hε', hε'1⟩
    exact Θ3_ray_dom_bound ctx ha r p hε' hε'1.le ht
  refine ⟨hg_int, ?_⟩
  have hsub_eq : (fun ε' => ∫ t in Set.Ioi (0 : ℝ), F ε' t) =ᶠ[𝓝[>] (0 : ℝ)]
      fun ε' => G (fun j => if j = p ∨ j = q then ε' else 1) -
        G (fun j => if j = r ∨ j = q then ε' else 1) := by
    filter_upwards [Ioo_mem_nhdsGT zero_lt_one] with ε' ⟨hε', hε'1⟩
    rw [← hs1_eq ε', ← hs2_eq ε']
    exact (Θ3_ray_int_eval ctx ha r p hε' hε'1.le G hG_scale hG_cont hG_ray).2
  exact tendsto_nhds_unique (hdom_tend.congr' hsub_eq) (hlim1.sub hlim2)

private lemma Θ3_large_R_ray_bound (ctx : StarCtx) {R : ℝ} (hR4 : 4 ≤ R) :
    MeasureTheory.IntegrableOn (fun t : ℝ => (Θ3 ctx ![1 + t⁻¹, 1, R] - Θ3 ctx ![1, 1, R + t⁻¹]) / t)
      (Set.Ioi (0 : ℝ)) MeasureTheory.volume ∧
    (∫ t in Set.Ioi (0 : ℝ), (Θ3 ctx ![1 + t⁻¹, 1, R] - Θ3 ctx ![1, 1, R + t⁻¹]) / t) ≤ 11 / R ^ 2 := by
  obtain ⟨_K_rig, _hK_pos, hK_spec⟩ := SimpleOmega94.kstar_upper_and_rigidity.2.2.1 3 (by omega : 2 < 3)
  have hR0 : 0 < R := by linarith
  have hR1 : 1 ≤ R := by linarith
  let a : Fin 3 → ℝ := ![1, 1, 1 / R]
  have ha : ∀ i : Fin 3, 0 < a i := fun i => by fin_cases i <;> simp [a, hR0]
  obtain ⟨H, hH_eq, hH_scale, hH_dist⟩ := starPrice3_some ctx ha
  have hH_dist_pos : ∀ i j : Fin 3, i ≠ j → 0 < Price.dist (some H) i j := fun i j hij => by
    rw [hH_dist i j hij]; linarith [ha i, ha j]
  obtain ⟨P_prof, c_asymp, β, hPlim, _hPindep, _hPmono, _hPcont, _hPscale, _hPeval, _hPdiag, _h2b, h2c, _h2d, _h2e⟩ :=
    hK_spec ctx.F H hH_dist_pos
  have hray := Θ3_ray_diff_eq_Lambda_diff ctx ha H hH_eq P_prof c_asymp β hPlim h2c
    (p := 2) (q := 1) (r := 0) (by decide) (by decide) (by decide)
  have hΔ_eq : H.scale - DkStar a = Θ3 ctx ![1, 1, R] := by
    unfold Θ3 ΘStar ΔStar; rw [hH_scale]
    have hvec : (fun i : Fin 3 => ((![1, 1, R] : Fin 3 → ℝ) i)⁻¹) = a := by
      funext i; fin_cases i <;> simp [a, one_div]
    change D3 ctx a - DkStar a = D3 ctx (fun i => ((![1, 1, R] : Fin 3 → ℝ) i)⁻¹) - _
    rw [hvec]
  have hΔ_le : H.scale - DkStar a ≤ 2 / R ^ 3 := by
    rw [hΔ_eq]; exact Θ3_symm_le_two_div_cube ctx hR1
  have hΔ_nn : 0 ≤ H.scale - DkStar a := by
    rw [hΔ_eq]; exact Θ3_nonneg ctx fun i => by fin_cases i <;> simp [hR0]
  have hsym01 : ∀ X : MME.TensorObj ctx.F 3, X.t ≠ 0 →
      Price.eval (some H) (relabelObj ctx.F (Equiv.swap (0 : Fin 3) 1) X) = Price.eval (some H) X := by
    intro X hX
    rw [← hH_eq]; unfold starPrice3
    rw [← ctx.X.price_relabel (by omega) (by omega) (Equiv.swap (0 : Fin 3) 1) _ X hX]
    let σ4 : Equiv.Perm (Fin 4) := Equiv.swap 0 1
    have hcomp : (fun i : Fin 3 => ctx.ray i.castSucc (a i)) ∘ ⇑(Equiv.swap (0 : Fin 3) 1) =
        fun i : Fin 3 => ctx.ray (σ4 i.castSucc) (a i) := by
      funext i; fin_cases i <;> simp [a, σ4, Equiv.swap_apply_def]
    rw [hcomp]
    exact ctx.hSymm (by omega) σ4 Fin.castSucc a (fun i => (ha i).le) X hX
  have hpart3 := SimpleOmega94.kstar_upper_and_rigidity.2.2.2 ctx.F H R hR4 hH_dist hsym01
    (by simpa only [DkStar, Hk, show (((3 : ℕ) : ℝ) - 2) = 1 by norm_num, one_pow, one_mul] using hΔ_le)
    P_prof c_asymp hPlim (fun i ℓ hiℓ t ht => (h2c i ℓ hiℓ).2.2.2.2.2.1 t ht)
  have hc_sym : c_asymp 2 1 (uStar a) = c_asymp 1 2 (uStar a) :=
    (h2c 2 1 (by decide)).2.1 (uStar a) (uStar_three_pos ha)
  have hc_sym2 : c_asymp 0 1 (uStar a) = c_asymp 0 1 (fun i => 1 - (∑ j : Fin 3, (a j)⁻¹)⁻¹ / a i) := by
    congr 1; funext i; unfold uStar Hk; norm_num
  have hc_sym1 : c_asymp 1 2 (uStar a) = c_asymp 1 2 (fun i => 1 - (∑ j : Fin 3, (a j)⁻¹)⁻¹ / a i) := by
    congr 1; funext i; unfold uStar Hk; norm_num
  have hc_diff : c_asymp 2 1 (uStar a) - c_asymp 0 1 (uStar a) ≤ 10 / R ^ 2 := by
    rw [hc_sym, hc_sym1, hc_sym2]
    have h1 := le_trans (le_abs_self _) hpart3
    have h2 : H.scale - ((∑ i : Fin 3, a i) - (∑ i : Fin 3, (a i)⁻¹)⁻¹) = H.scale - DkStar a := by
      unfold DkStar Hk; norm_num
    rw [h2] at h1
    calc c_asymp 1 2 (fun i => 1 - (∑ j : Fin 3, (a j)⁻¹)⁻¹ / a i) -
          c_asymp 0 1 (fun i => 1 - (∑ j : Fin 3, (a j)⁻¹)⁻¹ / a i)
        ≤ 5 * R * (H.scale - DkStar a) := h1
      _ ≤ 5 * R * (2 / R ^ 3) := mul_le_mul_of_nonneg_left hΔ_le (by positivity)
      _ = 10 / R ^ 2 := by field_simp [hR0.ne']; ring
  have hb0_ge : (1 / 2 : ℝ) ≤ a 0 * uStar a 0 := by
    have ha_eq : a = ![1, 1, R⁻¹] := by funext i; fin_cases i <;> simp [a, one_div]
    rw [ha_eq, uStar_three_symm (inv_pos.mpr hR0)]
    simp only [Matrix.cons_val_zero, one_mul]
    rw [div_le_div_iff₀ two_pos (by positivity)]; nlinarith [inv_pos.mpr hR0]
  have hb2_pos : 0 < a 2 * uStar a 2 := mul_pos (ha 2) (uStar_three_pos ha 2)
  have hlog2_nn : 0 ≤ (H.scale - (a 0 + a 1)) * Real.log (1 + (H.scale - DkStar a) / (a 2 * uStar a 2)) := by
    have hB : 0 ≤ H.scale - (a 0 + a 1) := by
      have hbS := bS_eq_sum_au (by omega : 2 < 3) ha (p := 0) (q := 1) (by decide)
      have hS : (Finset.univ.erase (0 : Fin 3)).erase 1 = {2} := by decide
      rw [hS, Finset.sum_singleton] at hbS
      linarith
    exact mul_nonneg hB (Real.log_nonneg (by linarith [div_nonneg hΔ_nn hb2_pos.le]))
  have hlog0_le : (H.scale - (a 2 + a 1)) * Real.log (1 + (H.scale - DkStar a) / (a 0 * uStar a 0)) ≤ 1 / R ^ 2 := by
    have hbS := bS_eq_sum_au (by omega : 2 < 3) ha (p := 2) (q := 1) (by decide)
    have hS : (Finset.univ.erase (2 : Fin 3)).erase 1 = {0} := by decide
    rw [hS, Finset.sum_singleton] at hbS
    have hB_eq : H.scale - (a 2 + a 1) = a 0 * uStar a 0 + (H.scale - DkStar a) := by linarith
    have hb0_pos : 0 < a 0 * uStar a 0 := by linarith
    have hlog_le : Real.log (1 + (H.scale - DkStar a) / (a 0 * uStar a 0)) ≤
        (H.scale - DkStar a) / (a 0 * uStar a 0) := by
      linarith [Real.log_le_sub_one_of_pos (by positivity : 0 < 1 + (H.scale - DkStar a) / (a 0 * uStar a 0))]
    have hrat_le : (H.scale - DkStar a) / (a 0 * uStar a 0) ≤ 1 := by
      rw [div_le_one hb0_pos]
      have : 2 / R ^ 3 ≤ 1 / 2 := by rw [div_le_div_iff₀ (by positivity) two_pos]; nlinarith
      linarith
    calc (H.scale - (a 2 + a 1)) * Real.log (1 + (H.scale - DkStar a) / (a 0 * uStar a 0))
        ≤ (a 0 * uStar a 0 + (H.scale - DkStar a)) * ((H.scale - DkStar a) / (a 0 * uStar a 0)) := by
          rw [hB_eq]; exact mul_le_mul_of_nonneg_left hlog_le (by linarith)
      _ = (1 + (H.scale - DkStar a) / (a 0 * uStar a 0)) * (H.scale - DkStar a) := by
          rw [add_mul, mul_div_cancel₀ _ hb0_pos.ne']; ring
      _ ≤ 2 * (2 / R ^ 3) := mul_le_mul (by linarith) hΔ_le hΔ_nn (by norm_num)
      _ ≤ 1 / R ^ 2 := by
        have h4 : 2 * (2 / R ^ 3) = 4 / R ^ 3 := by ring
        rw [h4, div_le_div_iff₀ (by positivity) (by positivity)]; nlinarith
  have hh_eq : ∀ t : ℝ,
      (Θ3 ctx (Function.update (fun i => (a i)⁻¹) 0 ((a 0)⁻¹ + t⁻¹)) -
       Θ3 ctx (Function.update (fun i => (a i)⁻¹) 2 ((a 2)⁻¹ + t⁻¹))) / t =
      (Θ3 ctx ![1 + t⁻¹, 1, R] - Θ3 ctx ![1, 1, R + t⁻¹]) / t := fun t => by
    congr 2
    · congr 1; funext i; fin_cases i <;> simp [a, one_div]
    · congr 1; funext i; fin_cases i <;> simp [a, one_div]
  refine ⟨hray.1.congr_fun (fun t _ => hh_eq t) measurableSet_Ioi, ?_⟩
  have heq_int : (∫ t in Set.Ioi (0 : ℝ), (Θ3 ctx ![1 + t⁻¹, 1, R] - Θ3 ctx ![1, 1, R + t⁻¹]) / t) =
      ∫ t in Set.Ioi (0 : ℝ),
        (Θ3 ctx (Function.update (fun i => (a i)⁻¹) 0 ((a 0)⁻¹ + t⁻¹)) -
         Θ3 ctx (Function.update (fun i => (a i)⁻¹) 2 ((a 2)⁻¹ + t⁻¹))) / t :=
    MeasureTheory.setIntegral_congr_fun measurableSet_Ioi fun t _ => (hh_eq t).symm
  have hray2 := hray.2
  dsimp only at hray2
  have h10 : 10 / R ^ 2 + 1 / R ^ 2 = 11 / R ^ 2 := by ring
  rw [heq_int, hray2]; linarith

private lemma Θ3_bar_R_bound (ctx : StarCtx) {a₀ b₀ R : ℝ}
    (ha₀ : 0 < a₀) (hab₀ : a₀ < b₀) (hR4 : 4 ≤ R) (hRa : 1 / a₀ ≤ R) :
    (∫ s in a₀..b₀, Θ3 ctx ![s + R⁻¹, 1, R⁻¹] / s) ≤ 17 / R := by
  have hR0 : 0 < R := by linarith
  have hR1 : 1 ≤ R := by linarith
  obtain ⟨hint, htot_le⟩ := Θ3_large_R_ray_bound ctx hR4
  let h (t : ℝ) : ℝ := (Θ3 ctx ![1 + t⁻¹, 1, R] - Θ3 ctx ![1, 1, R + t⁻¹]) / t
  -- Split `Ioi 0 = Ioc 0 1 ∪ Ioi 1`
  have hsplit : (∫ t in Set.Ioi (0 : ℝ), h t) =
      (∫ t in Set.Ioc (0 : ℝ) 1, h t) + ∫ t in Set.Ioi (1 : ℝ), h t := by
    have hu : Set.Ioi (0 : ℝ) = Set.Ioc (0 : ℝ) 1 ∪ Set.Ioi (1 : ℝ) := by
      ext t; simp only [Set.mem_Ioi, Set.mem_union, Set.mem_Ioc]
      constructor
      · intro ht; by_cases h1 : t ≤ 1; exact Or.inl ⟨ht, h1⟩; exact Or.inr (lt_of_not_ge h1)
      · rintro (⟨ht, _⟩ | ht); exact ht; linarith
    rw [hu, MeasureTheory.setIntegral_union Set.Ioc_disjoint_Ioi_same measurableSet_Ioi
      (hint.mono_set Set.Ioc_subset_Ioi_self) (hint.mono_set (Set.Ioi_subset_Ioi zero_le_one))]
  -- Lower bound `Ioi 1` tail by `-2 / R ^ 2`
  have htail_inf : -(2 / R ^ 2) ≤ ∫ t in Set.Ioi (1 : ℝ), h t := by
    have hsq : MeasureTheory.IntegrableOn (fun t : ℝ => (-(2 / R ^ 2)) * (t ^ 2)⁻¹)
        (Set.Ioi (1 : ℝ)) MeasureTheory.volume := (integrableOn_inv_sq_Ioi one_pos).const_mul (-(2 / R ^ 2))
    have hle := MeasureTheory.setIntegral_mono_on hsq (hint.mono_set (Set.Ioi_subset_Ioi zero_le_one))
      measurableSet_Ioi fun t ht => by
        have ht0 : 0 < t := lt_trans one_pos ht
        have hw : ∀ i : Fin 3, 0 < (![1, 1, R] : Fin 3 → ℝ) i := fun i => by fin_cases i <;> simp [hR0]
        have hb1 := (Θ3_update_bounds ctx hw (0 : Fin 3) (inv_nonneg.mpr ht0.le)).2.1
        have hb2 := (Θ3_update_bounds ctx hw (2 : Fin 3) (inv_nonneg.mpr ht0.le)).2.2.1
        have hu1 : Function.update (![1, 1, R] : Fin 3 → ℝ) 0 ((![1, 1, R] : Fin 3 → ℝ) 0 + t⁻¹) = ![1 + t⁻¹, 1, R] := by
          funext i; fin_cases i <;> simp
        have hu2 : Function.update (![1, 1, R] : Fin 3 → ℝ) 2 ((![1, 1, R] : Fin 3 → ℝ) 2 + t⁻¹) = ![1, 1, R + t⁻¹] := by
          funext i; fin_cases i <;> simp
        have hsum_eq : ∑ i : Fin 3, (![1, 1, R] : Fin 3 → ℝ) i = 2 + R := by rw [Fin.sum_univ_three]; simp; ring
        rw [hu1, hsum_eq] at hb1; rw [hu2] at hb2
        simp only [Matrix.cons_val_two, Matrix.tail_cons, Matrix.head_cons] at hb2
        have hlow1 : -(t⁻¹ / R ^ 2) ≤ -(t⁻¹ / (2 + R) ^ 2) :=
          neg_le_neg (div_le_div_of_nonneg_left (inv_nonneg.mpr ht0.le) (by positivity) (by nlinarith))
        have h2 : -(2 * t⁻¹ / R ^ 2) = -(t⁻¹ / R ^ 2) - t⁻¹ / R ^ 2 := by ring
        have hdiff : -(2 * t⁻¹ / R ^ 2) ≤ Θ3 ctx ![1 + t⁻¹, 1, R] - Θ3 ctx ![1, 1, R + t⁻¹] := by linarith
        have h1 : -(2 / R ^ 2) * (t ^ 2)⁻¹ = (-(2 * t⁻¹ / R ^ 2)) / t := by field_simp [ht0.ne', hR0.ne']
        rw [h1]; exact div_le_div_of_nonneg_right hdiff ht0.le
    rw [MeasureTheory.integral_const_mul, integral_inv_sq_Ioi one_pos, inv_one, mul_one] at hle
    exact hle
  -- On `Ioc 0 1`, split `h = f₁ - f₂` (both individually bounded by `1` on `Ioc 0 1`!)
  let f₁ (t : ℝ) : ℝ := Θ3 ctx ![1 + t⁻¹, 1, R] / t
  let f₂ (t : ℝ) : ℝ := Θ3 ctx ![1, 1, R + t⁻¹] / t
  have hf1_int : MeasureTheory.IntegrableOn f₁ (Set.Ioc (0 : ℝ) 1) MeasureTheory.volume := by
    have hcont : ContinuousOn f₁ (Set.Ioc (0 : ℝ) 1) := by
      have hinv_c : ContinuousOn (fun t : ℝ => t⁻¹) (Set.Ioc (0 : ℝ) 1) :=
        continuousOn_id.inv₀ fun t ht => ht.1.ne'
      refine ((Θ3_continuousOn ctx).comp (continuousOn_pi.mpr fun i => by
        fin_cases i
        · exact continuousOn_const.add hinv_c
        · exact continuousOn_const
        · exact continuousOn_const) fun t ht i => by
        fin_cases i <;> simp [hR0, add_pos one_pos (inv_pos.mpr ht.1)]).div continuousOn_id fun t ht => ht.1.ne'
    refine (MeasureTheory.integrableOn_const (C := (1 : ℝ)) (by simp)).mono'
      (hcont.aestronglyMeasurable measurableSet_Ioc) ?_
    filter_upwards [MeasureTheory.ae_restrict_mem measurableSet_Ioc] with t ht
    rw [Real.norm_eq_abs, abs_of_nonneg (div_nonneg (Θ3_nonneg ctx fun i => by fin_cases i <;> simp [hR0, add_pos one_pos (inv_pos.mpr ht.1)]) ht.1.le)]
    have hle := Θ3_le_inv_sum ctx (w := ![1 + t⁻¹, 1, R]) fun i => by fin_cases i <;> simp [hR0, add_pos one_pos (inv_pos.mpr ht.1)]
    rw [Fin.sum_univ_three] at hle; simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val] at hle
    rw [div_le_one ht.1]
    calc Θ3 ctx ![1 + t⁻¹, 1, R] ≤ (1 + t⁻¹ + 1 + R)⁻¹ := by convert hle using 2
      _ ≤ (t⁻¹)⁻¹ := inv_anti₀ (inv_pos.mpr ht.1) (by linarith)
      _ = t := inv_inv t
  have hf2_int : MeasureTheory.IntegrableOn f₂ (Set.Ioc (0 : ℝ) 1) MeasureTheory.volume := by
    have hcont : ContinuousOn f₂ (Set.Ioc (0 : ℝ) 1) := by
      have hinv_c : ContinuousOn (fun t : ℝ => t⁻¹) (Set.Ioc (0 : ℝ) 1) :=
        continuousOn_id.inv₀ fun t ht => ht.1.ne'
      refine ((Θ3_continuousOn ctx).comp (continuousOn_pi.mpr fun i => by
        fin_cases i
        · exact continuousOn_const
        · exact continuousOn_const
        · exact continuousOn_const.add hinv_c) fun t ht i => by
        fin_cases i <;> simp [add_pos hR0 (inv_pos.mpr ht.1)]).div continuousOn_id fun t ht => ht.1.ne'
    refine (MeasureTheory.integrableOn_const (C := (1 : ℝ)) (by simp)).mono'
      (hcont.aestronglyMeasurable measurableSet_Ioc) ?_
    filter_upwards [MeasureTheory.ae_restrict_mem measurableSet_Ioc] with t ht
    rw [Real.norm_eq_abs, abs_of_nonneg (div_nonneg (Θ3_nonneg ctx fun i => by fin_cases i <;> simp [add_pos hR0 (inv_pos.mpr ht.1)]) ht.1.le)]
    have hle := Θ3_le_inv_sum ctx (w := ![1, 1, R + t⁻¹]) fun i => by fin_cases i <;> simp [add_pos hR0 (inv_pos.mpr ht.1)]
    rw [Fin.sum_univ_three] at hle; simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val] at hle
    rw [div_le_one ht.1]
    calc Θ3 ctx ![1, 1, R + t⁻¹] ≤ (1 + 1 + (R + t⁻¹))⁻¹ := by convert hle using 2
      _ ≤ (t⁻¹)⁻¹ := inv_anti₀ (inv_pos.mpr ht.1) (by linarith)
      _ = t := inv_inv t
  have hIoc_sub : (∫ t in Set.Ioc (0 : ℝ) 1, h t) =
      (∫ t in Set.Ioc (0 : ℝ) 1, f₁ t) - ∫ t in Set.Ioc (0 : ℝ) 1, f₂ t := by
    have heq : (∫ t in Set.Ioc (0 : ℝ) 1, h t) = ∫ t in Set.Ioc (0 : ℝ) 1, (f₁ t - f₂ t) :=
      MeasureTheory.setIntegral_congr_fun measurableSet_Ioc fun t _ => by dsimp only [h, f₁, f₂]; rw [sub_div]
    rw [heq, MeasureTheory.integral_sub hf1_int hf2_int]
  -- Upper bound `∫ Ioc 0 1, f₂ ≤ 4 / R ^ 2`
  have hf2_ub : (∫ t in Set.Ioc (0 : ℝ) 1, f₂ t) ≤ 4 / R ^ 2 := by
    have hRinv : 0 < R⁻¹ := inv_pos.mpr hR0
    have hRinv1 : R⁻¹ ≤ 1 := inv_le_one_of_one_le₀ hR1
    have hsp : (∫ t in Set.Ioc (0 : ℝ) 1, f₂ t) =
        (∫ t in Set.Ioc (0 : ℝ) R⁻¹, f₂ t) + ∫ t in Set.Ioc R⁻¹ 1, f₂ t := by
      have hu : Set.Ioc (0 : ℝ) 1 = Set.Ioc (0 : ℝ) R⁻¹ ∪ Set.Ioc R⁻¹ 1 :=
        (Set.Ioc_union_Ioc_eq_Ioc hRinv.le hRinv1).symm
      rw [hu, MeasureTheory.setIntegral_union
        (Set.disjoint_left.mpr fun t ht1 ht2 => not_lt_of_ge ht1.2 ht2.1) measurableSet_Ioc
        (hf2_int.mono_set (Set.Ioc_subset_Ioc_right hRinv1))
        (hf2_int.mono_set (Set.Ioc_subset_Ioc_left hRinv.le))]
    have hp1 : (∫ t in Set.Ioc (0 : ℝ) R⁻¹, f₂ t) ≤ 2 / R ^ 2 := by
      have hle := MeasureTheory.setIntegral_mono_on (hf2_int.mono_set (Set.Ioc_subset_Ioc_right hRinv1))
        (MeasureTheory.integrableOn_const (C := 2 / R ^ 2) (by simp)) measurableSet_Ioc fun t ht => by
          have ht0 : 0 < t := ht.1
          have hbound := Θ3_symm_le_two_div_cube ctx (by linarith [inv_pos.mpr ht0] : 1 ≤ R + t⁻¹)
          dsimp only [f₂]
          calc Θ3 ctx ![1, 1, R + t⁻¹] / t ≤ (2 / (R + t⁻¹) ^ 3) / t :=
                div_le_div_of_nonneg_right hbound ht0.le
            _ ≤ (2 / (t⁻¹) ^ 3) / t :=
                div_le_div_of_nonneg_right (div_le_div_of_nonneg_left (by norm_num) (by positivity)
                  (pow_le_pow_left₀ (by positivity) (by linarith) 3)) ht0.le
            _ = 2 * t ^ 2 := by field_simp [ht0.ne']
            _ ≤ 2 * (R⁻¹) ^ 2 := by nlinarith [ht.1, ht.2]
            _ = 2 / R ^ 2 := by rw [inv_pow, div_eq_mul_inv]
      rw [MeasureTheory.setIntegral_const, smul_eq_mul, MeasureTheory.Measure.real_def,
        Real.volume_Ioc, ENNReal.toReal_ofReal (by linarith), sub_zero] at hle
      have h1 : R⁻¹ * (2 / R ^ 2) ≤ 2 / R ^ 2 := by
        calc R⁻¹ * (2 / R ^ 2) ≤ 1 * (2 / R ^ 2) := mul_le_mul_of_nonneg_right hRinv1 (by positivity)
          _ = 2 / R ^ 2 := one_mul _
      linarith
    have hp2 : (∫ t in Set.Ioc R⁻¹ 1, f₂ t) ≤ 2 / R ^ 2 := by
      have hinv_int : MeasureTheory.IntegrableOn (fun t : ℝ => (2 / R ^ 3) * t⁻¹)
          (Set.Ioc R⁻¹ 1) MeasureTheory.volume :=
        ((continuousOn_const.mul ((continuousOn_id : ContinuousOn (fun t : ℝ => t) (Set.Icc R⁻¹ 1)).inv₀
          fun t ht => (lt_of_lt_of_le hRinv ht.1).ne')).intervalIntegrable_of_Icc hRinv1).1
      have hle := MeasureTheory.setIntegral_mono_on (hf2_int.mono_set (Set.Ioc_subset_Ioc_left hRinv.le))
        hinv_int measurableSet_Ioc fun t ht => by
          have ht0 : 0 < t := lt_trans hRinv ht.1
          have hbound := Θ3_symm_le_two_div_cube ctx (by linarith [inv_pos.mpr ht0] : 1 ≤ R + t⁻¹)
          dsimp only [f₂]
          calc Θ3 ctx ![1, 1, R + t⁻¹] / t ≤ (2 / (R + t⁻¹) ^ 3) / t :=
                div_le_div_of_nonneg_right hbound ht0.le
            _ ≤ (2 / R ^ 3) / t :=
                div_le_div_of_nonneg_right (div_le_div_of_nonneg_left (by norm_num) (by positivity)
                  (pow_le_pow_left₀ hR0.le (by linarith [inv_pos.mpr ht0]) 3)) ht0.le
            _ = (2 / R ^ 3) * t⁻¹ := div_eq_mul_inv _ _
      have heq_i : (∫ t in Set.Ioc R⁻¹ 1, (2 / R ^ 3) * t⁻¹) = (2 / R ^ 3) * Real.log R := by
        rw [← intervalIntegral.integral_of_le hRinv1, intervalIntegral.integral_const_mul,
          integral_inv_of_pos hRinv one_pos, one_div, inv_inv]
      rw [heq_i] at hle
      have hlog : Real.log R ≤ R := by linarith [Real.log_le_sub_one_of_pos hR0]
      calc (∫ t in Set.Ioc R⁻¹ 1, f₂ t) ≤ (2 / R ^ 3) * Real.log R := hle
        _ ≤ (2 / R ^ 3) * R := mul_le_mul_of_nonneg_left hlog (by positivity)
        _ = 2 / R ^ 2 := by field_simp [hR0.ne']
    have h4 : 2 / R ^ 2 + 2 / R ^ 2 = 4 / R ^ 2 := by ring
    linarith
  -- Restrict `∫ Ioc 0 1, f₁` to `[(R * b₀)⁻¹, (R * a₀)⁻¹] ⊆ (0, 1]`
  have hlow_pt : 0 < (R * b₀)⁻¹ := inv_pos.mpr (mul_pos hR0 (by linarith))
  have hmid_le : (R * b₀)⁻¹ ≤ (R * a₀)⁻¹ := inv_anti₀ (mul_pos hR0 ha₀) (by nlinarith)
  have hhi_le1 : (R * a₀)⁻¹ ≤ 1 := by
    rw [inv_le_one_iff₀]; right
    have := mul_le_mul_of_nonneg_right hRa ha₀.le
    rw [one_div_mul_cancel ha₀.ne'] at this; exact this
  have hf1_sub : (∫ t in (R * b₀)⁻¹..(R * a₀)⁻¹, f₁ t) ≤ ∫ t in Set.Ioc (0 : ℝ) 1, f₁ t := by
    rw [intervalIntegral.integral_of_le hmid_le]
    exact MeasureTheory.setIntegral_mono_set hf1_int
      (MeasureTheory.ae_restrict_of_forall_mem measurableSet_Ioc fun t ht =>
        div_nonneg (Θ3_nonneg ctx fun i => by fin_cases i <;> simp [hR0, add_pos one_pos (inv_pos.mpr ht.1)]) ht.1.le)
      (Filter.Eventually.of_forall (Set.Ioc_subset_Ioc hlow_pt.le hhi_le1))
  -- Change of variables `t = (R * s)⁻¹`: `∫ t in (R * b₀)⁻¹..(R * a₀)⁻¹, f₁ t = R⁻¹ * ∫ s in a₀..b₀, Θ3 ![s + R⁻¹, 1, R⁻¹] / s`
  have hchg : (∫ t in (R * b₀)⁻¹..(R * a₀)⁻¹, f₁ t) =
      R⁻¹ * ∫ s in a₀..b₀, Θ3 ctx ![s + R⁻¹, 1, R⁻¹] / s := by
    have hg_cont : ContinuousOn (fun τ : ℝ => Θ3 ctx ![1 + τ, 1, R]) (Set.Icc (R * a₀) (R * b₀)) :=
      (Θ3_continuousOn ctx).comp (continuousOn_pi.mpr fun i => by
        fin_cases i
        · exact (continuous_const.add continuous_id).continuousOn
        · exact continuousOn_const
        · exact continuousOn_const) fun τ hτ i => by
          fin_cases i <;> simp [hR0, add_pos_of_pos_of_nonneg one_pos (le_trans (mul_pos hR0 ha₀).le hτ.1)]
    have h1 := intervalIntegral_comp_inv_div (a := (R * b₀)⁻¹) (b := (R * a₀)⁻¹) hlow_pt hmid_le
      (by rw [inv_inv, inv_inv]; exact hg_cont)
    rw [inv_inv, inv_inv] at h1
    have h2 := intervalIntegral.integral_comp_mul_left (fun τ : ℝ => Θ3 ctx ![1 + τ, 1, R] / τ) hR0.ne'
      (a := a₀) (b := b₀)
    rw [smul_eq_mul] at h2
    have h3 : (∫ s in a₀..b₀, Θ3 ctx ![1 + R * s, 1, R] / (R * s)) =
        (R ^ 2)⁻¹ * ∫ s in a₀..b₀, Θ3 ctx ![s + R⁻¹, 1, R⁻¹] / s := by
      rw [← intervalIntegral.integral_const_mul]
      refine intervalIntegral.integral_congr fun s hs => ?_
      rw [Set.uIcc_of_le hab₀.le] at hs
      have hs0 : 0 < s := lt_of_lt_of_le ha₀ hs.1
      have hsc : Θ3 ctx ![1 + R * s, 1, R] = R⁻¹ * Θ3 ctx ![R⁻¹ + s, R⁻¹, 1] := by
        have heq : (![1 + R * s, 1, R] : Fin 3 → ℝ) = fun i => R * (![R⁻¹ + s, R⁻¹, 1] : Fin 3 → ℝ) i := by
          funext i; fin_cases i <;> simp [mul_add, mul_inv_cancel₀ hR0.ne']
        rw [heq]; exact Θ3_scale ctx (fun i => by fin_cases i <;> simp [inv_pos.mpr hR0, add_pos (inv_pos.mpr hR0) hs0]) hR0
      have hp : Θ3 ctx ![R⁻¹ + s, R⁻¹, 1] = Θ3 ctx ![s + R⁻¹, 1, R⁻¹] := by
        have h := Θ3_perm ctx (Equiv.swap (1 : Fin 3) 2) (w := ![R⁻¹ + s, R⁻¹, 1])
          (fun i => by fin_cases i <;> simp [inv_pos.mpr hR0, add_pos (inv_pos.mpr hR0) hs0])
        have hcomp : (![R⁻¹ + s, R⁻¹, 1] : Fin 3 → ℝ) ∘ ⇑(Equiv.swap (1 : Fin 3) 2) = ![s + R⁻¹, 1, R⁻¹] := by
          funext i; fin_cases i <;> simp [Equiv.swap_apply_def, add_comm]
        rw [hcomp] at h; exact h.symm
      rw [hsc, hp]; field_simp [hR0.ne', hs0.ne']
    have h2' : (∫ τ in (R * a₀)..(R * b₀), Θ3 ctx ![1 + τ, 1, R] / τ) =
        R * (∫ s in a₀..b₀, Θ3 ctx ![1 + R * s, 1, R] / (R * s)) := by
      have := congrArg (fun z => R * z) h2
      rw [mul_inv_cancel_left₀ hR0.ne'] at this; exact this.symm
    calc (∫ t in (R * b₀)⁻¹..(R * a₀)⁻¹, f₁ t)
        = ∫ τ in (R * a₀)..(R * b₀), Θ3 ctx ![1 + τ, 1, R] / τ := h1
      _ = R * ((R ^ 2)⁻¹ * ∫ s in a₀..b₀, Θ3 ctx ![s + R⁻¹, 1, R⁻¹] / s) := by rw [h2', h3]
      _ = R⁻¹ * ∫ s in a₀..b₀, Θ3 ctx ![s + R⁻¹, 1, R⁻¹] / s := by field_simp [hR0.ne']
  have h17 : 11 / R ^ 2 + 4 / R ^ 2 + 2 / R ^ 2 = 17 / R ^ 2 := by ring
  have hcomb : R⁻¹ * ∫ s in a₀..b₀, Θ3 ctx ![s + R⁻¹, 1, R⁻¹] / s ≤ 17 / R ^ 2 := by linarith
  have hmul := mul_le_mul_of_nonneg_left hcomb hR0.le
  rw [mul_inv_cancel_left₀ hR0.ne'] at hmul
  have hrhs : R * (17 / R ^ 2) = 17 / R := by field_simp [hR0.ne']
  linarith

private lemma Θ3_bar_eq_zero (ctx : StarCtx) {s₀ : ℝ} (hs₀ : 0 < s₀) : Θ3_bar ctx s₀ 1 = 0 := by
  let a₀ : ℝ := s₀ / 2
  let b₀ : ℝ := 2 * s₀
  have ha₀ : 0 < a₀ := by dsimp only [a₀]; positivity
  have hab₀ : a₀ < b₀ := by dsimp only [a₀, b₀]; linarith
  -- Send `R → ∞` by dominated convergence on `Ioc a₀ b₀`
  have hlim_int : Tendsto (fun R : ℝ => ∫ s in Set.Ioc a₀ b₀, Θ3 ctx ![s + R⁻¹, 1, R⁻¹] / s)
      atTop (𝓝 (∫ s in Set.Ioc a₀ b₀, Θ3_bar ctx s 1 / s)) := by
    refine MeasureTheory.tendsto_integral_filter_of_dominated_convergence (fun _ => a₀⁻¹) ?_ ?_
      (MeasureTheory.integrableOn_const (by simp)) ?_
    · filter_upwards [eventually_gt_atTop (0 : ℝ)] with R (hR : 0 < R)
      have hc : ContinuousOn (fun s : ℝ => Θ3 ctx ![s + R⁻¹, 1, R⁻¹] / s) (Set.Ioc a₀ b₀) :=
        ((Θ3_continuousOn ctx).comp (continuousOn_pi.mpr fun i => by
          fin_cases i
          · exact (continuous_id.add continuous_const).continuousOn
          · exact continuousOn_const
          · exact continuousOn_const) fun s hs i => by
            fin_cases i <;> simp [inv_pos.mpr hR, add_pos (lt_trans ha₀ hs.1) (inv_pos.mpr hR)]).div
          continuousOn_id fun s hs => (lt_trans ha₀ hs.1).ne'
      exact hc.aestronglyMeasurable measurableSet_Ioc
    · filter_upwards [eventually_gt_atTop (0 : ℝ)] with R (hR : 0 < R)
      filter_upwards [MeasureTheory.ae_restrict_mem measurableSet_Ioc] with s hs
      have hs0 : 0 < s := lt_trans ha₀ hs.1
      rw [Real.norm_eq_abs, abs_of_nonneg (div_nonneg (Θ3_nonneg ctx fun i => by
        fin_cases i <;> simp [inv_pos.mpr hR, add_pos hs0 (inv_pos.mpr hR)]) hs0.le)]
      have hle := Θ3_le_inv_sum ctx (w := ![s + R⁻¹, 1, R⁻¹]) fun i => by
        fin_cases i <;> simp [inv_pos.mpr hR, add_pos hs0 (inv_pos.mpr hR)]
      rw [Fin.sum_univ_three] at hle; simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val] at hle
      have h1 : Θ3 ctx ![s + R⁻¹, 1, R⁻¹] ≤ 1 := by
        calc Θ3 ctx ![s + R⁻¹, 1, R⁻¹] ≤ (s + R⁻¹ + 1 + R⁻¹)⁻¹ := by convert hle using 2
          _ ≤ 1⁻¹ := inv_anti₀ one_pos (by linarith [inv_pos.mpr hR])
          _ = 1 := inv_one
      calc Θ3 ctx ![s + R⁻¹, 1, R⁻¹] / s ≤ 1 / s := div_le_div_of_nonneg_right h1 hs0.le
        _ = s⁻¹ := one_div s
        _ ≤ a₀⁻¹ := inv_anti₀ ha₀ hs.1.le
    · filter_upwards [MeasureTheory.ae_restrict_mem measurableSet_Ioc] with s hs
      have hs0 : 0 < s := lt_trans ha₀ hs.1
      have hinv_gt : Tendsto (fun R : ℝ => R⁻¹) atTop (𝓝[>] (0 : ℝ)) := by
        refine tendsto_nhdsWithin_iff.mpr ⟨tendsto_inv_atTop_zero (𝕜 := ℝ), ?_⟩
        filter_upwards [eventually_gt_atTop (0 : ℝ)] with R (hR : 0 < R); exact inv_pos.mpr hR
      have hbase := (Θ3_tendsto_bar ctx hs0 one_pos).comp hinv_gt
      have hdiff0 : Tendsto (fun R : ℝ => Θ3 ctx ![s + R⁻¹, 1, R⁻¹] - Θ3 ctx ![s, 1, R⁻¹]) atTop (𝓝 0) := by
        refine squeeze_zero_norm' (a := fun R => R⁻¹ / s ^ 2) ?_
          (by simpa using (tendsto_inv_atTop_zero (𝕜 := ℝ)).div_const (s ^ 2))
        filter_upwards [eventually_gt_atTop (0 : ℝ)] with R (hR : 0 < R)
        rw [Real.norm_eq_abs]
        have hb := (Θ3_update_bounds ctx (w := ![s, 1, R⁻¹])
          (fun i => by fin_cases i <;> simp [hs0, inv_pos.mpr hR]) (0 : Fin 3) (inv_nonneg.mpr hR.le)).2.2.2
        have hupd : Function.update (![s, 1, R⁻¹] : Fin 3 → ℝ) 0 ((![s, 1, R⁻¹] : Fin 3 → ℝ) 0 + R⁻¹) =
            ![s + R⁻¹, 1, R⁻¹] := by funext i; fin_cases i <;> simp
        rw [hupd] at hb; simp only [Matrix.cons_val_zero] at hb; exact hb
      have hsum := hdiff0.add hbase
      rw [zero_add] at hsum
      have hpt : Tendsto (fun R : ℝ => Θ3 ctx ![s + R⁻¹, 1, R⁻¹]) atTop (𝓝 (Θ3_bar ctx s 1)) :=
        hsum.congr fun R => by simp [Function.comp_apply]
      exact hpt.div_const s
  have hI_le : (∫ s in a₀..b₀, Θ3_bar ctx s 1 / s) ≤ 0 := by
    rw [intervalIntegral.integral_of_le hab₀.le]
    have hrhs_tend : Tendsto (fun R : ℝ => (17 : ℝ) / R) atTop (𝓝 0) := by
      have h := (tendsto_inv_atTop_zero (𝕜 := ℝ)).const_mul 17
      rw [mul_zero] at h
      exact h.congr fun R => by ring
    refine le_of_tendsto_of_tendsto hlim_int hrhs_tend ?_
    filter_upwards [eventually_ge_atTop (max 4 (1 / a₀))] with R hR
    rw [← intervalIntegral.integral_of_le hab₀.le]
    exact Θ3_bar_R_bound ctx ha₀ hab₀ (le_trans (le_max_left _ _) hR) (le_trans (le_max_right _ _) hR)
  have hcont : ContinuousOn (fun s : ℝ => Θ3_bar ctx s 1 / s) (Set.Icc a₀ b₀) :=
    ((Θ3_bar_continuousOn_left ctx one_pos).mono fun s hs => by show 0 < s; linarith [hs.1]).div
      continuousOn_id fun s hs => (by linarith [hs.1] : s ≠ 0)
  have hnn : ∀ s ∈ Set.Icc a₀ b₀, 0 ≤ Θ3_bar ctx s 1 / s := fun s hs =>
    div_nonneg (Θ3_bar_nonneg ctx (by linarith [hs.1]) one_pos) (by linarith [hs.1])
  have hzero := eq_zero_of_continuousOn_nonneg_integral_le_zero hab₀ hcont hnn hI_le s₀
    ⟨by dsimp only [a₀]; linarith, by dsimp only [b₀]; linarith⟩
  exact (div_eq_zero_iff.mp hzero).resolve_right hs₀.ne'

private lemma Θ3_small_r_ray_bound (ctx : StarCtx) :
    ∃ M₀ : ℝ, ∀ {r : ℝ}, 0 < r → r ≤ 1 →
      MeasureTheory.IntegrableOn (fun t : ℝ => (Θ3 ctx ![1, 1, r + t⁻¹] - Θ3 ctx ![1, 1 + t⁻¹, r]) / t)
        (Set.Ioi (0 : ℝ)) MeasureTheory.volume ∧
      (∫ t in Set.Ioi (0 : ℝ), (Θ3 ctx ![1, 1, r + t⁻¹] - Θ3 ctx ![1, 1 + t⁻¹, r]) / t) ≤
        M₀ * Θ3 ctx ![1, 1, r] := by
  obtain ⟨K_rig, _hK_pos, hK_spec⟩ := SimpleOmega94.kstar_upper_and_rigidity.2.2.1 3 (by omega : 2 < 3)
  refine ⟨2 * K_rig (1 / 2) + 2, fun {r} hr0 hr1 => ?_⟩
  let M₀ : ℝ := 2 * K_rig (1 / 2) + 2
  let a : Fin 3 → ℝ := ![1, 1, r⁻¹]
  have ha : ∀ i : Fin 3, 0 < a i := fun i => by fin_cases i <;> simp [a, inv_pos.mpr hr0]
  obtain ⟨H, hH_eq, hH_scale, hH_dist⟩ := starPrice3_some ctx ha
  have hH_dist_pos : ∀ i j : Fin 3, i ≠ j → 0 < Price.dist (some H) i j := fun i j hij => by
    rw [hH_dist i j hij]; linarith [ha i, ha j]
  obtain ⟨P_prof, c_asymp, β, hPlim, _hPindep, _hPmono, _hPcont, _hPscale, _hPeval, _hPdiag, _h2b, h2c, _h2d, h2e⟩ :=
    hK_spec ctx.F H hH_dist_pos
  have hray := Θ3_ray_diff_eq_Lambda_diff ctx ha H hH_eq P_prof c_asymp β hPlim h2c
    (p := 1) (q := 0) (r := 2) (by decide) (by decide) (by decide)
  have hΔ_eq : H.scale - DkStar a = Θ3 ctx ![1, 1, r] := by
    unfold Θ3 ΘStar ΔStar; rw [hH_scale]
    have hvec : (fun i : Fin 3 => ((![1, 1, r] : Fin 3 → ℝ) i)⁻¹) = a := by
      funext i; fin_cases i <;> simp [a]
    change D3 ctx a - DkStar a = D3 ctx (fun i => ((![1, 1, r] : Fin 3 → ℝ) i)⁻¹) - _
    rw [hvec]
  have hΔ_nn : 0 ≤ H.scale - DkStar a := by
    rw [hΔ_eq]; exact Θ3_nonneg ctx fun i => by fin_cases i <;> simp [hr0]
  have hu_ge : ∀ i : Fin 3, (1 / 2 : ℝ) ≤ uStar a i := fun i => by
    rw [uStar_three_symm (inv_pos.mpr hr0)]
    have hri1 : 1 ≤ r⁻¹ := (one_le_inv₀ hr0).mpr hr1
    fin_cases i
    · change (1 / 2 : ℝ) ≤ (1 + r⁻¹) / (1 + 2 * r⁻¹); rw [div_le_div_iff₀ two_pos (by positivity)]; linarith
    · change (1 / 2 : ℝ) ≤ (1 + r⁻¹) / (1 + 2 * r⁻¹); rw [div_le_div_iff₀ two_pos (by positivity)]; linarith
    · change (1 / 2 : ℝ) ≤ (2 * r⁻¹) / (1 + 2 * r⁻¹); rw [div_le_div_iff₀ two_pos (by positivity)]; linarith
  obtain ⟨C, hC⟩ := h2e a ha hH_dist (1 / 2) (by norm_num) (by norm_num) hu_ge
  have hC10 := hC 1 0 (by decide)
  have hC20 := hC 2 0 (by decide)
  have hc_diff : c_asymp 1 0 (uStar a) - c_asymp 2 0 (uStar a) ≤ 2 * K_rig (1 / 2) * (H.scale - DkStar a) := by
    have htri : |c_asymp 1 0 (uStar a) - c_asymp 2 0 (uStar a)| ≤
        |c_asymp 1 0 (uStar a) - C| + |c_asymp 2 0 (uStar a) - C| := by
      have : c_asymp 1 0 (uStar a) - c_asymp 2 0 (uStar a) =
          (c_asymp 1 0 (uStar a) - C) - (c_asymp 2 0 (uStar a) - C) := by ring
      rw [this]; exact abs_sub _ _
    have hle := le_trans (le_abs_self _) htri
    have h10 : |c_asymp 1 0 (uStar a) - C| ≤ K_rig (1 / 2) * (H.scale - DkStar a) := hC10
    have h20 : |c_asymp 2 0 (uStar a) - C| ≤ K_rig (1 / 2) * (H.scale - DkStar a) := hC20
    linarith
  have hb1_pos : 0 < a 1 * uStar a 1 := mul_pos (ha 1) (uStar_three_pos ha 1)
  have hb2_ge : (2 / 3 : ℝ) ≤ a 2 * uStar a 2 := by
    rw [uStar_three_symm (inv_pos.mpr hr0)]
    simp only [a, Matrix.cons_val_two, Matrix.tail_cons, Matrix.head_cons]
    have h1 : r⁻¹ * (2 * r⁻¹ / (1 + 2 * r⁻¹)) = 2 / (r * (r + 2)) := by
      field_simp [hr0.ne', (by positivity : (1 : ℝ) + 2 * r⁻¹ ≠ 0), (by linarith : r + 2 ≠ 0)]
    rw [h1, div_le_div_iff₀ (by norm_num) (by positivity)]; nlinarith
  have hlog1_nn : 0 ≤ (H.scale - (a 2 + a 0)) * Real.log (1 + (H.scale - DkStar a) / (a 1 * uStar a 1)) := by
    have hbS := bS_eq_sum_au (by omega : 2 < 3) ha (p := 2) (q := 0) (by decide)
    have hS : (Finset.univ.erase (2 : Fin 3)).erase 0 = {1} := by decide
    rw [hS, Finset.sum_singleton] at hbS
    exact mul_nonneg (by linarith) (Real.log_nonneg (by linarith [div_nonneg hΔ_nn hb1_pos.le]))
  have hlog2_le : (H.scale - (a 1 + a 0)) * Real.log (1 + (H.scale - DkStar a) / (a 2 * uStar a 2)) ≤
      2 * (H.scale - DkStar a) := by
    have hbS := bS_eq_sum_au (by omega : 2 < 3) ha (p := 1) (q := 0) (by decide)
    have hS : (Finset.univ.erase (1 : Fin 3)).erase 0 = {2} := by decide
    rw [hS, Finset.sum_singleton] at hbS
    have hB_eq : H.scale - (a 1 + a 0) = a 2 * uStar a 2 + (H.scale - DkStar a) := by linarith
    have hb2_pos : 0 < a 2 * uStar a 2 := by linarith
    have hlog_le : Real.log (1 + (H.scale - DkStar a) / (a 2 * uStar a 2)) ≤
        (H.scale - DkStar a) / (a 2 * uStar a 2) := by
      linarith [Real.log_le_sub_one_of_pos (by positivity : 0 < 1 + (H.scale - DkStar a) / (a 2 * uStar a 2))]
    have hΔ_le : H.scale - DkStar a ≤ 1 / 2 := by
      rw [hΔ_eq]
      have h := Θ3_le_inv_sum ctx (w := ![1, 1, r]) fun i => by fin_cases i <;> simp [hr0]
      rw [Fin.sum_univ_three] at h; simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val] at h
      calc Θ3 ctx ![1, 1, r] ≤ (1 + 1 + r)⁻¹ := by convert h using 2
        _ ≤ (2 : ℝ)⁻¹ := inv_anti₀ two_pos (by linarith)
        _ = 1 / 2 := by norm_num
    have hrat_le : (H.scale - DkStar a) / (a 2 * uStar a 2) ≤ 1 := by
      rw [div_le_one hb2_pos]; linarith
    calc (H.scale - (a 1 + a 0)) * Real.log (1 + (H.scale - DkStar a) / (a 2 * uStar a 2))
        ≤ (a 2 * uStar a 2 + (H.scale - DkStar a)) * ((H.scale - DkStar a) / (a 2 * uStar a 2)) := by
          rw [hB_eq]; exact mul_le_mul_of_nonneg_left hlog_le (by linarith)
      _ = (1 + (H.scale - DkStar a) / (a 2 * uStar a 2)) * (H.scale - DkStar a) := by
          rw [add_mul, mul_div_cancel₀ _ hb2_pos.ne']; ring
      _ ≤ 2 * (H.scale - DkStar a) := mul_le_mul_of_nonneg_right (by linarith) hΔ_nn
  have hh_eq : ∀ t : ℝ,
      (Θ3 ctx (Function.update (fun i => (a i)⁻¹) 2 ((a 2)⁻¹ + t⁻¹)) -
       Θ3 ctx (Function.update (fun i => (a i)⁻¹) 1 ((a 1)⁻¹ + t⁻¹))) / t =
      (Θ3 ctx ![1, 1, r + t⁻¹] - Θ3 ctx ![1, 1 + t⁻¹, r]) / t := fun t => by
    congr 2
    · congr 1; funext i; fin_cases i <;> simp [a]
    · congr 1; funext i; fin_cases i <;> simp [a]
  refine ⟨hray.1.congr_fun (fun t _ => hh_eq t) measurableSet_Ioi, ?_⟩
  have heq_int : (∫ t in Set.Ioi (0 : ℝ), (Θ3 ctx ![1, 1, r + t⁻¹] - Θ3 ctx ![1, 1 + t⁻¹, r]) / t) =
      ∫ t in Set.Ioi (0 : ℝ),
        (Θ3 ctx (Function.update (fun i => (a i)⁻¹) 2 ((a 2)⁻¹ + t⁻¹)) -
         Θ3 ctx (Function.update (fun i => (a i)⁻¹) 1 ((a 1)⁻¹ + t⁻¹))) / t :=
    MeasureTheory.setIntegral_congr_fun measurableSet_Ioi fun t _ => (hh_eq t).symm
  have hray2 := hray.2; dsimp only at hray2
  rw [heq_int, hray2, ← hΔ_eq]
  linarith

private lemma Θ3_small_r_split_bound (ctx : StarCtx) {M₀ δ r : ℝ}
    (hδ0 : 0 < δ) (hδ4 : δ ≤ 1 / 4) (hr0 : 0 < r)
    (hint : MeasureTheory.IntegrableOn (fun t : ℝ => (Θ3 ctx ![1, 1, r + t⁻¹] - Θ3 ctx ![1, 1 + t⁻¹, r]) / t)
      (Set.Ioi (0 : ℝ)) MeasureTheory.volume)
    (hbound : (∫ t in Set.Ioi (0 : ℝ), (Θ3 ctx ![1, 1, r + t⁻¹] - Θ3 ctx ![1, 1 + t⁻¹, r]) / t) ≤
      M₀ * Θ3 ctx ![1, 1, r]) :
    (∫ t in Set.Ioc (1 / 2 : ℝ) 2, Θ3 ctx ![1, 1, r + t⁻¹] / t) -
    (∫ t in Set.Ioc (0 : ℝ) δ⁻¹, Θ3 ctx ![1, 1 + t⁻¹, r] / t) ≤
    M₀ * Θ3 ctx ![1, 1, r] + (5 / 4) * δ := by
  have hδinv : 2 ≤ δ⁻¹ := by rw [le_inv_comm₀ two_pos hδ0]; linarith
  have hδinv_pos : 0 < δ⁻¹ := inv_pos.mpr hδ0
  let h (t : ℝ) : ℝ := (Θ3 ctx ![1, 1, r + t⁻¹] - Θ3 ctx ![1, 1 + t⁻¹, r]) / t
  have hsplit : (∫ t in Set.Ioi (0 : ℝ), h t) =
      (∫ t in Set.Ioc (0 : ℝ) δ⁻¹, h t) + ∫ t in Set.Ioi δ⁻¹, h t := by
    have hu : Set.Ioi (0 : ℝ) = Set.Ioc (0 : ℝ) δ⁻¹ ∪ Set.Ioi δ⁻¹ := by
      ext t; simp only [Set.mem_Ioi, Set.mem_union, Set.mem_Ioc]
      constructor
      · intro ht; by_cases h1 : t ≤ δ⁻¹; exact Or.inl ⟨ht, h1⟩; exact Or.inr (lt_of_not_ge h1)
      · rintro (⟨ht, _⟩ | ht); exact ht; linarith
    rw [hu, MeasureTheory.setIntegral_union Set.Ioc_disjoint_Ioi_same measurableSet_Ioi
      (hint.mono_set Set.Ioc_subset_Ioi_self) (hint.mono_set (Set.Ioi_subset_Ioi hδinv_pos.le))]
  have htail : -((5 / 4) * δ) ≤ ∫ t in Set.Ioi δ⁻¹, h t := by
    have hsq : MeasureTheory.IntegrableOn (fun t : ℝ => (-(5 / 4 : ℝ)) * (t ^ 2)⁻¹)
        (Set.Ioi δ⁻¹) MeasureTheory.volume := (integrableOn_inv_sq_Ioi hδinv_pos).const_mul (-(5 / 4))
    have hle := MeasureTheory.setIntegral_mono_on hsq (hint.mono_set (Set.Ioi_subset_Ioi hδinv_pos.le))
      measurableSet_Ioi fun t ht => by
        have ht0 : 0 < t := lt_trans hδinv_pos ht
        have hw : ∀ i : Fin 3, 0 < (![1, 1, r] : Fin 3 → ℝ) i := fun i => by fin_cases i <;> simp [hr0]
        have hb1 := (Θ3_update_bounds ctx hw (2 : Fin 3) (inv_nonneg.mpr ht0.le)).2.1
        have hb2 := (Θ3_update_bounds ctx hw (1 : Fin 3) (inv_nonneg.mpr ht0.le)).2.2.1
        have hu1 : Function.update (![1, 1, r] : Fin 3 → ℝ) 2 ((![1, 1, r] : Fin 3 → ℝ) 2 + t⁻¹) = ![1, 1, r + t⁻¹] := by
          funext i; fin_cases i <;> simp
        have hu2 : Function.update (![1, 1, r] : Fin 3 → ℝ) 1 ((![1, 1, r] : Fin 3 → ℝ) 1 + t⁻¹) = ![1, 1 + t⁻¹, r] := by
          funext i; fin_cases i <;> simp
        have hsum_eq : ∑ i : Fin 3, (![1, 1, r] : Fin 3 → ℝ) i = 2 + r := by rw [Fin.sum_univ_three]; simp; ring
        rw [hu1, hsum_eq] at hb1; rw [hu2] at hb2
        simp only [Matrix.cons_val_one, Matrix.cons_val_zero, one_pow, div_one] at hb2
        have hlow1 : -(t⁻¹ / 4) ≤ -(t⁻¹ / (2 + r) ^ 2) :=
          neg_le_neg (div_le_div_of_nonneg_left (inv_nonneg.mpr ht0.le) (by norm_num) (by nlinarith))
        have hdiff : -((5 / 4) * t⁻¹) ≤ Θ3 ctx ![1, 1, r + t⁻¹] - Θ3 ctx ![1, 1 + t⁻¹, r] := by linarith
        have h1 : -(5 / 4 : ℝ) * (t ^ 2)⁻¹ = (-((5 / 4) * t⁻¹)) / t := by field_simp [ht0.ne']
        rw [h1]; exact div_le_div_of_nonneg_right hdiff ht0.le
    rw [MeasureTheory.integral_const_mul, integral_inv_sq_Ioi hδinv_pos, inv_inv] at hle
    linarith
  -- Split `h = f₁ - f₂` on `Ioc 0 δ⁻¹`
  let f₁ (t : ℝ) : ℝ := Θ3 ctx ![1, 1, r + t⁻¹] / t
  let f₂ (t : ℝ) : ℝ := Θ3 ctx ![1, 1 + t⁻¹, r] / t
  have hf1_int : MeasureTheory.IntegrableOn f₁ (Set.Ioc (0 : ℝ) δ⁻¹) MeasureTheory.volume := by
    have hinv_c : ContinuousOn (fun t : ℝ => t⁻¹) (Set.Ioc (0 : ℝ) δ⁻¹) :=
      continuousOn_id.inv₀ fun t ht => ht.1.ne'
    have hcont : ContinuousOn f₁ (Set.Ioc (0 : ℝ) δ⁻¹) :=
      ((Θ3_continuousOn ctx).comp (continuousOn_pi.mpr fun i => by
        fin_cases i
        · exact continuousOn_const
        · exact continuousOn_const
        · exact continuousOn_const.add hinv_c) fun t ht i => by
        fin_cases i <;> simp [add_pos hr0 (inv_pos.mpr ht.1)]).div continuousOn_id fun t ht => ht.1.ne'
    refine (MeasureTheory.integrableOn_const (C := (1 : ℝ)) (by simp)).mono'
      (hcont.aestronglyMeasurable measurableSet_Ioc) ?_
    filter_upwards [MeasureTheory.ae_restrict_mem measurableSet_Ioc] with t ht
    rw [Real.norm_eq_abs, abs_of_nonneg (div_nonneg (Θ3_nonneg ctx fun i => by fin_cases i <;> simp [add_pos hr0 (inv_pos.mpr ht.1)]) ht.1.le)]
    have hle := Θ3_le_inv_sum ctx (w := ![1, 1, r + t⁻¹]) fun i => by fin_cases i <;> simp [add_pos hr0 (inv_pos.mpr ht.1)]
    rw [Fin.sum_univ_three] at hle; simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val] at hle
    rw [div_le_one ht.1]
    calc Θ3 ctx ![1, 1, r + t⁻¹] ≤ (1 + 1 + (r + t⁻¹))⁻¹ := by convert hle using 2
      _ ≤ (t⁻¹)⁻¹ := inv_anti₀ (inv_pos.mpr ht.1) (by linarith)
      _ = t := inv_inv t
  have hf2_int : MeasureTheory.IntegrableOn f₂ (Set.Ioc (0 : ℝ) δ⁻¹) MeasureTheory.volume := by
    have hinv_c : ContinuousOn (fun t : ℝ => t⁻¹) (Set.Ioc (0 : ℝ) δ⁻¹) :=
      continuousOn_id.inv₀ fun t ht => ht.1.ne'
    have hcont : ContinuousOn f₂ (Set.Ioc (0 : ℝ) δ⁻¹) :=
      ((Θ3_continuousOn ctx).comp (continuousOn_pi.mpr fun i => by
        fin_cases i
        · exact continuousOn_const
        · exact continuousOn_const.add hinv_c
        · exact continuousOn_const) fun t ht i => by
        fin_cases i <;> simp [hr0, add_pos one_pos (inv_pos.mpr ht.1)]).div continuousOn_id fun t ht => ht.1.ne'
    refine (MeasureTheory.integrableOn_const (C := (1 : ℝ)) (by simp)).mono'
      (hcont.aestronglyMeasurable measurableSet_Ioc) ?_
    filter_upwards [MeasureTheory.ae_restrict_mem measurableSet_Ioc] with t ht
    rw [Real.norm_eq_abs, abs_of_nonneg (div_nonneg (Θ3_nonneg ctx fun i => by fin_cases i <;> simp [hr0, add_pos one_pos (inv_pos.mpr ht.1)]) ht.1.le)]
    have hle := Θ3_le_inv_sum ctx (w := ![1, 1 + t⁻¹, r]) fun i => by fin_cases i <;> simp [hr0, add_pos one_pos (inv_pos.mpr ht.1)]
    rw [Fin.sum_univ_three] at hle; simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val] at hle
    rw [div_le_one ht.1]
    calc Θ3 ctx ![1, 1 + t⁻¹, r] ≤ (1 + (1 + t⁻¹) + r)⁻¹ := by convert hle using 2
      _ ≤ (t⁻¹)⁻¹ := inv_anti₀ (inv_pos.mpr ht.1) (by linarith)
      _ = t := inv_inv t
  have hIoc_sub : (∫ t in Set.Ioc (0 : ℝ) δ⁻¹, h t) =
      (∫ t in Set.Ioc (0 : ℝ) δ⁻¹, f₁ t) - ∫ t in Set.Ioc (0 : ℝ) δ⁻¹, f₂ t := by
    have heq : (∫ t in Set.Ioc (0 : ℝ) δ⁻¹, h t) = ∫ t in Set.Ioc (0 : ℝ) δ⁻¹, (f₁ t - f₂ t) :=
      MeasureTheory.setIntegral_congr_fun measurableSet_Ioc fun t _ => by dsimp only [h, f₁, f₂]; rw [sub_div]
    rw [heq, MeasureTheory.integral_sub hf1_int hf2_int]
  have hf1_sub : (∫ t in Set.Ioc (1 / 2 : ℝ) 2, f₁ t) ≤ ∫ t in Set.Ioc (0 : ℝ) δ⁻¹, f₁ t :=
    MeasureTheory.setIntegral_mono_set hf1_int
      (MeasureTheory.ae_restrict_of_forall_mem measurableSet_Ioc fun t ht =>
        div_nonneg (Θ3_nonneg ctx fun i => by fin_cases i <;> simp [add_pos hr0 (inv_pos.mpr ht.1)]) ht.1.le)
      (Filter.Eventually.of_forall (Set.Ioc_subset_Ioc (by norm_num) hδinv))
  linarith

private lemma D3_unit_eq_eight_thirds (ctx : StarCtx) : D3 ctx ![1, 1, 1] = (8 : ℝ) / 3 := by
  obtain ⟨M₀, hr_bound⟩ := Θ3_small_r_ray_bound ctx
  have hδ_bound : ∀ {δ : ℝ}, 0 < δ → δ ≤ 1 / 4 →
      (∫ t in (1 / 2 : ℝ)..2, Θ3 ctx ![1, 1, t⁻¹] / t) ≤ (5 / 4) * δ := by
    intro δ hδ0 hδ4
    -- Send `r ↓ 0` in `Θ3_small_r_split_bound` via dominated convergence on `Ioc (1/2) 2` and `Ioc 0 δ⁻¹`
    have hlim1 : Tendsto (fun r : ℝ => ∫ t in Set.Ioc (1 / 2 : ℝ) 2, Θ3 ctx ![1, 1, r + t⁻¹] / t)
        (𝓝[>] (0 : ℝ)) (𝓝 (∫ t in Set.Ioc (1 / 2 : ℝ) 2, Θ3 ctx ![1, 1, t⁻¹] / t)) := by
      refine MeasureTheory.tendsto_integral_filter_of_dominated_convergence (fun _ => (1 : ℝ)) ?_ ?_
        (MeasureTheory.integrableOn_const (by simp)) ?_
      · filter_upwards [self_mem_nhdsWithin] with r (hr : 0 < r)
        have hinv_c : ContinuousOn (fun t : ℝ => t⁻¹) (Set.Ioc (1 / 2 : ℝ) 2) :=
          continuousOn_id.inv₀ fun t ht => (by linarith [ht.1] : t ≠ 0)
        exact (((Θ3_continuousOn ctx).comp (continuousOn_pi.mpr fun i => by
          fin_cases i
          · exact continuousOn_const
          · exact continuousOn_const
          · exact continuousOn_const.add hinv_c) fun t ht i => by
          fin_cases i <;> simp [add_pos hr (inv_pos.mpr (by linarith [ht.1] : 0 < t))]).div
          continuousOn_id fun t ht => (by linarith [ht.1] : t ≠ 0)).aestronglyMeasurable measurableSet_Ioc
      · filter_upwards [self_mem_nhdsWithin] with r (hr : 0 < r)
        filter_upwards [MeasureTheory.ae_restrict_mem measurableSet_Ioc] with t ht
        have ht0 : 0 < t := by linarith [ht.1]
        rw [Real.norm_eq_abs, abs_of_nonneg (div_nonneg (Θ3_nonneg ctx fun i => by fin_cases i <;> simp [add_pos hr (inv_pos.mpr ht0)]) ht0.le)]
        have hle := Θ3_le_inv_sum ctx (w := ![1, 1, r + t⁻¹]) fun i => by fin_cases i <;> simp [add_pos hr (inv_pos.mpr ht0)]
        rw [Fin.sum_univ_three] at hle; simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val] at hle
        rw [div_le_one ht0]
        calc Θ3 ctx ![1, 1, r + t⁻¹] ≤ (1 + 1 + (r + t⁻¹))⁻¹ := by convert hle using 2
          _ ≤ (t⁻¹)⁻¹ := inv_anti₀ (inv_pos.mpr ht0) (by linarith)
          _ = t := inv_inv t
      · filter_upwards [MeasureTheory.ae_restrict_mem measurableSet_Ioc] with t ht
        have ht0 : 0 < t := by linarith [ht.1]
        have hopen_pos : IsOpen { w : Fin 3 → ℝ | ∀ i, 0 < w i } := by
          have hset : { w : Fin 3 → ℝ | ∀ i, 0 < w i } = ⋂ i : Fin 3, { w : Fin 3 → ℝ | 0 < w i } := by ext w; simp
          rw [hset]; exact isOpen_iInter_of_finite fun i => isOpen_lt continuous_const (continuous_apply i)
        have hid0 : Tendsto (fun r : ℝ => r) (𝓝[>] (0 : ℝ)) (𝓝 (0 : ℝ)) :=
          tendsto_nhdsWithin_of_tendsto_nhds tendsto_id
        have harg : Tendsto (fun r : ℝ => (![1, 1, r + t⁻¹] : Fin 3 → ℝ)) (𝓝[>] (0 : ℝ)) (𝓝 ![1, 1, t⁻¹]) :=
          tendsto_pi_nhds.mpr fun i => by
            fin_cases i
            · exact tendsto_const_nhds
            · exact tendsto_const_nhds
            · simpa using hid0.add_const t⁻¹
        have hc := ((Θ3_continuousOn ctx).continuousAt (hopen_pos.mem_nhds fun i => by fin_cases i <;> simp [inv_pos.mpr ht0])).tendsto.comp harg
        exact hc.div_const t
    have hlim2 : Tendsto (fun r : ℝ => ∫ t in Set.Ioc (0 : ℝ) δ⁻¹, Θ3 ctx ![1, 1 + t⁻¹, r] / t)
        (𝓝[>] (0 : ℝ)) (𝓝 0) := by
      have hzero_int : 𝓝 (0 : ℝ) = 𝓝 (∫ _t in Set.Ioc (0 : ℝ) δ⁻¹, (0 : ℝ)) := by simp
      rw [hzero_int]
      have hconst1 : MeasureTheory.IntegrableOn (fun _ : ℝ => (1 : ℝ)) (Set.Ioc (0 : ℝ) δ⁻¹) MeasureTheory.volume :=
        MeasureTheory.integrableOn_const (by simp)
      refine MeasureTheory.tendsto_integral_filter_of_dominated_convergence (fun _ => (1 : ℝ)) ?_ ?_ hconst1 ?_
      · filter_upwards [self_mem_nhdsWithin] with r (hr : 0 < r)
        have hinv_c : ContinuousOn (fun t : ℝ => t⁻¹) (Set.Ioc (0 : ℝ) δ⁻¹) :=
          continuousOn_id.inv₀ fun t ht => ht.1.ne'
        exact (((Θ3_continuousOn ctx).comp (continuousOn_pi.mpr fun i => by
          fin_cases i
          · exact continuousOn_const
          · exact continuousOn_const.add hinv_c
          · exact continuousOn_const) fun t ht i => by
          fin_cases i <;> simp [hr, add_pos one_pos (inv_pos.mpr ht.1)]).div
          continuousOn_id fun t ht => ht.1.ne').aestronglyMeasurable measurableSet_Ioc
      · filter_upwards [self_mem_nhdsWithin] with r (hr : 0 < r)
        filter_upwards [MeasureTheory.ae_restrict_mem measurableSet_Ioc] with t ht
        rw [Real.norm_eq_abs, abs_of_nonneg (div_nonneg (Θ3_nonneg ctx fun i => by fin_cases i <;> simp [hr, add_pos one_pos (inv_pos.mpr ht.1)]) ht.1.le)]
        have hle := Θ3_le_inv_sum ctx (w := ![1, 1 + t⁻¹, r]) fun i => by fin_cases i <;> simp [hr, add_pos one_pos (inv_pos.mpr ht.1)]
        rw [Fin.sum_univ_three] at hle; simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val] at hle
        rw [div_le_one ht.1]
        calc Θ3 ctx ![1, 1 + t⁻¹, r] ≤ (1 + (1 + t⁻¹) + r)⁻¹ := by convert hle using 2
          _ ≤ (t⁻¹)⁻¹ := inv_anti₀ (inv_pos.mpr ht.1) (by linarith)
          _ = t := inv_inv t
      · filter_upwards [MeasureTheory.ae_restrict_mem measurableSet_Ioc] with t ht
        have h1t : 0 < 1 + t⁻¹ := add_pos one_pos (inv_pos.mpr ht.1)
        have hlim := (Θ3_tendsto_bar ctx one_pos h1t).div_const t
        rw [Θ3_bar_symm ctx h1t one_pos, Θ3_bar_eq_zero ctx h1t, zero_div] at hlim
        exact hlim
    have hlim_rhs : Tendsto (fun r : ℝ => M₀ * Θ3 ctx ![1, 1, r] + (5 / 4) * δ)
        (𝓝[>] (0 : ℝ)) (𝓝 ((5 / 4) * δ)) := by
      have h1 := ((Θ3_tendsto_bar ctx one_pos one_pos).const_mul M₀).add_const ((5 / 4) * δ)
      rw [Θ3_bar_eq_zero ctx one_pos, mul_zero, zero_add] at h1
      exact h1
    rw [intervalIntegral.integral_of_le (by norm_num : (1 / 2 : ℝ) ≤ 2)]
    have hlim_lhs := hlim1.sub hlim2
    rw [sub_zero] at hlim_lhs
    refine le_of_tendsto_of_tendsto hlim_lhs hlim_rhs ?_
    filter_upwards [Ioo_mem_nhdsGT zero_lt_one] with r ⟨hr0, hr1⟩
    obtain ⟨hint, hbound⟩ := hr_bound hr0 hr1.le
    exact Θ3_small_r_split_bound ctx hδ0 hδ4 hr0 hint hbound
  -- Send `δ ↓ 0` to get `∫ t in (1/2)..2, Θ3 ![1, 1, t⁻¹] / t ≤ 0`
  have hI_le : (∫ t in (1 / 2 : ℝ)..2, Θ3 ctx ![1, 1, t⁻¹] / t) ≤ 0 := by
    by_contra hpos; push Not at hpos
    let δ : ℝ := min (1 / 4) ((∫ t in (1 / 2 : ℝ)..2, Θ3 ctx ![1, 1, t⁻¹] / t) / 4)
    have hδ0 : 0 < δ := lt_min (by norm_num) (by positivity)
    have hδ4 : δ ≤ 1 / 4 := min_le_left _ _
    have hδ_lt : (5 / 4) * δ < ∫ t in (1 / 2 : ℝ)..2, Θ3 ctx ![1, 1, t⁻¹] / t := by
      have h2 : δ ≤ (∫ t in (1 / 2 : ℝ)..2, Θ3 ctx ![1, 1, t⁻¹] / t) / 4 := min_le_right _ _
      linarith
    linarith [hδ_bound hδ0 hδ4]
  have hcont : ContinuousOn (fun t : ℝ => Θ3 ctx ![1, 1, t⁻¹] / t) (Set.Icc (1 / 2 : ℝ) 2) := by
    have hinv_c : ContinuousOn (fun t : ℝ => t⁻¹) (Set.Icc (1 / 2 : ℝ) 2) :=
      continuousOn_id.inv₀ fun t ht => (by linarith [ht.1] : t ≠ 0)
    exact ((Θ3_continuousOn ctx).comp (continuousOn_pi.mpr fun i => by
      fin_cases i
      · exact continuousOn_const
      · exact continuousOn_const
      · exact hinv_c) fun t ht i => by
      fin_cases i <;> simp [inv_pos.mpr (by linarith [ht.1] : 0 < t)]).div
      continuousOn_id fun t ht => (by linarith [ht.1] : t ≠ 0)
  have hnn : ∀ t ∈ Set.Icc (1 / 2 : ℝ) 2, 0 ≤ Θ3 ctx ![1, 1, t⁻¹] / t := fun t ht =>
    div_nonneg (Θ3_nonneg ctx fun i => by fin_cases i <;> simp [inv_pos.mpr (by linarith [ht.1] : 0 < t)]) (by linarith [ht.1])
  have hzero := eq_zero_of_continuousOn_nonneg_integral_le_zero (by norm_num) hcont hnn hI_le 1
    ⟨by norm_num, by norm_num⟩
  simp only [inv_one, div_one] at hzero
  rw [Θ3_eq] at hzero
  have hinv1 : (fun i : Fin 3 => ((![1, 1, (1 : ℝ)] : Fin 3 → ℝ) i)⁻¹) = ![1, 1, 1] := by
    funext i; fin_cases i <;> simp
  have hsum1 : ∑ i : Fin 3, (![1, 1, (1 : ℝ)] : Fin 3 → ℝ) i = 3 := by
    rw [Fin.sum_univ_three]; simp; norm_num
  rw [hinv1, hsum1] at hzero
  linarith

/-! ## Section 6: From `D_3(1, 1, 1) = 8 / 3` to `9 / 4 ≤ MME.matMulExp F` -/

private noncomputable def eval3 {K : Type} [Field K] {V : Fin 3 → Type}
    [∀ s, AddCommGroup (V s)] [∀ s, Module K (V s)]
    (f : ∀ s : Fin 3, V s →ₗ[K] K) : PiTensorProduct K V →ₗ[K] K :=
  (constantBaseRingEquiv (Fin 3) K).toLinearMap ∘ₗ PiTensorProduct.map f

private lemma eval3_tprod {K : Type} [Field K] {V : Fin 3 → Type}
    [∀ s, AddCommGroup (V s)] [∀ s, Module K (V s)]
    (f : ∀ s : Fin 3, V s →ₗ[K] K) (v : ∀ s : Fin 3, V s) :
    eval3 f (tprod K v) = ∏ s : Fin 3, f s (v s) := by
  simp only [eval3, LinearMap.coe_comp, Function.comp_apply, PiTensorProduct.map_tprod,
    AlgEquiv.toLinearMap_apply, constantBaseRingEquiv_tprod]

private lemma eval3_interchange {K : Type} [Field K]
    {U W : Fin 3 → Type}
    [∀ s, AddCommGroup (U s)] [∀ s, Module K (U s)]
    [∀ s, AddCommGroup (W s)] [∀ s, Module K (W s)]
    (f : ∀ s : Fin 3, U s →ₗ[K] K) (g : ∀ s : Fin 3, W s →ₗ[K] K)
    (x : PiTensorProduct K U) (y : PiTensorProduct K W) :
    eval3 (fun s => (TensorProduct.lid K K).toLinearMap ∘ₗ TensorProduct.map (f s) (g s))
        (MME.interchange x y) = eval3 f x * eval3 g y := by
  induction x using PiTensorProduct.induction_on with
  | smul_tprod r u =>
    induction y using PiTensorProduct.induction_on with
    | smul_tprod c w =>
      simp only [map_smul, LinearMap.smul_apply, smul_eq_mul, interchange_tprod_gen,
        eval3_tprod, LinearMap.coe_comp, Function.comp_apply, TensorProduct.map_tmul,
        LinearEquiv.coe_coe, TensorProduct.lid_tmul, Finset.prod_mul_distrib]
      ring
    | add y₁ y₂ hy₁ hy₂ =>
      simp only [map_add, hy₁, hy₂, mul_add]
  | add x₁ x₂ hx₁ hx₂ =>
    simp only [map_add, LinearMap.add_apply, hx₁, hx₂, add_mul]

private lemma MMObj_ne_zero (K : Type) [Field K] {n : ℕ} (hn : 0 < n) :
    (MME.MMObj K n n n).t ≠ 0 := by
  intro h0
  let z : Fin n := ⟨0, hn⟩
  let f : ∀ s : Fin 3, MME.MMSpace K n n n s →ₗ[K] K := fun s =>
    match s with
    | ⟨0, _⟩ => LinearMap.proj (z, z)
    | ⟨1, _⟩ => LinearMap.proj (z, z)
    | ⟨2, _⟩ => LinearMap.proj (z, z)
  have h1 : eval3 f (MME.MMTensor K n n n) = 0 := by
    have h0' : MME.MMTensor K n n n = (0 : PiTensorProduct K (MME.MMSpace K n n n)) := h0
    rw [h0', map_zero]
  have h2 : eval3 f (MME.MMTensor K n n n) = 1 := by
    unfold MME.MMTensor
    simp only [map_sum, eval3_tprod, Fin.prod_univ_three]
    rw [Finset.sum_eq_single z]
    · rw [Finset.sum_eq_single z]
      · rw [Finset.sum_eq_single z]
        · simp [f]
        · intro k _ hk
          have hne : (z, z) ≠ (z, k) := fun h => hk (congrArg Prod.snd h).symm
          simp [f, Pi.single_apply, hne]
        · intro h; exact absurd (Finset.mem_univ _) h
      · intro j _ hj; refine Finset.sum_eq_zero fun k _ => ?_
        have hne : (z, z) ≠ (z, j) := fun h => hj (congrArg Prod.snd h).symm
        simp [f, Pi.single_apply, hne]
      · intro h; exact absurd (Finset.mem_univ _) h
    · intro i _ hi; refine Finset.sum_eq_zero fun j _ => Finset.sum_eq_zero fun k _ => ?_
      have hne : (z, z) ≠ (i, j) := fun h => hi (congrArg Prod.fst h).symm
      simp [f, Pi.single_apply, hne]
    · intro h; exact absurd (Finset.mem_univ _) h
  rw [h2] at h1; exact one_ne_zero h1

private lemma MMObj_restrict_diag_rank (K : Type) [Field K] (n : ℕ) :
    MME.TensorObj.Restrict (MME.MMObj K n n n)
      (MME.TensorObj.diagObj K 3 (MME.tensorRank (MME.MMTensor K n n n))) := by
  let S : Set ℕ := { r | ∃ f : Fin r → ∀ i, MME.MMSpace K n n n i, MME.MMTensor K n n n = ∑ j, tprod K (f j) }
  have hne : S.Nonempty := by
    let e := Fintype.equivFin ((Fin n × Fin n) × Fin n)
    refine ⟨Fintype.card ((Fin n × Fin n) × Fin n), fun m s =>
      let ijk := e.symm m
      match s with
      | ⟨0, _⟩ => (Pi.single (ijk.1.1, ijk.1.2) 1 : Fin n × Fin n → K)
      | ⟨1, _⟩ => (Pi.single (ijk.1.2, ijk.2) 1 : Fin n × Fin n → K)
      | ⟨2, _⟩ => (Pi.single (ijk.2, ijk.1.1) 1 : Fin n × Fin n → K), ?_⟩
    unfold MME.MMTensor
    rw [← Fintype.sum_prod_type', ← Fintype.sum_prod_type']
    rw [← Equiv.sum_comp e.symm]
    refine Finset.sum_congr rfl fun m _ => rfl
  obtain ⟨f, hf⟩ := Nat.sInf_mem hne
  let r := MME.tensorRank (MME.MMTensor K n n n)
  let φ : ∀ s : Fin 3, (Fin r → K) →ₗ[K] MME.MMSpace K n n n s := fun s =>
    { toFun := fun v => ∑ j : Fin r, v j • f j s
      map_add' := fun u v => by
        simp only [Pi.add_apply, add_smul, Finset.sum_add_distrib]
      map_smul' := fun c v => by
        simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply, Finset.smul_sum, mul_smul] }
  refine ⟨φ, ?_⟩
  change PiTensorProduct.map φ (∑ j : Fin r, tprod K fun _ => (Pi.single j 1 : Fin r → K)) = MME.MMTensor K n n n
  rw [map_sum, hf]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [PiTensorProduct.map_tprod]
  congr 1; funext s; dsimp only [φ, LinearMap.coe_mk, AddHom.coe_mk]
  rw [Finset.sum_eq_single j]
  · rw [Pi.single_eq_same, one_smul]
  · intro j' _ hne'; rw [Pi.single_eq_of_ne hne', zero_smul]
  · intro h; exact absurd (Finset.mem_univ _) h

private lemma eval3_edge_tensor_eq_one (K : Type) [Field K] (i j : Fin 3)
    {n : ℕ} (hn : 0 < n) :
    let d : Fin 3 → ℕ := fun s => if s = i ∨ s = j then n else 1
    let hd : ∀ s, 0 < d s := fun s => by dsimp only [d]; split_ifs <;> [exact hn; exact one_pos]
    eval3 (fun s : Fin 3 => LinearMap.proj (R := K) (φ := fun _ : Fin (d s) => K) ⟨0, hd s⟩)
      (∑ k : Fin n, tprod K (s := finSpace K d) fun s =>
        if hs : s = i ∨ s = j then Pi.single ⟨k.1, by simp [d, hs]⟩ 1
        else Pi.single ⟨0, by simp [d, hs]⟩ 1) = 1 := by
  intro d hd
  let z : Fin n := ⟨0, hn⟩
  rw [map_sum, Finset.sum_eq_single z]
  · rw [eval3_tprod]
    refine Finset.prod_eq_one fun s _ => ?_
    simp only [LinearMap.proj_apply]
    split_ifs with hs <;> simp [z]
  · intro k _ hk
    rw [eval3_tprod]
    refine Finset.prod_eq_zero (Finset.mem_univ i) ?_
    simp only [LinearMap.proj_apply, true_or, ↓reduceDIte]
    refine Pi.single_eq_of_ne ?_ _
    intro h; exact hk (Fin.ext (congrArg Fin.val h).symm)
  · intro h; exact absurd (Finset.mem_univ _) h

private lemma edge3_kron_ne_zero (K : Type) [Field K] {n : ℕ} (hn : 0 < n) :
    (MME.TensorObj.kron (edgeObj K 3 0 1 n) (edgeObj K 3 1 2 n)).t ≠ 0 ∧
    (MME.TensorObj.kron (MME.TensorObj.kron (edgeObj K 3 0 1 n) (edgeObj K 3 1 2 n))
      (edgeObj K 3 2 0 n)).t ≠ 0 := by
  let d01 : Fin 3 → ℕ := fun s => if s = (0 : Fin 3) ∨ s = 1 then n else 1
  let d12 : Fin 3 → ℕ := fun s => if s = (1 : Fin 3) ∨ s = 2 then n else 1
  let d20 : Fin 3 → ℕ := fun s => if s = (2 : Fin 3) ∨ s = 0 then n else 1
  let hd01 : ∀ s, 0 < d01 s := fun s => by dsimp only [d01]; split_ifs <;> [exact hn; exact one_pos]
  let hd12 : ∀ s, 0 < d12 s := fun s => by dsimp only [d12]; split_ifs <;> [exact hn; exact one_pos]
  let hd20 : ∀ s, 0 < d20 s := fun s => by dsimp only [d20]; split_ifs <;> [exact hn; exact one_pos]
  let t01 : PiTensorProduct K (finSpace K d01) :=
    ∑ k : Fin n, tprod K (s := finSpace K d01) fun s =>
      if hs : s = 0 ∨ s = 1 then Pi.single ⟨k.1, by simp [d01, hs]⟩ 1
      else Pi.single ⟨0, by simp [d01, hs]⟩ 1
  let t12 : PiTensorProduct K (finSpace K d12) :=
    ∑ k : Fin n, tprod K (s := finSpace K d12) fun s =>
      if hs : s = 1 ∨ s = 2 then Pi.single ⟨k.1, by simp [d12, hs]⟩ 1
      else Pi.single ⟨0, by simp [d12, hs]⟩ 1
  let t20 : PiTensorProduct K (finSpace K d20) :=
    ∑ k : Fin n, tprod K (s := finSpace K d20) fun s =>
      if hs : s = 2 ∨ s = 0 then Pi.single ⟨k.1, by simp [d20, hs]⟩ 1
      else Pi.single ⟨0, by simp [d20, hs]⟩ 1
  have hE01 : edgeObj K 3 0 1 n = mkFinObj K d01 t01 := by
    dsimp only [edgeObj, d01, t01]; rw [dif_neg (by decide)]
  have hE12 : edgeObj K 3 1 2 n = mkFinObj K d12 t12 := by
    dsimp only [edgeObj, d12, t12]; rw [dif_neg (by decide)]
  have hE20 : edgeObj K 3 2 0 n = mkFinObj K d20 t20 := by
    dsimp only [edgeObj, d20, t20]; rw [dif_neg (by decide)]
  rw [hE01, hE12, hE20]
  let f01 : ∀ s : Fin 3, finSpace K d01 s →ₗ[K] K := fun s => LinearMap.proj ⟨0, hd01 s⟩
  let f12 : ∀ s : Fin 3, finSpace K d12 s →ₗ[K] K := fun s => LinearMap.proj ⟨0, hd12 s⟩
  let f20 : ∀ s : Fin 3, finSpace K d20 s →ₗ[K] K := fun s => LinearMap.proj ⟨0, hd20 s⟩
  have h1 : eval3 f01 t01 = 1 := eval3_edge_tensor_eq_one K 0 1 hn
  have h2 : eval3 f12 t12 = 1 := eval3_edge_tensor_eq_one K 1 2 hn
  have h3 : eval3 f20 t20 = 1 := eval3_edge_tensor_eq_one K 2 0 hn
  let f12_prod : ∀ s : Fin 3, finSpace K d01 s ⊗[K] finSpace K d12 s →ₗ[K] K :=
    fun s => (TensorProduct.lid K K).toLinearMap ∘ₗ TensorProduct.map (f01 s) (f12 s)
  have h12 : eval3 f12_prod (MME.interchange t01 t12) = 1 := by
    rw [eval3_interchange, h1, h2, mul_one]
  have h123 : eval3 (fun s => (TensorProduct.lid K K).toLinearMap ∘ₗ TensorProduct.map (f12_prod s) (f20 s))
      (MME.interchange (MME.interchange t01 t12) t20) = 1 := by
    rw [eval3_interchange, h12, h3, mul_one]
  constructor
  · intro h0
    have h0' : MME.interchange t01 t12 = 0 := h0
    rw [h0', map_zero] at h12; exact zero_ne_one h12
  · intro h0
    have h0' : MME.interchange (MME.interchange t01 t12) t20 = 0 := h0
    rw [h0', map_zero] at h123; exact zero_ne_one h123

private lemma edge3_kron_restrict_MMObj (K : Type) [Field K] (n : ℕ) :
    MME.TensorObj.Restrict
      (MME.TensorObj.kron (MME.TensorObj.kron (edgeObj K 3 0 1 n) (edgeObj K 3 1 2 n))
        (edgeObj K 3 2 0 n))
      (MME.MMObj K n n n) := by
  let E01 := edgeObj K 3 0 1 n
  let E12 := edgeObj K 3 1 2 n
  let E20 := edgeObj K 3 2 0 n
  have hE01 : E01 = mkFinObj K (fun s => if s = (0 : Fin 3) ∨ s = 1 then n else 1)
      (∑ k : Fin n, tprod K (s := finSpace K (fun s => if s = (0 : Fin 3) ∨ s = 1 then n else 1)) fun s =>
        if hs : s = 0 ∨ s = 1 then Pi.single ⟨k.1, by simp [hs]⟩ 1
        else Pi.single ⟨0, by simp [hs]⟩ 1) := by
    dsimp only [E01, edgeObj]; rw [dif_neg (by decide)]
  have hE12 : E12 = mkFinObj K (fun s => if s = (1 : Fin 3) ∨ s = 2 then n else 1)
      (∑ k : Fin n, tprod K (s := finSpace K (fun s => if s = (1 : Fin 3) ∨ s = 2 then n else 1)) fun s =>
        if hs : s = 1 ∨ s = 2 then Pi.single ⟨k.1, by simp [hs]⟩ 1
        else Pi.single ⟨0, by simp [hs]⟩ 1) := by
    dsimp only [E12, edgeObj]; rw [dif_neg (by decide)]
  have hE20 : E20 = mkFinObj K (fun s => if s = (2 : Fin 3) ∨ s = 0 then n else 1)
      (∑ k : Fin n, tprod K (s := finSpace K (fun s => if s = (2 : Fin 3) ∨ s = 0 then n else 1)) fun s =>
        if hs : s = 2 ∨ s = 0 then Pi.single ⟨k.1, by simp [hs]⟩ 1
        else Pi.single ⟨0, by simp [hs]⟩ 1) := by
    dsimp only [E20, edgeObj]; rw [dif_neg (by decide)]
  let d01 : Fin 3 → ℕ := fun s => if s = (0 : Fin 3) ∨ s = 1 then n else 1
  let d12 : Fin 3 → ℕ := fun s => if s = (1 : Fin 3) ∨ s = 2 then n else 1
  let d20 : Fin 3 → ℕ := fun s => if s = (2 : Fin 3) ∨ s = 0 then n else 1
  show MME.TensorObj.Restrict (MME.TensorObj.kron (MME.TensorObj.kron E01 E12) E20) (MME.MMObj K n n n)
  rw [hE01, hE12, hE20]
  let ψ0 : (Fin n × Fin n → K) →ₗ[K] (finSpace K d01 0 ⊗[K] finSpace K d12 0) ⊗[K] finSpace K d20 0 :=
    { toFun := fun v => ∑ i : Fin n, ∑ j : Fin n,
        v (i, j) • (((Pi.single ⟨j.1, by simp [d01]⟩ 1 : finSpace K d01 0) ⊗ₜ[K]
          (Pi.single ⟨0, by simp [d12]⟩ 1 : finSpace K d12 0)) ⊗ₜ[K]
          (Pi.single ⟨i.1, by simp [d20]⟩ 1 : finSpace K d20 0))
      map_add' := fun u v => by
        simp only [Pi.add_apply, add_smul, Finset.sum_add_distrib]
      map_smul' := fun c v => by
        simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply, Finset.smul_sum, mul_smul] }
  let ψ1 : (Fin n × Fin n → K) →ₗ[K] (finSpace K d01 1 ⊗[K] finSpace K d12 1) ⊗[K] finSpace K d20 1 :=
    { toFun := fun v => ∑ j : Fin n, ∑ k : Fin n,
        v (j, k) • (((Pi.single ⟨j.1, by simp [d01]⟩ 1 : finSpace K d01 1) ⊗ₜ[K]
          (Pi.single ⟨k.1, by simp [d12]⟩ 1 : finSpace K d12 1)) ⊗ₜ[K]
          (Pi.single ⟨0, by simp [d20]⟩ 1 : finSpace K d20 1))
      map_add' := fun u v => by
        simp only [Pi.add_apply, add_smul, Finset.sum_add_distrib]
      map_smul' := fun c v => by
        simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply, Finset.smul_sum, mul_smul] }
  let ψ2 : (Fin n × Fin n → K) →ₗ[K] (finSpace K d01 2 ⊗[K] finSpace K d12 2) ⊗[K] finSpace K d20 2 :=
    { toFun := fun v => ∑ k : Fin n, ∑ i : Fin n,
        v (k, i) • (((Pi.single ⟨0, by simp [d01]⟩ 1 : finSpace K d01 2) ⊗ₜ[K]
          (Pi.single ⟨k.1, by simp [d12]⟩ 1 : finSpace K d12 2)) ⊗ₜ[K]
          (Pi.single ⟨i.1, by simp [d20]⟩ 1 : finSpace K d20 2))
      map_add' := fun u v => by
        simp only [Pi.add_apply, add_smul, Finset.sum_add_distrib]
      map_smul' := fun c v => by
        simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply, Finset.smul_sum, mul_smul] }
  let ψ : ∀ s : Fin 3, MME.MMSpace K n n n s →ₗ[K]
      (finSpace K d01 s ⊗[K] finSpace K d12 s) ⊗[K] finSpace K d20 s := fun s =>
    match s with
    | ⟨0, _⟩ => ψ0
    | ⟨1, _⟩ => ψ1
    | ⟨2, _⟩ => ψ2
  refine ⟨ψ, ?_⟩
  change PiTensorProduct.map ψ (MME.MMTensor K n n n) =
    MME.interchange
      (MME.interchange
        (∑ j : Fin n, tprod K (s := finSpace K d01) fun s =>
          if hs : s = 0 ∨ s = 1 then Pi.single ⟨j.1, by simp [d01, hs]⟩ 1
          else Pi.single ⟨0, by simp [d01, hs]⟩ 1)
        (∑ k : Fin n, tprod K (s := finSpace K d12) fun s =>
          if hs : s = 1 ∨ s = 2 then Pi.single ⟨k.1, by simp [d12, hs]⟩ 1
          else Pi.single ⟨0, by simp [d12, hs]⟩ 1))
      (∑ i : Fin n, tprod K (s := finSpace K d20) fun s =>
        if hs : s = 2 ∨ s = 0 then Pi.single ⟨i.1, by simp [d20, hs]⟩ 1
        else Pi.single ⟨0, by simp [d20, hs]⟩ 1)
  unfold MME.MMTensor
  simp only [map_sum, LinearMap.sum_apply, interchange_tprod_gen]
  conv_lhs => arg 2; ext i; rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun j _ => ?_
  rw [PiTensorProduct.map_tprod]
  congr 1; funext s
  fin_cases s
  · change ψ0 (Pi.single (i, j) 1) = _
    dsimp only [ψ0, LinearMap.coe_mk, AddHom.coe_mk]
    rw [Finset.sum_eq_single i]
    · rw [Finset.sum_eq_single j]
      · simp
      · intro j' _ hj'; rw [Pi.single_eq_of_ne (fun h => hj' (congrArg Prod.snd h)), zero_smul]
      · intro h; exact absurd (Finset.mem_univ _) h
    · intro i' _ hi'; refine Finset.sum_eq_zero fun j' _ => ?_
      rw [Pi.single_eq_of_ne (fun h => hi' (congrArg Prod.fst h)), zero_smul]
    · intro h; exact absurd (Finset.mem_univ _) h
  · change ψ1 (Pi.single (j, k) 1) = _
    dsimp only [ψ1, LinearMap.coe_mk, AddHom.coe_mk]
    rw [Finset.sum_eq_single j]
    · rw [Finset.sum_eq_single k]
      · simp
      · intro k' _ hk'; rw [Pi.single_eq_of_ne (fun h => hk' (congrArg Prod.snd h)), zero_smul]
      · intro h; exact absurd (Finset.mem_univ _) h
    · intro j' _ hj'; refine Finset.sum_eq_zero fun k' _ => ?_
      rw [Pi.single_eq_of_ne (fun h => hj' (congrArg Prod.fst h)), zero_smul]
    · intro h; exact absurd (Finset.mem_univ _) h
  · change ψ2 (Pi.single (k, i) 1) = _
    dsimp only [ψ2, LinearMap.coe_mk, AddHom.coe_mk]
    rw [Finset.sum_eq_single k]
    · rw [Finset.sum_eq_single i]
      · simp
      · intro i' _ hi'; rw [Pi.single_eq_of_ne (fun h => hi' (congrArg Prod.snd h)), zero_smul]
      · intro h; exact absurd (Finset.mem_univ _) h
    · intro k' _ hk'; refine Finset.sum_eq_zero fun i' _ => ?_
      rw [Pi.single_eq_of_ne (fun h => hk' (congrArg Prod.fst h)), zero_smul]
    · intro h; exact absurd (Finset.mem_univ _) h

private lemma nine_quarters_le_matMulExp_of_unit_three_star (ctx : StarCtx)
    (hD3 : D3 ctx ![1, 1, 1] = (8 : ℝ) / 3) :
    (9 : ℝ) / 4 ≤ MME.matMulExp ctx.F := by
  unfold MME.matMulExp
  refine le_ciInf fun n => ?_
  split_ifs with hn1
  · have hn : 0 < n := by omega
    let P := starPrice3 ctx ![1, 1, 1]
    have hscale : P.scale = (8 : ℝ) / 3 := hD3
    have hdist : ∀ i j : Fin 3, i ≠ j → P.dist i j = 2 := fun i j hij => by
      dsimp only [P, starPrice3]; rw [ctx.X.price_edge]
      have h1 := ctx.hdist_ne i.castSucc j.castSucc 1 1 (fun h => hij (Fin.castSucc_injective 3 h)) zero_le_one zero_le_one
      have hi : (![1, 1, (1 : ℝ)] : Fin 3 → ℝ) i = 1 := by fin_cases i <;> rfl
      have hj : (![1, 1, (1 : ℝ)] : Fin 3 → ℝ) j = 1 := by fin_cases j <;> rfl
      rw [hi, hj, h1]; norm_num
    let r : ℕ := MME.tensorRank (MME.MMTensor ctx.F n n n)
    have hr_pos : 0 < r := by
      by_contra hr0; push Not at hr0
      have hr_eq : r = 0 := Nat.eq_zero_of_le_zero hr0
      obtain ⟨f, hf⟩ := MMObj_restrict_diag_rank ctx.F n
      change PiTensorProduct.map f (MME.TensorObj.diagObj ctx.F 3 r).t = (MME.MMObj ctx.F n n n).t at hf
      have hdiag0 : (MME.TensorObj.diagObj ctx.F 3 r).t = 0 := by
        unfold MME.TensorObj.diagObj
        have : IsEmpty (Fin r) := by rw [hr_eq]; infer_instance
        simp
      rw [hdiag0, map_zero] at hf
      exact MMObj_ne_zero ctx.F hn hf.symm
    obtain ⟨hne12, hne123⟩ := edge3_kron_ne_zero ctx.F hn
    have hE01_ne := edgeObj_ne_zero (K := ctx.F) (by decide : (0 : Fin 3) ≠ 1) hn
    have hE12_ne := edgeObj_ne_zero (K := ctx.F) (by decide : (1 : Fin 3) ≠ 2) hn
    have hE20_ne := edgeObj_ne_zero (K := ctx.F) (by decide : (2 : Fin 3) ≠ 0) hn
    have hchain : P.eval (MME.TensorObj.kron (MME.TensorObj.kron (edgeObj ctx.F 3 0 1 n) (edgeObj ctx.F 3 1 2 n))
          (edgeObj ctx.F 3 2 0 n)) ≤ P.eval (MME.TensorObj.diagObj ctx.F 3 r) :=
      (pb_eval_mono P (edge3_kron_restrict_MMObj ctx.F n) hne123).trans
        (pb_eval_mono P (MMObj_restrict_diag_rank ctx.F n) (MMObj_ne_zero ctx.F hn))
    rw [pb_eval_kron P hne12 hE20_ne, pb_eval_kron P hE01_ne hE12_ne,
      pb_eval_edge P 0 1 hn,
      pb_eval_edge P 1 2 hn,
      pb_eval_edge P 2 0 hn,
      hdist 0 1 (by decide), hdist 1 2 (by decide), hdist 2 0 (by decide),
      pb_eval_diag P hr_pos, hscale] at hchain
    have hlogn_pos : 0 < Real.log (n : ℝ) := Real.log_pos (by exact_mod_cast hn1)
    rw [le_div_iff₀ hlogn_pos]
    linarith
  · norm_num

end SimpleOmega94.FourStarProp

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
    (hTight : (X.price (by omega : 1 < 4) (fun i : Fin 4 => ray i 1)).scale ≤ 3) :
    (X.price (by omega : 1 < 3) (fun i : Fin 3 => ray i.castSucc 1)).scale = (8 : ℝ) / 3 ∧
      (9 : ℝ) / 4 ≤ MME.matMulExp F := by
  let ctx : SimpleOmega94.FourStarProp.StarCtx :=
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
      hSymm := hSymm
      hTight := hTight }
  have hD3 := SimpleOmega94.FourStarProp.D3_unit_eq_eight_thirds ctx
  have hunit : (fun i : Fin 3 => ray i.castSucc (![1, 1, (1 : ℝ)] i)) = fun i : Fin 3 => ray i.castSucc 1 := by
    funext i; fin_cases i <;> rfl
  refine ⟨?_, SimpleOmega94.FourStarProp.nine_quarters_le_matMulExp_of_unit_three_star ctx hD3⟩
  change (X.price (by omega : 1 < 3) (fun i : Fin 3 => ray i.castSucc (![1, 1, (1 : ℝ)] i))).scale = (8 : ℝ) / 3 at hD3
  rwa [hunit] at hD3
