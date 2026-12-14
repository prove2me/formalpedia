-- Prove2me | solution 1 for SimpleOmega94.k3_telescoping_bound
-- status  : SKETCH_ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-12-14T07:21:49.051608+00:00
-- url     : https://prove2.me/submissions/4d9d245f-46c2-47a8-9df3-cbbc8e71c7b5
-- note    : a sketch -- it imports a theorem that is still Open,
--           so it depends on `sorryAx` until that child is proved.

import Definitions.hex_33.hex_e0.Def_SimpleOmega94_PolyMul
import Theorems.hex_ab.hex_b6.Thm_SimpleOmega94_poly_profile_concavity_and_tripling
import Mathlib.Analysis.SpecialFunctions.Log.Deriv

set_option autoImplicit false

universe u

open MME SimpleOmega94 PiTensorProduct BigOperators Filter Topology

namespace SimpleOmega94.K3Telescoping

/-- `MMObj K n 1 1` restricts to `MMObj K 1 n n` by tracing out mode `1` (`Fin n × Fin n → K`),
establishing the triangle inequality `θ₁ φ ≤ θ₂ φ + θ₃ φ`. -/
private lemma restrict_MM_triangle {K : Type u} [Field K] (n : ℕ) :
    TensorObj.Restrict (MMObj K n 1 1) (MMObj K 1 n n) := by
  let f0 : MMSpace K 1 n n 0 →ₗ[K] MMSpace K n 1 1 0 :=
    { toFun := fun g p => g (0, p.1)
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  let f1 : MMSpace K 1 n n 1 →ₗ[K] MMSpace K n 1 1 1 :=
    { toFun := fun g _ => ∑ j : Fin n, g (j, j)
      map_add' := fun x y => by ext p; simp [Finset.sum_add_distrib]
      map_smul' := fun c x => by ext p; simp [Finset.mul_sum] }
  let f2 : MMSpace K 1 n n 2 →ₗ[K] MMSpace K n 1 1 2 :=
    { toFun := fun g p => g (p.2, 0)
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  let f : ∀ s : Fin 3, MMSpace K 1 n n s →ₗ[K] MMSpace K n 1 1 s := fun s =>
    match s with
    | ⟨0, _⟩ => f0
    | ⟨1, _⟩ => f1
    | ⟨2, _⟩ => f2
  refine ⟨f, ?_⟩
  show PiTensorProduct.map f (MMTensor K 1 n n) = MMTensor K n 1 1
  rw [MMTensor, MMTensor, map_sum]
  simp_rw [map_sum, PiTensorProduct.map_tprod]
  rw [Fin.sum_univ_one]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Fin.sum_univ_one, Fin.sum_univ_one]
  rw [Finset.sum_eq_single i]
  · congr 1
    funext s
    match s with
    | ⟨0, _⟩ =>
      ext ⟨a, b⟩; fin_cases b
      simp [f, f0, Pi.single_apply]
    | ⟨1, _⟩ =>
      ext ⟨a, b⟩; fin_cases a; fin_cases b
      simp only [f, f1, LinearMap.coe_mk, AddHom.coe_mk, Pi.single_apply, Prod.mk.injEq]
      rw [Finset.sum_eq_single i]
      · simp
      · intro j _ hj; simp [hj]
      · intro h; exact absurd (Finset.mem_univ _) h
    | ⟨2, _⟩ =>
      ext ⟨a, b⟩; fin_cases a
      simp [f, f2, Pi.single_apply]
  · intro k _ hki
    have hf1_zero : f 1 (Pi.single (i, k) (1 : K) : Fin n × Fin n → K) = 0 := by
      ext ⟨a, b⟩
      simp only [f, f1, LinearMap.coe_mk, AddHom.coe_mk, Pi.zero_apply]
      refine Finset.sum_eq_zero fun j _ => ?_
      simp only [Pi.single_apply, Prod.mk.injEq]
      split_ifs with h
      · exfalso; exact hki (h.2.symm.trans h.1)
      · rfl
    exact MultilinearMap.map_coord_zero (tprod K) (1 : Fin 3) hf1_zero
  · intro h; exact absurd (Finset.mem_univ _) h

/-- `permPoint φ cyclicPerm` cyclically shifts `(θ₁, θ₂, θ₃) ↦ (θ₂, θ₃, θ₁)`. -/
private lemma theta_permPoint_cyclic {K : Type u} [Field K]
    (φ : AsymptoticSpectrumPoint (TensorQ K 3) (tensorPreorder K)) :
    (mmTensorData K).θ₁ (permPoint φ cyclicPerm) = (mmTensorData K).θ₂ φ ∧
    (mmTensorData K).θ₂ (permPoint φ cyclicPerm) = (mmTensorData K).θ₃ φ ∧
    (mmTensorData K).θ₃ (permPoint φ cyclicPerm) = (mmTensorData K).θ₁ φ := by
  refine (mmTensorData K).theta_cyclic (φ := φ) (φ' := permPoint φ cyclicPerm) ?_
  intro n m p
  change φ (TensorQ.permAut cyclicPerm (TensorQ.toQ (MMObj K n m p))) =
    φ (TensorQ.toQ (MMObj K p n m))
  rw [permAut_MMq]

/-- `permObj (Equiv.swap 1 0) (MMObj K 1 1 q)` is isomorphic to `MMObj K q 1 1`. -/
private lemma permObj_swap10_MM11q {K : Type u} [Field K] (q : ℕ) :
    TensorObj.Isomorphic
      (TensorObj.permObj (Equiv.swap (1 : Fin 3) 0) (MMObj K 1 1 q))
      (MMObj K q 1 1) := by
  let e0 : MMSpace K q 1 1 0 ≃ₗ[K] MMSpace K 1 1 q 1 :=
    { toFun := fun g p => g (p.2, 0)
      invFun := fun g p => g (0, p.1)
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl
      left_inv := fun g => by ext ⟨a, b⟩; fin_cases b; rfl
      right_inv := fun g => by ext ⟨a, b⟩; fin_cases a; rfl }
  let e1 : MMSpace K q 1 1 1 ≃ₗ[K] MMSpace K 1 1 q 0 :=
    { toFun := fun g _ => g (0, 0)
      invFun := fun g _ => g (0, 0)
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl
      left_inv := fun g => by ext ⟨a, b⟩; fin_cases a; fin_cases b; rfl
      right_inv := fun g => by ext ⟨a, b⟩; fin_cases a; fin_cases b; rfl }
  let e2 : MMSpace K q 1 1 2 ≃ₗ[K] MMSpace K 1 1 q 2 :=
    { toFun := fun g p => g (0, p.1)
      invFun := fun g p => g (p.2, 0)
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl
      left_inv := fun g => by ext ⟨a, b⟩; fin_cases a; rfl
      right_inv := fun g => by ext ⟨a, b⟩; fin_cases b; rfl }
  let fwd : ∀ s : Fin 3,
      MMSpace K 1 1 q ((Equiv.swap (1 : Fin 3) 0).symm s) →ₗ[K] MMSpace K q 1 1 s := fun s =>
    match s with
    | ⟨0, _⟩ => e0.symm.toLinearMap
    | ⟨1, _⟩ => e1.symm.toLinearMap
    | ⟨2, _⟩ => e2.symm.toLinearMap
  let bwd : ∀ s : Fin 3,
      MMSpace K q 1 1 s →ₗ[K] MMSpace K 1 1 q ((Equiv.swap (1 : Fin 3) 0).symm s) := fun s =>
    match s with
    | ⟨0, _⟩ => e0.toLinearMap
    | ⟨1, _⟩ => e1.toLinearMap
    | ⟨2, _⟩ => e2.toLinearMap
  have hbwd_t : PiTensorProduct.map bwd (MMTensor K q 1 1) =
      PiTensorProduct.reindex K (MMSpace K 1 1 q) (Equiv.swap (1 : Fin 3) 0) (MMTensor K 1 1 q) := by
    rw [MMTensor, MMTensor, map_sum, map_sum]
    simp_rw [map_sum, PiTensorProduct.map_tprod, PiTensorProduct.reindex_tprod]
    rw [Fin.sum_univ_one, Fin.sum_univ_one]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [Fin.sum_univ_one, Fin.sum_univ_one]
    congr 1
    funext s
    match s with
    | ⟨0, _⟩ =>
      change e0 (Pi.single (k, (0 : Fin 1)) (1 : K)) = Pi.single ((0 : Fin 1), k) (1 : K)
      funext ⟨a, b⟩; fin_cases a
      simp [e0, Pi.single_apply]
    | ⟨1, _⟩ =>
      change e1 (Pi.single ((0 : Fin 1), (0 : Fin 1)) (1 : K)) = Pi.single ((0 : Fin 1), (0 : Fin 1)) (1 : K)
      funext ⟨a, b⟩; fin_cases a; fin_cases b
      simp [e1]
    | ⟨2, _⟩ =>
      change e2 (Pi.single ((0 : Fin 1), k) (1 : K)) = Pi.single (k, (0 : Fin 1)) (1 : K)
      funext ⟨a, b⟩; fin_cases b
      simp [e2, Pi.single_apply]
  have hcomp : (fun s => fwd s ∘ₗ bwd s) = fun s => LinearMap.id := by
    funext s
    match s with
    | ⟨0, _⟩ => exact LinearMap.ext fun x => e0.left_inv x
    | ⟨1, _⟩ => exact LinearMap.ext fun x => e1.left_inv x
    | ⟨2, _⟩ => exact LinearMap.ext fun x => e2.left_inv x
  refine ⟨⟨bwd, hbwd_t⟩, ⟨fwd, ?_⟩⟩
  show PiTensorProduct.map fwd
      (PiTensorProduct.reindex K (MMSpace K 1 1 q) (Equiv.swap (1 : Fin 3) 0) (MMTensor K 1 1 q)) =
    MMTensor K q 1 1
  rw [← hbwd_t, ← LinearMap.comp_apply, ← PiTensorProduct.map_comp, hcomp,
    PiTensorProduct.map_id, LinearMap.id_apply]

private lemma θ₃_permPoint_swap10 {K : Type u} [Field K]
    (φ : AsymptoticSpectrumPoint (TensorQ K 3) (tensorPreorder K)) :
    (mmTensorData K).θ₃ (permPoint φ (Equiv.swap (1 : Fin 3) 0)) = (mmTensorData K).θ₁ φ := by
  unfold MMData.θ₃ MMData.θ₁
  congr 1
  change Real.log (φ (TensorQ.toQ (TensorObj.permObj (Equiv.swap (1 : Fin 3) 0) (MMObj K 1 1 2)))) =
    Real.log (φ (TensorQ.toQ (MMObj K 2 1 1)))
  have hq : TensorQ.toQ (TensorObj.permObj (Equiv.swap (1 : Fin 3) 0) (MMObj K 1 1 2)) =
      TensorQ.toQ (MMObj K 2 1 1) :=
    Quotient.sound (permObj_swap10_MM11q (K := K) 2)
  rw [hq]

private lemma permPoint_comp {K : Type u} [Field K]
    (φ : AsymptoticSpectrumPoint (TensorQ K 3) (tensorPreorder K))
    (σ τ : Equiv.Perm (Fin 3)) :
    permPoint (permPoint φ σ) τ = permPoint φ (σ * τ) := by
  ext x
  induction x using Quotient.inductionOn with | _ X =>
  change φ (TensorQ.toQ (TensorObj.permObj σ (TensorObj.permObj τ X))) =
    φ (TensorQ.toQ (TensorObj.permObj (σ * τ) X))
  congr 1
  apply Quotient.sound
  have ht : (TensorObj.permObj σ (TensorObj.permObj τ X)).t =
      (TensorObj.permObj (σ * τ) X).t := by
    show (PiTensorProduct.reindex K (fun i => X.V (τ.symm i)) σ)
        ((PiTensorProduct.reindex K X.V τ) X.t) =
      (PiTensorProduct.reindex K X.V (σ * τ)) X.t
    induction X.t using PiTensorProduct.induction_on with
    | smul_tprod c v =>
      simp only [map_smul, PiTensorProduct.reindex_tprod]
      congr 2
    | add x y ihx ihy =>
      rw [map_add, map_add, map_add, ihx, ihy]
      rfl
  refine ⟨⟨fun _ => LinearMap.id, ?_⟩, ⟨fun _ => LinearMap.id, ?_⟩⟩
  · show PiTensorProduct.map (fun _ => LinearMap.id) (TensorObj.permObj (σ * τ) X).t =
      (TensorObj.permObj σ (TensorObj.permObj τ X)).t
    rw [PiTensorProduct.map_id, LinearMap.id_apply, ht]
  · show PiTensorProduct.map (fun _ => LinearMap.id)
        (TensorObj.permObj σ (TensorObj.permObj τ X)).t = (TensorObj.permObj (σ * τ) X).t
    rw [PiTensorProduct.map_id, LinearMap.id_apply, ht]

private lemma θ_le_one {K : Type u} [Field K]
    (φ : AsymptoticSpectrumPoint (TensorQ K 3) (tensorPreorder K)) :
    (mmTensorData K).θ₁ φ ≤ 1 ∧ (mmTensorData K).θ₂ φ ≤ 1 ∧ (mmTensorData K).θ₃ φ ≤ 1 := by
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have h1 : (mmTensorData K).θ₁ φ ≤ 1 := by
    unfold MMData.θ₁
    rw [div_le_one hlog2]
    have hle := (mmTensorData K).phi_le_mul φ 2 1 1
    have hpos := (mmTensorData K).phi_pos φ (n := 2) (m := 1) (p := 1) (by norm_num) (by norm_num) (by norm_num)
    exact Real.log_le_log hpos (by simpa using hle)
  have h2 : (mmTensorData K).θ₂ φ ≤ 1 := by
    unfold MMData.θ₂
    rw [div_le_one hlog2]
    have hle := (mmTensorData K).phi_le_mul φ 1 2 1
    have hpos := (mmTensorData K).phi_pos φ (n := 1) (m := 2) (p := 1) (by norm_num) (by norm_num) (by norm_num)
    exact Real.log_le_log hpos (by simpa using hle)
  have h3 : (mmTensorData K).θ₃ φ ≤ 1 := by
    unfold MMData.θ₃
    rw [div_le_one hlog2]
    have hle := (mmTensorData K).phi_le_mul φ 1 1 2
    have hpos := (mmTensorData K).phi_pos φ (n := 1) (m := 1) (p := 2) (by norm_num) (by norm_num) (by norm_num)
    exact Real.log_le_log hpos (by simpa using hle)
  exact ⟨h1, h2, h3⟩

private lemma θ_triangle {K : Type u} [Field K]
    (φ : AsymptoticSpectrumPoint (TensorQ K 3) (tensorPreorder K)) :
    (mmTensorData K).θ₁ φ ≤ (mmTensorData K).θ₂ φ + (mmTensorData K).θ₃ φ ∧
    (mmTensorData K).θ₂ φ ≤ (mmTensorData K).θ₁ φ + (mmTensorData K).θ₃ φ ∧
    (mmTensorData K).θ₃ φ ≤ (mmTensorData K).θ₁ φ + (mmTensorData K).θ₂ φ := by
  have hbase : ∀ ψ : AsymptoticSpectrumPoint (TensorQ K 3) (tensorPreorder K),
      (mmTensorData K).θ₁ ψ ≤ (mmTensorData K).θ₂ ψ + (mmTensorData K).θ₃ ψ := by
    intro ψ
    have hle : ψ ((mmTensorData K).MMel 2 1 1) ≤ ψ ((mmTensorData K).MMel 1 2 2) :=
      ψ.monotone' (restrict_MM_triangle (K := K) 2)
    have he1 := (mmTensorData K).MM_eval ψ (n := 2) (m := 1) (p := 1) (by norm_num) (by norm_num) (by norm_num)
    have he2 := (mmTensorData K).MM_eval ψ (n := 1) (m := 2) (p := 2) (by norm_num) (by norm_num) (by norm_num)
    simp only [Nat.cast_one, Real.one_rpow, mul_one, one_mul, Nat.cast_ofNat] at he1 he2
    rw [he1, he2, ← Real.rpow_add (by norm_num : (0 : ℝ) < 2)] at hle
    exact (Real.rpow_le_rpow_left_iff (by norm_num : (1 : ℝ) < 2)).mp hle
  have h1 := hbase φ
  have h2 := hbase (permPoint φ cyclicPerm)
  have h3 := hbase (permPoint (permPoint φ cyclicPerm) cyclicPerm)
  obtain ⟨c1, c2, c3⟩ := theta_permPoint_cyclic φ
  obtain ⟨d1, d2, d3⟩ := theta_permPoint_cyclic (permPoint φ cyclicPerm)
  rw [c1, c2, c3] at h2
  rw [d1, d2, d3, c1, c2, c3] at h3
  exact ⟨h1, by linarith, by linarith⟩

/-- Elementary log bound: for `0 < A, B`, `(B - A) / B ≤ Real.log (B / A)`. -/
private lemma div_sub_le_log_div {A B : ℝ} (hA : 0 < A) (hB : 0 < B) :
    (B - A) / B ≤ Real.log (B / A) := by
  have h1 := Real.add_one_le_exp (-((B - A) / B))
  have hpos : 0 < A / B := div_pos hA hB
  have heq : -((B - A) / B) + 1 = A / B := by field_simp [ne_of_gt hB]; ring
  rw [heq] at h1
  have h2 := Real.log_le_log hpos h1
  rw [Real.log_exp, Real.log_div (ne_of_gt hA) (ne_of_gt hB)] at h2
  rw [Real.log_div (ne_of_gt hB) (ne_of_gt hA)]
  linarith

/-- Rademacher-free 2-step secant telescoping bound for any spectral point `ψ` with `θ₁ ψ > 0`
and `θ₃ ψ > 0`, and any positive weights `u0, u1 > 0`:
`1 ≥ θ₁ ψ * u0 / (u0 + β(ψ') * u1) + θ₃ ψ * u1 / (u1 + β(ψ) * u0)`
where `ψ' = permPoint ψ (Equiv.swap 1 0)`. -/
private lemma euler_step {K : Type u} [Field K] [Infinite K]
    (ψ : AsymptoticSpectrumPoint (TensorQ K 3) (tensorPreorder K))
    (hθ₁ : 0 < (mmTensorData K).θ₁ ψ) (hθ₃ : 0 < (mmTensorData K).θ₃ ψ)
    {u0 u1 : ℝ} (hu0 : 0 < u0) (hu1 : 0 < u1) :
    (mmTensorData K).θ₁ ψ * u0 / (u0 + polyIntercept (permPoint ψ (Equiv.swap 1 0)) * u1) +
    (mmTensorData K).θ₃ ψ * u1 / (u1 + polyIntercept ψ * u0) ≤ 1 := by
  set ψ' := permPoint ψ (Equiv.swap (1 : Fin 3) 0)
  have hθ₃' : (mmTensorData K).θ₃ ψ' = (mmTensorData K).θ₁ ψ := θ₃_permPoint_swap10 ψ
  have hθ₃'_pos : 0 < (mmTensorData K).θ₃ ψ' := hθ₃'.symm ▸ hθ₁
  obtain ⟨hpos, hhom, hsym, _, hσ_pos, _, hβ_nn, _, hupper, hsec⟩ :=
    poly_profile_concavity_and_tripling ψ hθ₃
  obtain ⟨hpos', hhom', _, hcont', hσ'_pos, _, hβ'_nn, _, hupper', hsec'⟩ :=
    poly_profile_concavity_and_tripling ψ' hθ₃'_pos
  set d₁ : ℝ := (mmTensorData K).θ₁ ψ
  set d₃ : ℝ := (mmTensorData K).θ₃ ψ
  have hd₃_eq : (mmTensorData K).θ₃ ψ = d₃ := rfl
  have hbound_h : ∀ h : ℝ, 0 < h →
      d₁ * (u0 / u1) * polySlope ψ' / polyF ψ' ((1 + h) * (u0 / u1)) +
      d₃ * (u1 / ((1 + h) * u0)) * polySlope ψ / polyF ψ (u1 / u0) ≤
      Real.log (1 + h) / h := by
    intro h hh
    have h1h : 0 < 1 + h := by linarith
    have hP0_pos : 0 < polyProfileVal ψ u0 u1 := hpos u0 u1 hu0 hu1
    -- Step 1: `(u0, u1) → ((1+h)*u0, u1)` via `ψ'`
    have hstep1 :
        d₁ * (h * (u0 / u1) * polySlope ψ') / polyF ψ' ((1 + h) * (u0 / u1)) ≤
        Real.log (polyProfileVal ψ ((1 + h) * u0) u1) - Real.log (polyProfileVal ψ u0 u1) := by
      have hA_eq : polyProfileVal ψ u0 u1 = u1 * polyProfileVal ψ' 1 (u0 / u1) := by
        rw [← hsym u1 u0 hu1 hu0]
        have := hhom' u1 1 (u0 / u1) hu1 zero_lt_one (div_pos hu0 hu1)
        rw [mul_one, mul_div_cancel₀ _ (ne_of_gt hu1)] at this
        exact this
      have hB_eq : polyProfileVal ψ ((1 + h) * u0) u1 =
          u1 * polyProfileVal ψ' 1 ((1 + h) * (u0 / u1)) := by
        rw [← hsym u1 ((1 + h) * u0) hu1 (mul_pos h1h hu0)]
        have := hhom' u1 1 ((1 + h) * (u0 / u1)) hu1 zero_lt_one (mul_pos h1h (div_pos hu0 hu1))
        have hmul : u1 * ((1 + h) * (u0 / u1)) = (1 + h) * u0 := by
          field_simp [ne_of_gt hu1]
        rw [mul_one, hmul] at this
        exact this
      have hA'_pos : 0 < polyProfileVal ψ' 1 (u0 / u1) :=
        hpos' 1 (u0 / u1) zero_lt_one (div_pos hu0 hu1)
      have hB'_pos : 0 < polyProfileVal ψ' 1 ((1 + h) * (u0 / u1)) :=
        hpos' 1 ((1 + h) * (u0 / u1)) zero_lt_one (mul_pos h1h (div_pos hu0 hu1))
      have hFA_pos : 0 < polyF ψ' (u0 / u1) := Real.rpow_pos_of_pos hA'_pos _
      have hFB_pos : 0 < polyF ψ' ((1 + h) * (u0 / u1)) := Real.rpow_pos_of_pos hB'_pos _
      have hlog_eq : Real.log (polyProfileVal ψ ((1 + h) * u0) u1) - Real.log (polyProfileVal ψ u0 u1) =
          d₁ * Real.log (polyF ψ' ((1 + h) * (u0 / u1)) / polyF ψ' (u0 / u1)) := by
        rw [hB_eq, hA_eq, Real.log_mul (ne_of_gt hu1) (ne_of_gt hB'_pos),
          Real.log_mul (ne_of_gt hu1) (ne_of_gt hA'_pos)]
        rw [Real.log_div (ne_of_gt hFB_pos) (ne_of_gt hFA_pos)]
        unfold polyF
        rw [Real.log_rpow hB'_pos, Real.log_rpow hA'_pos, hθ₃']
        have hd₁_ne : d₁ ≠ 0 := ne_of_gt hθ₁
        field_simp [hd₁_ne]
        ring
      rw [hlog_eq]
      have hsec1 := hsec' (u0 / u1) h (div_pos hu0 hu1) hh
      have hlog1 := div_sub_le_log_div hFA_pos hFB_pos
      have hdiv1 : h * (u0 / u1) * polySlope ψ' / polyF ψ' ((1 + h) * (u0 / u1)) ≤
          (polyF ψ' ((1 + h) * (u0 / u1)) - polyF ψ' (u0 / u1)) / polyF ψ' ((1 + h) * (u0 / u1)) :=
        div_le_div_of_nonneg_right hsec1 (le_of_lt hFB_pos)
      calc d₁ * (h * (u0 / u1) * polySlope ψ') / polyF ψ' ((1 + h) * (u0 / u1))
          = d₁ * (h * (u0 / u1) * polySlope ψ' / polyF ψ' ((1 + h) * (u0 / u1))) := by ring
        _ ≤ d₁ * Real.log (polyF ψ' ((1 + h) * (u0 / u1)) / polyF ψ' (u0 / u1)) :=
            mul_le_mul_of_nonneg_left (hdiv1.trans hlog1) (le_of_lt hθ₁)
    -- Step 2: `((1+h)*u0, u1) → ((1+h)*u0, (1+h)*u1)` via `ψ`
    have hstep2 :
        d₃ * (h * (u1 / ((1 + h) * u0)) * polySlope ψ) / polyF ψ (u1 / u0) ≤
        Real.log (polyProfileVal ψ ((1 + h) * u0) ((1 + h) * u1)) -
          Real.log (polyProfileVal ψ ((1 + h) * u0) u1) := by
      set t₀ : ℝ := u1 / ((1 + h) * u0)
      have ht₀_pos : 0 < t₀ := div_pos hu1 (mul_pos h1h hu0)
      have ht₁_eq : (1 + h) * t₀ = u1 / u0 := by
        simp only [t₀]; field_simp [ne_of_gt h1h, ne_of_gt hu0]
      have hA_eq : polyProfileVal ψ ((1 + h) * u0) u1 =
          ((1 + h) * u0) * polyProfileVal ψ 1 t₀ := by
        have := hhom ((1 + h) * u0) 1 t₀ (mul_pos h1h hu0) zero_lt_one ht₀_pos
        have hmul : (1 + h) * u0 * t₀ = u1 := by
          simp only [t₀]; field_simp [ne_of_gt h1h, ne_of_gt hu0]
        rw [mul_one, hmul] at this
        exact this
      have hB_eq : polyProfileVal ψ ((1 + h) * u0) ((1 + h) * u1) =
          ((1 + h) * u0) * polyProfileVal ψ 1 (u1 / u0) := by
        have := hhom ((1 + h) * u0) 1 (u1 / u0) (mul_pos h1h hu0) zero_lt_one (div_pos hu1 hu0)
        have hmul : (1 + h) * u0 * (u1 / u0) = (1 + h) * u1 := by
          field_simp [ne_of_gt hu0]
        rw [mul_one, hmul] at this
        exact this
      have hA0_pos : 0 < polyProfileVal ψ 1 t₀ := hpos 1 t₀ zero_lt_one ht₀_pos
      have hB0_pos : 0 < polyProfileVal ψ 1 (u1 / u0) := hpos 1 (u1 / u0) zero_lt_one (div_pos hu1 hu0)
      have hFA_pos : 0 < polyF ψ t₀ := Real.rpow_pos_of_pos hA0_pos _
      have hFB_pos : 0 < polyF ψ (u1 / u0) := Real.rpow_pos_of_pos hB0_pos _
      have hlog_eq : Real.log (polyProfileVal ψ ((1 + h) * u0) ((1 + h) * u1)) -
            Real.log (polyProfileVal ψ ((1 + h) * u0) u1) =
          d₃ * Real.log (polyF ψ (u1 / u0) / polyF ψ t₀) := by
        have h1hu0_ne : (1 + h) * u0 ≠ 0 := ne_of_gt (mul_pos h1h hu0)
        rw [hB_eq, hA_eq, Real.log_mul h1hu0_ne (ne_of_gt hB0_pos),
          Real.log_mul h1hu0_ne (ne_of_gt hA0_pos)]
        rw [Real.log_div (ne_of_gt hFB_pos) (ne_of_gt hFA_pos)]
        unfold polyF
        rw [Real.log_rpow hB0_pos, Real.log_rpow hA0_pos, hd₃_eq]
        have hd₃_ne : d₃ ≠ 0 := ne_of_gt hθ₃
        field_simp [hd₃_ne]
        ring
      rw [hlog_eq]
      have hsec2 := hsec t₀ h ht₀_pos hh
      rw [ht₁_eq] at hsec2
      have hlog2 := div_sub_le_log_div hFA_pos hFB_pos
      have hdiv2 : h * t₀ * polySlope ψ / polyF ψ (u1 / u0) ≤
          (polyF ψ (u1 / u0) - polyF ψ t₀) / polyF ψ (u1 / u0) :=
        div_le_div_of_nonneg_right hsec2 (le_of_lt hFB_pos)
      calc d₃ * (h * t₀ * polySlope ψ) / polyF ψ (u1 / u0)
          = d₃ * (h * t₀ * polySlope ψ / polyF ψ (u1 / u0)) := by ring
        _ ≤ d₃ * Real.log (polyF ψ (u1 / u0) / polyF ψ t₀) :=
            mul_le_mul_of_nonneg_left (hdiv2.trans hlog2) (le_of_lt hθ₃)
    -- Sum steps 1 and 2, divide by `h > 0`
    have htotal : Real.log (polyProfileVal ψ ((1 + h) * u0) ((1 + h) * u1)) -
          Real.log (polyProfileVal ψ u0 u1) = Real.log (1 + h) := by
      rw [hhom (1 + h) u0 u1 h1h hu0 hu1, Real.log_mul (ne_of_gt h1h) (ne_of_gt hP0_pos)]
      ring
    have hsum : d₁ * (h * (u0 / u1) * polySlope ψ') / polyF ψ' ((1 + h) * (u0 / u1)) +
        d₃ * (h * (u1 / ((1 + h) * u0)) * polySlope ψ) / polyF ψ (u1 / u0) ≤
        Real.log (1 + h) := by
      linarith
    have hdiv := div_le_div_of_nonneg_right hsum (le_of_lt hh)
    have hlhs :
        (d₁ * (h * (u0 / u1) * polySlope ψ') / polyF ψ' ((1 + h) * (u0 / u1)) +
         d₃ * (h * (u1 / ((1 + h) * u0)) * polySlope ψ) / polyF ψ (u1 / u0)) / h =
        d₁ * (u0 / u1) * polySlope ψ' / polyF ψ' ((1 + h) * (u0 / u1)) +
        d₃ * (u1 / ((1 + h) * u0)) * polySlope ψ / polyF ψ (u1 / u0) := by
      have hh_ne : h ≠ 0 := ne_of_gt hh
      field_simp [hh_ne]
    rwa [hlhs] at hdiv
  -- Send `h ↓ 0`!
  have hlim_rhs : Tendsto (fun h : ℝ => Real.log (1 + h) / h) (𝓝[>] 0) (𝓝 1) := by
    have hderiv : HasDerivAt (fun h : ℝ => Real.log (1 + h)) 1 0 := by
      have h1 : HasDerivAt (fun h : ℝ => 1 + h) 1 0 := (hasDerivAt_id 0).const_add 1
      simpa using h1.log (by norm_num : (1 : ℝ) + 0 ≠ 0)
    have hs := hderiv.tendsto_slope_zero_right
    simpa [slope_def_field, Real.log_one, div_eq_inv_mul] using hs
  have hF0'_pos : 0 < polyF ψ' (u0 / u1) :=
    Real.rpow_pos_of_pos (hpos' 1 (u0 / u1) zero_lt_one (div_pos hu0 hu1)) _
  have hF0_pos : 0 < polyF ψ (u1 / u0) :=
    Real.rpow_pos_of_pos (hpos 1 (u1 / u0) zero_lt_one (div_pos hu1 hu0)) _
  have hlim_lhs : Tendsto (fun h : ℝ =>
      d₁ * (u0 / u1) * polySlope ψ' / polyF ψ' ((1 + h) * (u0 / u1)) +
      d₃ * (u1 / ((1 + h) * u0)) * polySlope ψ / polyF ψ (u1 / u0)) (𝓝[>] 0)
      (𝓝 (d₁ * (u0 / u1) * polySlope ψ' / polyF ψ' (u0 / u1) +
          d₃ * (u1 / u0) * polySlope ψ / polyF ψ (u1 / u0))) := by
    have ht1 : Tendsto (fun h : ℝ => (1 + h) * (u0 / u1)) (𝓝[>] 0) (𝓝 (u0 / u1)) := by
      have := ((tendsto_const_nhds (x := (1 : ℝ))).add
        (continuous_id.continuousWithinAt (s := Set.Ioi (0 : ℝ)) (x := 0))).mul_const (u0 / u1)
      simpa using this
    have hF_lim : Tendsto (fun h : ℝ => polyF ψ' ((1 + h) * (u0 / u1))) (𝓝[>] 0)
        (𝓝 (polyF ψ' (u0 / u1))) :=
      (hcont'.continuousAt (Ioi_mem_nhds (div_pos hu0 hu1))).tendsto.comp ht1
    have hterm1 : Tendsto (fun h : ℝ =>
        d₁ * (u0 / u1) * polySlope ψ' / polyF ψ' ((1 + h) * (u0 / u1))) (𝓝[>] 0)
        (𝓝 (d₁ * (u0 / u1) * polySlope ψ' / polyF ψ' (u0 / u1))) :=
      tendsto_const_nhds.div hF_lim (ne_of_gt hF0'_pos)
    have ht2 : Tendsto (fun h : ℝ => (1 + h) * u0) (𝓝[>] 0) (𝓝 u0) := by
      have := ((tendsto_const_nhds (x := (1 : ℝ))).add
        (continuous_id.continuousWithinAt (s := Set.Ioi (0 : ℝ)) (x := 0))).mul_const u0
      simpa using this
    have hterm2 : Tendsto (fun h : ℝ =>
        d₃ * (u1 / ((1 + h) * u0)) * polySlope ψ / polyF ψ (u1 / u0)) (𝓝[>] 0)
        (𝓝 (d₃ * (u1 / u0) * polySlope ψ / polyF ψ (u1 / u0))) :=
      ((tendsto_const_nhds.mul (tendsto_const_nhds.div ht2 (ne_of_gt hu0))).mul
        tendsto_const_nhds).div_const _
    exact hterm1.add hterm2
  have hlim_le :
      d₁ * (u0 / u1) * polySlope ψ' / polyF ψ' (u0 / u1) +
      d₃ * (u1 / u0) * polySlope ψ / polyF ψ (u1 / u0) ≤ 1 := by
    refine le_of_tendsto_of_tendsto hlim_lhs hlim_rhs ?_
    filter_upwards [self_mem_nhdsWithin] with h hh
    exact hbound_h h hh
  -- Substitute upper envelopes and cancel `polySlope`!
  have hup1 : d₁ * u0 / (u0 + polyIntercept ψ' * u1) ≤
      d₁ * (u0 / u1) * polySlope ψ' / polyF ψ' (u0 / u1) := by
    have heq : d₁ * u0 / (u0 + polyIntercept ψ' * u1) =
        d₁ * (u0 / u1) * polySlope ψ' / (polySlope ψ' * (u0 / u1 + polyIntercept ψ')) := by
      have h1 : u0 + polyIntercept ψ' * u1 ≠ 0 := by positivity
      have h2 : u0 / u1 + polyIntercept ψ' ≠ 0 := by positivity
      field_simp [ne_of_gt hσ'_pos, ne_of_gt hu1, h1, h2]
    rw [heq]
    exact div_le_div_of_nonneg_left (by positivity) hF0'_pos (hupper' (u0 / u1) (div_pos hu0 hu1))
  have hup2 : d₃ * u1 / (u1 + polyIntercept ψ * u0) ≤
      d₃ * (u1 / u0) * polySlope ψ / polyF ψ (u1 / u0) := by
    have heq : d₃ * u1 / (u1 + polyIntercept ψ * u0) =
        d₃ * (u1 / u0) * polySlope ψ / (polySlope ψ * (u1 / u0 + polyIntercept ψ)) := by
      have h1 : u1 + polyIntercept ψ * u0 ≠ 0 := by positivity
      have h2 : u1 / u0 + polyIntercept ψ ≠ 0 := by positivity
      field_simp [ne_of_gt hσ_pos, ne_of_gt hu0, h1, h2]
    rw [heq]
    exact div_le_div_of_nonneg_left (by positivity) hF0_pos (hupper (u1 / u0) (div_pos hu1 hu0))
  linarith

/-- Elementary algebraic inequality: for `1 + r > 0`, `1 - r ≤ 1 / (1 + r)`. -/
private lemma one_sub_le_inv_one_add {r : ℝ} (hr : 0 < 1 + r) :
    1 - r ≤ 1 / (1 + r) := by
  rw [le_div_iff₀ hr]
  nlinarith [sq_nonneg r]

private lemma cs_three_inv {a0 a1 a2 : ℝ} (ha0 : 0 < a0) (ha1 : 0 < a1) (ha2 : 0 < a2) :
    9 ≤ (a0 + a1 + a2) * (a0⁻¹ + a1⁻¹ + a2⁻¹) := by
  have hxy : ∀ {x y : ℝ}, 0 < x → 0 < y → 2 ≤ x / y + y / x := by
    intro x y hx hy
    have hsq : 0 ≤ (x - y) ^ 2 := sq_nonneg _
    have : (x / y + y / x - 2) * (x * y) = (x - y) ^ 2 := by
      field_simp [ne_of_gt hx, ne_of_gt hy]; ring
    nlinarith [mul_pos hx hy]
  have h01 := hxy ha0 ha1
  have h02 := hxy ha0 ha2
  have h12 := hxy ha1 ha2
  have hexp : (a0 + a1 + a2) * (a0⁻¹ + a1⁻¹ + a2⁻¹) =
      3 + (a0 / a1 + a1 / a0) + (a0 / a2 + a2 / a0) + (a1 / a2 + a2 / a1) := by
    field_simp [ne_of_gt ha0, ne_of_gt ha1, ne_of_gt ha2]; ring
  linarith

set_option maxHeartbeats 400000 in
/-- Purely real-algebraic core of the `k = 3` Euler–Cauchy–Schwarz bound:
from the 3 linearized Euler inequalities and pairwise intercept bounds `β_{i,ℓ} + β_{ℓ,i} ≤ 1`,
deduce `2 * (a0 + a1 + a2) ≤ 9 / 4`. -/
private lemma algebraic_k3_bound {a0 a1 a2 β01 β10 β02 β20 β12 β21 : ℝ}
    (ha0 : 0 < a0) (ha1 : 0 < a1) (ha2 : 0 < a2)
    (hβ01 : 0 ≤ β01) (hβ10 : 0 ≤ β10) (hβ02 : 0 ≤ β02)
    (hβ20 : 0 ≤ β20) (hβ12 : 0 ≤ β12) (hβ21 : 0 ≤ β21)
    (hsum12 : β12 + β21 ≤ 1) (hsum20 : β20 + β02 ≤ 1) (hsum01 : β01 + β10 ≤ 1)
    (hE2 : let H := (a0⁻¹ + a1⁻¹ + a2⁻¹)⁻¹
           let u0 := 1 - H / a0; let u1 := 1 - H / a1
           (a0 + a2) * u0 / (u0 + β02 * u1) + (a1 + a2) * u1 / (u1 + β12 * u0) ≤ 1)
    (hE0 : let H := (a0⁻¹ + a1⁻¹ + a2⁻¹)⁻¹
           let u1 := 1 - H / a1; let u2 := 1 - H / a2
           (a0 + a1) * u1 / (u1 + β10 * u2) + (a0 + a2) * u2 / (u2 + β20 * u1) ≤ 1)
    (hE1 : let H := (a0⁻¹ + a1⁻¹ + a2⁻¹)⁻¹
           let u0 := 1 - H / a0; let u2 := 1 - H / a2
           (a1 + a2) * u2 / (u2 + β21 * u0) + (a0 + a1) * u0 / (u0 + β01 * u2) ≤ 1) :
    2 * (a0 + a1 + a2) ≤ 9 / 4 := by
  dsimp only at hE2 hE0 hE1
  set Sinv := a0⁻¹ + a1⁻¹ + a2⁻¹
  have hSinv_pos : 0 < Sinv := by positivity
  set H := Sinv⁻¹
  have hH_pos : 0 < H := inv_pos.mpr hSinv_pos
  set u0 := 1 - H / a0
  set u1 := 1 - H / a1
  set u2 := 1 - H / a2
  have hu_pos : ∀ {x y z : ℝ}, 0 < x → 0 < y → 0 < z → x⁻¹ + y⁻¹ + z⁻¹ = Sinv → 0 < 1 - H / x := by
    intro x y z hx hy hz hs
    have hlt : x⁻¹ < Sinv := by
      have : 0 < y⁻¹ + z⁻¹ := by positivity
      linarith
    have hdiv : H / x < 1 := by
      rw [div_lt_one hx]
      calc H = Sinv⁻¹ := rfl
        _ < (x⁻¹)⁻¹ := inv_strictAnti₀ (inv_pos.mpr hx) hlt
        _ = x := inv_inv x
    linarith
  have hu0 : 0 < u0 := hu_pos ha0 ha1 ha2 rfl
  have hu1 : 0 < u1 := hu_pos ha1 ha0 ha2 (by simp only [Sinv]; ring)
  have hu2 : 0 < u2 := hu_pos ha2 ha0 ha1 (by simp only [Sinv]; ring)
  have hHsum : H / a0 + H / a1 + H / a2 = 1 := by
    have hHS : H * Sinv = 1 := inv_mul_cancel₀ (ne_of_gt hSinv_pos)
    calc H / a0 + H / a1 + H / a2 = H * Sinv := by simp only [Sinv, div_eq_mul_inv]; ring
      _ = 1 := hHS
  have husum : u0 + u1 + u2 = 2 := by simp only [u0, u1, u2]; linarith
  have hlin : ∀ {ai aℓ aj ui uj β : ℝ},
      0 < ai → 0 < aℓ → 0 < aj → 0 < ui → 0 < uj → 0 ≤ β →
      ui = 1 - H / ai → uj = 1 - H / aj → H / ai + H / aℓ + H / aj = 1 →
      (ai + aℓ) * ui - (ai + aℓ) * ui * uj * (β - aℓ / (ai + aℓ)) ≤
        (ai + aℓ) * ui / (ui + β * uj) := by
    intro ai aℓ aj ui uj β hai haℓ haj hui huj hβ hui_eq huj_eq hHs
    have haiℓ : ai + aℓ ≠ 0 := ne_of_gt (by linarith)
    have heq : ui + (aℓ / (ai + aℓ)) * uj = 1 := by
      have huj' : uj = H / ai + H / aℓ := by linarith
      rw [hui_eq, huj']
      field_simp [ne_of_gt hai, ne_of_gt haℓ, haiℓ]
      ring
    set r := (β - aℓ / (ai + aℓ)) * uj
    have h1r : 1 + r = ui + β * uj := by simp only [r]; linarith
    have h1r_pos : 0 < 1 + r := by rw [h1r]; positivity
    have hinv := one_sub_le_inv_one_add h1r_pos
    have hmul := mul_le_mul_of_nonneg_left hinv (show 0 ≤ (ai + aℓ) * ui by positivity)
    rw [h1r, mul_one_div] at hmul
    calc (ai + aℓ) * ui - (ai + aℓ) * ui * uj * (β - aℓ / (ai + aℓ))
        = (ai + aℓ) * ui * (1 - r) := by simp only [r]; ring
      _ ≤ (ai + aℓ) * ui / (ui + β * uj) := hmul
  have hL02 := hlin ha0 ha2 ha1 hu0 hu1 hβ02 rfl rfl (by linarith)
  have hL12 := hlin ha1 ha2 ha0 hu1 hu0 hβ12 rfl rfl (by linarith)
  have hL10 := hlin ha1 ha0 ha2 hu1 hu2 hβ10 rfl rfl (by linarith)
  have hL20 := hlin ha2 ha0 ha1 hu2 hu1 hβ20 rfl rfl (by linarith)
  have hL21 := hlin ha2 ha1 ha0 hu2 hu0 hβ21 rfl rfl (by linarith)
  have hL01 := hlin ha0 ha1 ha2 hu0 hu2 hβ01 rfl rfl (by linarith)
  have hW2 : (a0 + a2) * u0 - (a0 + a2) * u0 * u1 * (β02 - a2 / (a0 + a2)) +
      ((a1 + a2) * u1 - (a1 + a2) * u1 * u0 * (β12 - a2 / (a1 + a2))) ≤ 1 := by linarith
  have hW0 : (a1 + a0) * u1 - (a1 + a0) * u1 * u2 * (β10 - a0 / (a1 + a0)) +
      ((a2 + a0) * u2 - (a2 + a0) * u2 * u1 * (β20 - a0 / (a2 + a0))) ≤ 1 := by
    have hE0' : (a1 + a0) * u1 / (u1 + β10 * u2) + (a2 + a0) * u2 / (u2 + β20 * u1) ≤ 1 := by
      simpa only [add_comm] using hE0
    linarith
  have hW1 : (a2 + a1) * u2 - (a2 + a1) * u2 * u0 * (β21 - a1 / (a2 + a1)) +
      ((a0 + a1) * u0 - (a0 + a1) * u0 * u2 * (β01 - a1 / (a0 + a1))) ≤ 1 := by
    have hE1' : (a2 + a1) * u2 / (u2 + β21 * u0) + (a0 + a1) * u0 / (u0 + β01 * u2) ≤ 1 := by
      simpa only [add_comm] using hE1
    linarith
  have hcomb :
      u2 * ((a0 + a2) * u0 - (a0 + a2) * u0 * u1 * (β02 - a2 / (a0 + a2)) +
            ((a1 + a2) * u1 - (a1 + a2) * u1 * u0 * (β12 - a2 / (a1 + a2)))) +
      u0 * ((a1 + a0) * u1 - (a1 + a0) * u1 * u2 * (β10 - a0 / (a1 + a0)) +
            ((a2 + a0) * u2 - (a2 + a0) * u2 * u1 * (β20 - a0 / (a2 + a0)))) +
      u1 * ((a2 + a1) * u2 - (a2 + a1) * u2 * u0 * (β21 - a1 / (a2 + a1)) +
            ((a0 + a1) * u0 - (a0 + a1) * u0 * u2 * (β01 - a1 / (a0 + a1)))) ≤ 2 := by
    have m2 := mul_le_mul_of_nonneg_left hW2 (le_of_lt hu2)
    have m0 := mul_le_mul_of_nonneg_left hW0 (le_of_lt hu0)
    have m1 := mul_le_mul_of_nonneg_left hW1 (le_of_lt hu1)
    linarith
  -- Compute `(ai + aℓ) * ui + (aj + aℓ) * uj = a0 + a1 + a2 - H` once via a symmetric helper!
  have hD_row : ∀ {x y z : ℝ}, 0 < x → 0 < y → 0 < z →
      H / x + H / y + H / z = 1 →
      (x + z) * (1 - H / x) + (y + z) * (1 - H / y) = x + y + z - H := by
    intro x y z hx hy hz hHs
    have h1 : (x + z) * (1 - H / x) + (y + z) * (1 - H / y) =
        x + y + 2 * z - H * (2 + z / x + z / y) := by
      field_simp [ne_of_gt hx, ne_of_gt hy]; ring
    have h2 : H * (z / x + z / y + 1) = z := by
      field_simp [ne_of_gt hx, ne_of_gt hy, ne_of_gt hz] at hHs ⊢
      linarith
    linarith
  have hr2 : (a0 + a2) * u0 + (a1 + a2) * u1 = a0 + a1 + a2 - H :=
    hD_row ha0 ha1 ha2 hHsum
  have hr0 : (a1 + a0) * u1 + (a2 + a0) * u2 = a0 + a1 + a2 - H := by
    have := hD_row ha1 ha2 ha0 (by linarith)
    linarith
  have hr1 : (a2 + a1) * u2 + (a0 + a1) * u0 = a0 + a1 + a2 - H := by
    have := hD_row ha2 ha0 ha1 (by linarith)
    linarith
  have hpair_pos1 : 0 ≤ u0 * u1 * u2 * (a0 + a2) * (1 - β02 - β20) := by
    have : 0 ≤ 1 - β02 - β20 := by linarith
    positivity
  have hpair_pos2 : 0 ≤ u0 * u1 * u2 * (a0 + a1) * (1 - β01 - β10) := by
    have : 0 ≤ 1 - β01 - β10 := by linarith
    positivity
  have hpair_pos3 : 0 ≤ u0 * u1 * u2 * (a1 + a2) * (1 - β12 - β21) := by
    have : 0 ≤ 1 - β12 - β21 := by linarith
    positivity
  have ha02 : a2 / (a0 + a2) + a0 / (a2 + a0) = 1 := by
    have hne : a0 + a2 ≠ 0 := ne_of_gt (by linarith)
    field_simp [hne, show a2 + a0 ≠ 0 by linarith]; ring
  have ha01 : a0 / (a1 + a0) + a1 / (a0 + a1) = 1 := by
    have hne : a0 + a1 ≠ 0 := ne_of_gt (by linarith)
    field_simp [hne, show a1 + a0 ≠ 0 by linarith]; ring
  have ha12 : a2 / (a1 + a2) + a1 / (a2 + a1) = 1 := by
    have hne : a1 + a2 ≠ 0 := ne_of_gt (by linarith)
    field_simp [hne, show a2 + a1 ≠ 0 by linarith]; ring
  have hDstar_le1 : a0 + a1 + a2 - H ≤ 1 := by
    have hlhs_eq :
        u2 * ((a0 + a2) * u0 - (a0 + a2) * u0 * u1 * (β02 - a2 / (a0 + a2)) +
              ((a1 + a2) * u1 - (a1 + a2) * u1 * u0 * (β12 - a2 / (a1 + a2)))) +
        u0 * ((a1 + a0) * u1 - (a1 + a0) * u1 * u2 * (β10 - a0 / (a1 + a0)) +
              ((a2 + a0) * u2 - (a2 + a0) * u2 * u1 * (β20 - a0 / (a2 + a0)))) +
        u1 * ((a2 + a1) * u2 - (a2 + a1) * u2 * u0 * (β21 - a1 / (a2 + a1)) +
              ((a0 + a1) * u0 - (a0 + a1) * u0 * u2 * (β01 - a1 / (a0 + a1)))) =
        (u2 + u0 + u1) * (a0 + a1 + a2 - H) +
        u0 * u1 * u2 * (a0 + a2) * (1 - β02 - β20) +
        u0 * u1 * u2 * (a0 + a1) * (1 - β01 - β10) +
        u0 * u1 * u2 * (a1 + a2) * (1 - β12 - β21) := by
      have hlin_part :
          u2 * ((a0 + a2) * u0 + (a1 + a2) * u1) +
          u0 * ((a1 + a0) * u1 + (a2 + a0) * u2) +
          u1 * ((a2 + a1) * u2 + (a0 + a1) * u0) =
          (u2 + u0 + u1) * (a0 + a1 + a2 - H) := by
        rw [hr2, hr0, hr1]; ring
      have hc1 : (a0 + a2) * (β02 - a2 / (a0 + a2)) + (a2 + a0) * (β20 - a0 / (a2 + a0)) =
          -((a0 + a2) * (1 - β02 - β20)) := by
        have : (a0 + a2) * (β02 - a2 / (a0 + a2)) + (a2 + a0) * (β20 - a0 / (a2 + a0)) =
            (a0 + a2) * (β02 + β20 - (a2 / (a0 + a2) + a0 / (a2 + a0))) := by ring
        rw [this, ha02]; ring
      have hc2 : (a1 + a0) * (β10 - a0 / (a1 + a0)) + (a0 + a1) * (β01 - a1 / (a0 + a1)) =
          -((a0 + a1) * (1 - β01 - β10)) := by
        have : (a1 + a0) * (β10 - a0 / (a1 + a0)) + (a0 + a1) * (β01 - a1 / (a0 + a1)) =
            (a0 + a1) * (β10 + β01 - (a0 / (a1 + a0) + a1 / (a0 + a1))) := by ring
        rw [this, ha01]; ring
      have hc3 : (a1 + a2) * (β12 - a2 / (a1 + a2)) + (a2 + a1) * (β21 - a1 / (a2 + a1)) =
          -((a1 + a2) * (1 - β12 - β21)) := by
        have : (a1 + a2) * (β12 - a2 / (a1 + a2)) + (a2 + a1) * (β21 - a1 / (a2 + a1)) =
            (a1 + a2) * (β12 + β21 - (a2 / (a1 + a2) + a1 / (a2 + a1))) := by ring
        rw [this, ha12]; ring
      calc _ = (u2 * ((a0 + a2) * u0 + (a1 + a2) * u1) +
                u0 * ((a1 + a0) * u1 + (a2 + a0) * u2) +
                u1 * ((a2 + a1) * u2 + (a0 + a1) * u0)) -
               u0 * u1 * u2 * ((a0 + a2) * (β02 - a2 / (a0 + a2)) + (a2 + a0) * (β20 - a0 / (a2 + a0))) -
               u0 * u1 * u2 * ((a1 + a0) * (β10 - a0 / (a1 + a0)) + (a0 + a1) * (β01 - a1 / (a0 + a1))) -
               u0 * u1 * u2 * ((a1 + a2) * (β12 - a2 / (a1 + a2)) + (a2 + a1) * (β21 - a1 / (a2 + a1))) := by ring
        _ = _ := by rw [hlin_part, hc1, hc2, hc3]; ring
    rw [hlhs_eq, show u2 + u0 + u1 = 2 by linarith] at hcomb
    linarith
  -- Cauchy–Schwarz: `(a0 + a1 + a2) * Sinv ≥ 9`, so `H ≤ (a0 + a1 + a2) / 9`.
  have hCS : 9 ≤ (a0 + a1 + a2) * Sinv := cs_three_inv ha0 ha1 ha2
  have hH_le : H ≤ (a0 + a1 + a2) / 9 := by
    rw [le_div_iff₀ (by norm_num : (0 : ℝ) < 9)]
    have := mul_le_mul_of_nonneg_left hCS (le_of_lt hH_pos)
    have hHS : H * Sinv = 1 := inv_mul_cancel₀ (ne_of_gt hSinv_pos)
    calc H * 9 = 9 * H := by ring
      _ ≤ (a0 + a1 + a2) * (H * Sinv) := by linarith
      _ = a0 + a1 + a2 := by rw [hHS, mul_one]
  linarith

end SimpleOmega94.K3Telescoping

open SimpleOmega94.K3Telescoping in
theorem solution (K : Type u) [Field K] [Infinite K]
    (φ : MME.AsymptoticSpectrumPoint (MME.TensorQ K 3) (MME.tensorPreorder K)) :
    (MME.mmTensorData K).θ₁ φ + (MME.mmTensorData K).θ₂ φ + (MME.mmTensorData K).θ₃ φ ≤ 9 / 4 := by
  set t1 := (MME.mmTensorData K).θ₁ φ
  set t2 := (MME.mmTensorData K).θ₂ φ
  set t3 := (MME.mmTensorData K).θ₃ φ
  obtain ⟨ht1_le1, ht2_le1, ht3_le1⟩ := θ_le_one φ
  obtain ⟨htri1, htri2, htri3⟩ := θ_triangle φ
  change t1 ≤ 1 at ht1_le1
  change t2 ≤ 1 at ht2_le1
  change t3 ≤ 1 at ht3_le1
  change t1 ≤ t2 + t3 at htri1
  change t2 ≤ t1 + t3 at htri2
  change t3 ≤ t1 + t2 at htri3
  set a0 := (t1 + t2 - t3) / 2
  set a1 := (t2 + t3 - t1) / 2
  set a2 := (t1 + t3 - t2) / 2
  have ha0_nn : 0 ≤ a0 := by simp only [a0]; linarith
  have ha1_nn : 0 ≤ a1 := by simp only [a1]; linarith
  have ha2_nn : 0 ≤ a2 := by simp only [a2]; linarith
  have ht1_eq : t1 = a0 + a2 := by simp only [a0, a2]; ring
  have ht2_eq : t2 = a0 + a1 := by simp only [a0, a1]; ring
  have ht3_eq : t3 = a1 + a2 := by simp only [a1, a2]; ring
  have hsum_t : t1 + t2 + t3 = 2 * (a0 + a1 + a2) := by linarith
  by_cases hpos_arms : 0 < a0 ∧ 0 < a1 ∧ 0 < a2
  · rcases hpos_arms with ⟨ha0, ha1, ha2⟩
    have ht1_pos : 0 < t1 := by linarith
    have ht2_pos : 0 < t2 := by linarith
    have ht3_pos : 0 < t3 := by linarith
    set Sinv := a0⁻¹ + a1⁻¹ + a2⁻¹
    have hSinv_pos : 0 < Sinv := by positivity
    set H := Sinv⁻¹
    set u0 := 1 - H / a0
    set u1 := 1 - H / a1
    set u2 := 1 - H / a2
    have hu_pos : ∀ {x y z : ℝ}, 0 < x → 0 < y → 0 < z → x⁻¹ + y⁻¹ + z⁻¹ = Sinv → 0 < 1 - H / x := by
      intro x y z hx hy hz hs
      have hlt : x⁻¹ < Sinv := by
        have : 0 < y⁻¹ + z⁻¹ := by positivity
        linarith
      have hdiv : H / x < 1 := by
        rw [div_lt_one hx]
        calc H = Sinv⁻¹ := rfl
          _ < (x⁻¹)⁻¹ := inv_strictAnti₀ (inv_pos.mpr hx) hlt
          _ = x := inv_inv x
      linarith
    have hu0 : 0 < u0 := hu_pos ha0 ha1 ha2 rfl
    have hu1 : 0 < u1 := hu_pos ha1 ha0 ha2 (by simp only [Sinv]; ring)
    have hu2 : 0 < u2 := hu_pos ha2 ha0 ha1 (by simp only [Sinv]; ring)
    set ψ2 := φ
    set ψ0 := permPoint φ MME.cyclicPerm
    set ψ1 := permPoint ψ0 MME.cyclicPerm
    obtain ⟨c1, c2, c3⟩ := theta_permPoint_cyclic φ
    obtain ⟨d1, d2, d3⟩ := theta_permPoint_cyclic ψ0
    have hψ0_t1 : (MME.mmTensorData K).θ₁ ψ0 = t2 := c1
    have hψ0_t3 : (MME.mmTensorData K).θ₃ ψ0 = t1 := c3
    have hψ1_t1 : (MME.mmTensorData K).θ₁ ψ1 = t3 := d1.trans c2
    have hψ1_t3 : (MME.mmTensorData K).θ₃ ψ1 = t2 := d3.trans c1
    -- Extract the intercept properties cleanly via `obtain`.
    obtain ⟨_, _, _, _, _, _, hβ12_nn, hβ12_sum, _, _⟩ :=
      poly_profile_concavity_and_tripling ψ2 ht3_pos
    obtain ⟨_, _, _, _, _, _, hβ20_nn, hβ20_sum, _, _⟩ :=
      poly_profile_concavity_and_tripling ψ0 (hψ0_t3.symm ▸ ht1_pos)
    obtain ⟨_, _, _, _, _, _, hβ01_nn, hβ01_sum, _, _⟩ :=
      poly_profile_concavity_and_tripling ψ1 (hψ1_t3.symm ▸ ht2_pos)
    have ht02_pos : 0 < (MME.mmTensorData K).θ₃ (permPoint ψ2 (Equiv.swap 1 0)) := by
      rw [θ₃_permPoint_swap10]; exact ht1_pos
    have ht10_pos : 0 < (MME.mmTensorData K).θ₃ (permPoint ψ0 (Equiv.swap 1 0)) := by
      rw [θ₃_permPoint_swap10, hψ0_t1]; exact ht2_pos
    have ht21_pos : 0 < (MME.mmTensorData K).θ₃ (permPoint ψ1 (Equiv.swap 1 0)) := by
      rw [θ₃_permPoint_swap10, hψ1_t1]; exact ht3_pos
    obtain ⟨_, _, _, _, _, _, hβ02_nn, _, _, _⟩ := poly_profile_concavity_and_tripling _ ht02_pos
    obtain ⟨_, _, _, _, _, _, hβ10_nn, _, _, _⟩ := poly_profile_concavity_and_tripling _ ht10_pos
    obtain ⟨_, _, _, _, _, _, hβ21_nn, _, _, _⟩ := poly_profile_concavity_and_tripling _ ht21_pos
    have hp12 : permPoint ψ2 (Equiv.swap (1 : Fin 3) 2) = permPoint ψ1 (Equiv.swap 1 0) := by
      simp only [ψ1, ψ0, ψ2, permPoint_comp]; congr 1; decide
    have hp20 : permPoint ψ0 (Equiv.swap (1 : Fin 3) 2) = permPoint ψ2 (Equiv.swap 1 0) := by
      simp only [ψ0, ψ2, permPoint_comp]; congr 1; decide
    have hp01 : permPoint ψ1 (Equiv.swap (1 : Fin 3) 2) = permPoint ψ0 (Equiv.swap 1 0) := by
      simp only [ψ1, ψ0, permPoint_comp]; congr 1; decide
    rw [hp12] at hβ12_sum
    rw [hp20] at hβ20_sum
    rw [hp01] at hβ01_sum
    have hE2 : (a0 + a2) * u0 / (u0 + polyIntercept (permPoint ψ2 (Equiv.swap 1 0)) * u1) +
        (a1 + a2) * u1 / (u1 + polyIntercept ψ2 * u0) ≤ 1 := by
      have h := euler_step ψ2 ht1_pos ht3_pos hu0 hu1
      change t1 * u0 / _ + t3 * u1 / _ ≤ 1 at h
      rwa [ht1_eq, ht3_eq] at h
    have hE0 : (a0 + a1) * u1 / (u1 + polyIntercept (permPoint ψ0 (Equiv.swap 1 0)) * u2) +
        (a0 + a2) * u2 / (u2 + polyIntercept ψ0 * u1) ≤ 1 := by
      have h := euler_step ψ0 (hψ0_t1.symm ▸ ht2_pos) (hψ0_t3.symm ▸ ht1_pos) hu1 hu2
      rw [hψ0_t1, hψ0_t3, ht2_eq, ht1_eq] at h
      exact h
    have hE1 : (a1 + a2) * u2 / (u2 + polyIntercept (permPoint ψ1 (Equiv.swap 1 0)) * u0) +
        (a0 + a1) * u0 / (u0 + polyIntercept ψ1 * u2) ≤ 1 := by
      have h := euler_step ψ1 (hψ1_t1.symm ▸ ht3_pos) (hψ1_t3.symm ▸ ht2_pos) hu2 hu0
      rw [hψ1_t1, hψ1_t3, ht3_eq, ht2_eq] at h
      exact h
    rw [hsum_t]
    exact algebraic_k3_bound ha0 ha1 ha2 hβ01_nn hβ10_nn hβ02_nn hβ20_nn hβ12_nn hβ21_nn
      hβ12_sum hβ20_sum hβ01_sum hE2 hE0 hE1
  · have hzero : a0 = 0 ∨ a1 = 0 ∨ a2 = 0 := by
      by_contra h
      push Not at h
      apply hpos_arms
      exact ⟨lt_of_le_of_ne ha0_nn (Ne.symm h.1),
             lt_of_le_of_ne ha1_nn (Ne.symm h.2.1),
             lt_of_le_of_ne ha2_nn (Ne.symm h.2.2)⟩
    rcases hzero with h0 | h1 | h2 <;> linarith
