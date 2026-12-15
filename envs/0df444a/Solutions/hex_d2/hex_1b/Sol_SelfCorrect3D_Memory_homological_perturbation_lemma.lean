-- Prove2me | solution 1 for SelfCorrect3D.Memory.homological_perturbation_lemma
-- status  : ACCEPTED   (prove)
-- author  : @mrfancypants
-- created : 2026-12-15T03:47:49.839628+00:00
-- url     : https://prove2.me/submissions/ed40d69a-664c-4e59-b770-8f5ec956c3cf

import Mathlib
import Definitions.hex_88.hex_86.Def_SelfCorrect3D_Memory_hplSigma
open SelfCorrect3D.Memory


theorem core_R1 {R : Type} [Ring R] [Algebra (ZMod 2) R] (d δ h π S : R) (K : R) (hK : K = δ * h)
    (N : ℕ) (hKN : K ^ (N+1) = 0)
    (hdd : d*d=0) (hD : (d+δ)*(d+δ) = 0)
    (hpi : π = 1 + h*d + d*h)
    (e1 : S = δ + δ*h*S) (e2 : S = δ + S*h*δ) :
    d*S = S*d + S*π*S := by
  subst hK
  have hdδ : d*δ = δ*d + δ*δ := by
    simp only [mul_add, add_mul, mul_assoc] at hD
    linear_combination (norm := (match_scalars <;> decide)) (1:ZMod 2) • hD + (1:ZMod 2) • hdd
  have t1 := congrArg (fun x => d * x) e1
  have t3 := congrArg (fun x => δ * x * S) hpi
  have t4 := congrArg (fun x => δ * x) e1
  have t5 := congrArg (fun x => x * h * S) hdδ
  simp only [mul_add, add_mul, mul_assoc, one_mul] at t1 t3 t4 t5
  have A : d*S = δ*d + δ*(π*S) + δ*(h*(d*S)) := by
    try simp only [mul_add, add_mul, mul_assoc] at hdδ ⊢
    linear_combination (norm := (match_scalars <;> decide)) (1:ZMod 2) • t1 + (1:ZMod 2) • t3 + (1:ZMod 2) • t4 + (1:ZMod 2) • t5 + (1:ZMod 2) • hdδ
  set Z := d*S + (S*d + S*(π*S)) with hZ
  have t6 : S*d = δ*d + δ*(h*(S*d)) := by
    have := congrArg (fun x => x * d) e1
    simp only [mul_add, add_mul, mul_assoc] at this
    exact this
  have t7 : S*(π*S) = δ*(π*S) + δ*(h*(S*(π*S))) := by
    have := congrArg (fun x => x * (π*S)) e1
    simp only [mul_add, add_mul, mul_assoc] at this
    exact this
  have hZ2 : Z = δ*(h*Z) := by
    simp only [hZ, mul_add]
    linear_combination (norm := (match_scalars <;> decide)) (1:ZMod 2) • A + (1:ZMod 2) • t6 + (1:ZMod 2) • t7
  have hn : ∀ n : ℕ, Z = (δ*h)^n * Z := by
    intro n
    induction n with
    | zero => simp
    | succ n ih =>
      calc Z = (δ*h)^n * Z := ih
        _ = (δ*h)^n * (δ*(h*Z)) := by rw [← hZ2]
        _ = (δ*h)^(n+1) * Z := by rw [pow_succ]; simp only [mul_assoc]
  have hZ0 : Z = 0 := by rw [hn (N+1), hKN, zero_mul]
  simp only [hZ] at hZ0
  simp only [mul_assoc]
  linear_combination (norm := (match_scalars <;> decide)) (1:ZMod 2) • hZ0

theorem core_E2 {R : Type} [Ring R] [Algebra (ZMod 2) R] (d δ h π S : R)
    (hpi : π = 1 + h*d + d*h) (e1 : S = δ + δ*h*S) (R1 : d*S = S*d + S*π*S) :
    (d+δ) + (d+δ)*h*S = d + π*S + h*S*d + h*S*π*S := by
  have ta := congrArg (fun x => x * S) hpi
  have tb := congrArg (fun x => h * x) R1
  simp only [mul_add, add_mul, mul_assoc, one_mul] at ta tb e1 ⊢
  linear_combination (norm := (match_scalars <;> decide)) (1:ZMod 2) • ta + (1:ZMod 2) • tb + (1:ZMod 2) • e1

theorem core_E3 {R : Type} [Ring R] [Algebra (ZMod 2) R] (d δ h π S : R)
    (hpi : π = 1 + h*d + d*h) (e2 : S = δ + S*h*δ) (R1 : d*S = S*d + S*π*S) :
    d + S*π + d*S*h + S*π*S*h = (d+δ) + S*h*(d+δ) := by
  have ta := congrArg (fun x => S * x) hpi
  have tb := congrArg (fun x => x * h) R1
  simp only [mul_add, add_mul, mul_assoc, one_mul, mul_one] at ta tb e2 ⊢
  linear_combination (norm := (match_scalars <;> decide)) (1:ZMod 2) • ta + (1:ZMod 2) • tb + (1:ZMod 2) • e2

theorem core_E5 {R : Type} [Ring R] [Algebra (ZMod 2) R] (d δ h π S : R)
    (hpi : π = 1 + h*d + d*h) (e1 : S = δ + δ*h*S) (e2 : S = δ + S*h*δ) (R1 : d*S = S*d + S*π*S) :
    π + π*S*h + h*S*π + h*S*π*S*h = 1 + (h + h*S*h)*(d+δ) + (d+δ)*(h + h*S*h) := by
  have ta := congrArg (fun x => x * S * h) hpi
  have tb := congrArg (fun x => h * S * x) hpi
  have tc := congrArg (fun x => x * h) e1
  have td := congrArg (fun x => h * x) e2
  have te := congrArg (fun x => h * x * h) R1
  have tf := congrArg (fun x => h * S * x * S * h) hpi
  simp only [mul_add, add_mul, mul_assoc, one_mul, mul_one] at ta tb tc td te tf ⊢
  linear_combination (norm := (match_scalars <;> decide)) (1:ZMod 2) • hpi + (1:ZMod 2) • ta + (1:ZMod 2) • tb + (1:ZMod 2) • tc + (1:ZMod 2) • td + (1:ZMod 2) • te


theorem pow_succ_swap {R : Type} [Ring R] (a b : R) (n : ℕ) : (a*b)^(n+1) = a * (b*a)^n * b := by
  induction n with
  | zero => simp
  | succ n ih => rw [pow_succ, ih, pow_succ (b*a) n]; simp only [mul_assoc]

theorem sigma_rel {R : Type} [Ring R] (δ h : R) (N : ℕ) (hs : (h*δ)^N = 0) :
    let S := ∑ k ∈ Finset.range (N + 1), ((δ * h) ^ k) * δ
    S = δ + δ*h*S ∧ S = δ + S*h*δ ∧ (δ*h)^(N+1) = 0 := by
  intro S
  have hK : (δ*h)^(N+1) = 0 := by rw [pow_succ_swap, hs]; simp
  have e1 : δ*h*S = ∑ k ∈ Finset.range N, ((δ * h) ^ (k+1)) * δ := by
    simp only [S, Finset.mul_sum, ← mul_assoc, ← pow_succ']
    rw [Finset.sum_range_succ, hK, zero_mul, add_zero]
  have e2 : S*h*δ = δ*h*S := by
    simp only [S, Finset.mul_sum, Finset.sum_mul, mul_assoc, ← pow_succ']
    refine Finset.sum_congr rfl fun k _ => ?_
    calc (δ*h)^k*(δ*(h*δ)) = ((δ*h)^k*(δ*h))*δ := by simp only [mul_assoc]
      _ = ((δ*h)*(δ*h)^k)*δ := by rw [← pow_succ, ← pow_succ']
      _ = _ := by simp only [mul_assoc]
  have e0 : S = δ + ∑ k ∈ Finset.range N, ((δ * h) ^ (k+1)) * δ := by
    simp only [S]; rw [Finset.sum_range_succ']; simp [add_comm]
  refine ⟨?_, ?_, hK⟩
  · rw [e1]; exact e0
  · rw [e2, e1]; exact e0

theorem solution {C H : Type} [AddCommGroup C] [Module (ZMod 2) C]
    [AddCommGroup H] [Module (ZMod 2) H]
    (d δ h : C →ₗ[ZMod 2] C) (dH : H →ₗ[ZMod 2] H) (i : H →ₗ[ZMod 2] C) (p : C →ₗ[ZMod 2] H)
    (N : ℕ)
    (hd : d ∘ₗ d = 0) (hdH : dH ∘ₗ dH = 0)
    (hi_chain : d ∘ₗ i = i ∘ₗ dH) (hp_chain : dH ∘ₗ p = p ∘ₗ d)
    (h1 : p ∘ₗ i = LinearMap.id) (h2 : i ∘ₗ p = LinearMap.id + h ∘ₗ d + d ∘ₗ h)
    (h3 : h ∘ₗ i = 0) (h4 : p ∘ₗ h = 0) (h5 : h ∘ₗ h = 0)
    (hpert : (d + δ) ∘ₗ (d + δ) = 0) (hsmall : (h ∘ₗ δ) ^ N = 0) :
    let S := hplSigma δ h N
    let dH' := dH + p ∘ₗ S ∘ₗ i
    let i' := i + h ∘ₗ S ∘ₗ i
    let p' := p + p ∘ₗ S ∘ₗ h
    let h' := h + h ∘ₗ S ∘ₗ h
    dH' ∘ₗ dH' = 0 ∧ (d + δ) ∘ₗ i' = i' ∘ₗ dH' ∧ dH' ∘ₗ p' = p' ∘ₗ (d + δ) ∧
      p' ∘ₗ i' = LinearMap.id ∧ i' ∘ₗ p' = LinearMap.id + h' ∘ₗ (d + δ) + (d + δ) ∘ₗ h' ∧
      h' ∘ₗ i' = 0 ∧ p' ∘ₗ h' = 0 ∧ h' ∘ₗ h' = 0 
:= by
  intro S dH' i' p' h'
  have hsig := sigma_rel δ h N hsmall
  obtain ⟨e1, e2, hKN⟩ := hsig
  have e1' : S = δ + δ * h * S := e1
  have e2' : S = δ + S * h * δ := e2
  have hpi : (i ∘ₗ p) = 1 + h * d + d * h := h2
  have hdd' : d * d = 0 := hd
  have hD' : (d + δ) * (d + δ) = 0 := hpert
  have R1 := core_R1 d δ h (i ∘ₗ p) S (δ * h) rfl N hKN hdd' hD' hpi e1' e2'
  have E2 := core_E2 d δ h (i ∘ₗ p) S hpi e1' R1
  have E3 := core_E3 d δ h (i ∘ₗ p) S hpi e2' R1
  have E5 := core_E5 d δ h (i ∘ₗ p) S hpi e1' e2' R1
  have hdi : ∀ y, d (i y) = i (dH y) := fun y => LinearMap.congr_fun hi_chain y
  have hpd : ∀ x, dH (p x) = p (d x) := fun x => LinearMap.congr_fun hp_chain x
  have hdH : ∀ x, dH (dH x) = 0 := fun x => LinearMap.congr_fun hdH x
  have h1p : ∀ y, p (i y) = y := fun y => LinearMap.congr_fun h1 y
  have h3p : ∀ y, h (i y) = 0 := fun y => LinearMap.congr_fun h3 y
  have h4p : ∀ x, p (h x) = 0 := fun x => LinearMap.congr_fun h4 x
  have h5p : ∀ x, h (h x) = 0 := fun x => LinearMap.congr_fun h5 x
  have R1p : ∀ y, d (S y) = S (d y) + S (i (p (S y))) := fun y => by
    have := LinearMap.congr_fun R1 y
    simpa [Module.End.mul_apply] using this
  have hS : S = hplSigma δ h N := rfl
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · refine LinearMap.ext fun x => ?_
    have := congrArg p (R1p (i x))
    rw [map_add] at this
    simp only [dH', LinearMap.comp_apply, LinearMap.add_apply, map_add, hdH, hpd, ← hdi, LinearMap.zero_apply]
    linear_combination (norm := (match_scalars <;> decide)) (1:ZMod 2) • this
  · refine LinearMap.ext fun x => ?_
    have := LinearMap.congr_fun E2 (i x)
    simp only [LinearMap.add_apply, Module.End.mul_apply, LinearMap.comp_apply, map_add] at this
    simp only [i', dH', LinearMap.comp_apply, LinearMap.add_apply, map_add, ← hdi]
    linear_combination (norm := (match_scalars <;> decide)) (1:ZMod 2) • this
  · refine LinearMap.ext fun x => ?_
    have := congrArg p (LinearMap.congr_fun E3 x)
    simp only [LinearMap.add_apply, Module.End.mul_apply, LinearMap.comp_apply, map_add] at this
    simp only [p', dH', LinearMap.comp_apply, LinearMap.add_apply, map_add, hpd]
    linear_combination (norm := (match_scalars <;> decide)) (1:ZMod 2) • this
  · refine LinearMap.ext fun x => ?_
    simp [i', p', LinearMap.comp_apply, h1p, h3p, h4p, h5p]
  · refine LinearMap.ext fun x => ?_
    have := LinearMap.congr_fun E5 x
    simp only [LinearMap.add_apply, Module.End.mul_apply, LinearMap.comp_apply, map_add, Module.End.one_apply] at this
    simp only [i', p', h', LinearMap.comp_apply, LinearMap.add_apply, map_add, LinearMap.id_apply]
    linear_combination (norm := (match_scalars <;> decide)) (1:ZMod 2) • this
  · refine LinearMap.ext fun x => ?_
    simp [h', i', LinearMap.comp_apply, h3p, h5p]
  · refine LinearMap.ext fun x => ?_
    simp [h', p', LinearMap.comp_apply, h4p, h5p]
  · refine LinearMap.ext fun x => ?_
    simp [h', LinearMap.comp_apply, h5p]
