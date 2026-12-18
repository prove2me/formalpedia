-- Prove2me | solution 1 for CoupledLayerCodes.cone_kernel_inclusion
-- status  : ACCEPTED   (prove)
-- author  : @amenyxia
-- created : 2026-12-18T07:04:41.173008+00:00
-- url     : https://prove2.me/submissions/9d3a83a6-2b80-484e-b798-480dbb1b68d8

import Mathlib
import Definitions.hex_1f.hex_ae.Def_CoupledLayerCodes_Pauli
import Definitions.hex_96.hex_b3.Def_CoupledLayerCodes_CSS

open CoupledLayerCodes

private lemma dot_comm {Ω : Type*} (u v : Ω →₀ ZMod 2) : dot u v = dot v u := by
  classical
  simp only [dot, dotL, Finsupp.linearCombination_apply, Finsupp.sum]
  have hL : ∑ x ∈ v.support, v x • u x = ∑ x ∈ u.support ∪ v.support, u x * v x := by
    rw [Finset.sum_subset (Finset.subset_union_right (s₁ := u.support))]
    · refine Finset.sum_congr rfl fun q _ => by simp [smul_eq_mul, mul_comm]
    · intro q _ hq
      simp [Finsupp.notMem_support_iff.mp hq]
  have hR : ∑ x ∈ u.support, u x • v x = ∑ x ∈ u.support ∪ v.support, u x * v x := by
    rw [Finset.sum_subset (Finset.subset_union_left (s₂ := v.support))]
    · refine Finset.sum_congr rfl fun q _ => by simp [smul_eq_mul]
    · intro q _ hq
      simp [Finsupp.notMem_support_iff.mp hq]
  rw [hL, hR]

private noncomputable def XopL {Ω : Type*} : (Ω →₀ ZMod 2) →ₗ[ZMod 2] Pauli Ω where
  toFun := Xop
  map_add' u v := by
    ext q <;> simp [Xop, ofType, add_smul]
  map_smul' a u := by
    ext q <;> simp [Xop, ofType, mul_assoc]

theorem solution {A Q B E Qx : Type*} (C : CSSCode A Q B) (K : XCone Q B E Qx)
    (hK : K.IsValid C) :
    (∀ μ ∈ LinearMap.ker (lin K.ε'), lin K.ε μ ∈ perp C.d) ∧
    ∀ μ ∈ LinearMap.ker (lin K.ε'),
      μ.sum (fun e a => a • coneXStab K e) = relabel Sum.inl (Xop (lin K.ε μ)) := by
  constructor
  · intro μ hμ
    rw [LinearMap.mem_ker] at hμ
    rw [perp, LinearMap.mem_ker]
    ext b
    simp only [LinearMap.pi_apply]
    change dot (C.d b) (lin K.ε μ) = 0
    have h1 : dot (C.d b) (lin K.ε μ) = μ.sum (fun e a => a • dot (C.d b) (K.ε e)) := by
      simp only [dot, lin, Finsupp.linearCombination_apply]
      rw [map_finsuppSum]
      refine Finsupp.sum_congr fun e _ => ?_
      exact map_smul (dotL (C.d b)) _ _
    have h2 : dot (K.d' b) (lin K.ε' μ) = μ.sum (fun e a => a • dot (K.d' b) (K.ε' e)) := by
      simp only [dot, lin, Finsupp.linearCombination_apply]
      rw [map_finsuppSum]
      refine Finsupp.sum_congr fun e _ => ?_
      exact map_smul (dotL (K.d' b)) _ _
    rw [h1]
    have hcongr : μ.sum (fun e a => a • dot (C.d b) (K.ε e)) =
        μ.sum (fun e a => a • dot (K.d' b) (K.ε' e)) := by
      refine Finsupp.sum_congr fun e _ => ?_
      rw [dot_comm (C.d b) (K.ε e), hK e b, dot_comm (K.ε' e) (K.d' b)]
    rw [hcongr, ← h2, hμ]
    simp [dot]
  · intro μ hμ
    rw [LinearMap.mem_ker] at hμ
    let fL : (Q →₀ ZMod 2) →ₗ[ZMod 2] Pauli (Q ⊕ Qx) := (relabelL Sum.inl).comp XopL
    let fR : (Qx →₀ ZMod 2) →ₗ[ZMod 2] Pauli (Q ⊕ Qx) := (relabelL Sum.inr).comp XopL
    have hL : fL (lin K.ε μ) = μ.sum (fun e a => a • fL (K.ε e)) := by
      simp only [lin, Finsupp.linearCombination_apply, map_finsuppSum]
      refine Finsupp.sum_congr fun e _ => map_smul fL _ _
    have hR : fR (lin K.ε' μ) = μ.sum (fun e a => a • fR (K.ε' e)) := by
      simp only [lin, Finsupp.linearCombination_apply, map_finsuppSum]
      refine Finsupp.sum_congr fun e _ => map_smul fR _ _
    rw [hμ, map_zero] at hR
    have hsum : μ.sum (fun e a => a • coneXStab K e) =
        μ.sum (fun e a => a • fL (K.ε e)) + μ.sum (fun e a => a • fR (K.ε' e)) := by
      simp only [coneXStab, smul_add]
      rw [Finsupp.sum_add]
      rfl
    rw [hsum, ← hL, ← hR, add_zero]
    rfl
