-- Prove2me | solution 1 for QuantumChannel.ampKrausFactor_adjoint_dsIncl
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-12-02T00:45:50.133271+00:00
-- url     : https://prove2.me/submissions/1da4f0d4-cc10-4fb4-9ab1-4c5702ea1060

import Definitions.hex_8f.hex_b1.Def_Quantum_QuantumMechanics_Channel_Basic
import Definitions.hex_32.hex_96.Def_Quantum_QuantumMechanics_OperatorBridge
import Definitions.hex_3e.hex_24.Def_Quantum_QuantumMechanics_Channel_AmplificationCore
import Theorems.hex_e9.hex_e9.Thm_QuantumChannel_dsProj_dsIncl_apply
import Theorems.hex_b9.hex_43.Thm_QuantumChannel_dsIncl_adjoint
import Theorems.hex_e2.hex_8f.Thm_QuantumChannel_dsProj_ampKrausFactor

set_option autoImplicit true
open QuantumChannel
open QuantumState
open TensorProduct
universe u v w
variable {ℋ₁ : Type u} {ℋ₂ : Type v} [Qudit ℋ₁] [Qudit ℋ₂]
variable {ι : Type*} [DecidableEq ι] [Fintype ι]
namespace QuantumChannel
theorem _root_.solution
    (k : ℕ) (V : ℋ₁ →ₗ[ℂ] ℋ₂) (i : Fin k) (x : ℋ₂) :
    ((ampKrausFactor k V)†) (dsIncl k ℋ₂ i x) = dsIncl k ℋ₁ i (V.adjoint x) := by
  change (LinearMap.adjoint (ampKrausFactor k V)).toContinuousLinearMap
    (dsIncl k ℋ₂ i x) = _
  rw [LinearMap.adjoint_toContinuousLinearMap]
  classical
  have hIncl (j : Fin k) (y : ℋ₁) :
      ampKrausFactor k V (dsIncl k ℋ₁ j y) = dsIncl k ℋ₂ j (V y) := by
    apply (dsEquiv k ℋ₂).injective
    ext l
    have h := dsProj_ampKrausFactor k V l (dsIncl k ℋ₁ j y)
    dsimp only [dsProj, dsIncl, dsEquiv] at h ⊢
    by_cases hlj : l = j
    · subst hlj
      simpa using h
    · simpa [hlj] using h
  apply (dsEquiv k ℋ₁).injective
  ext j
  apply ext_inner_right ℂ
  intro y
  rw [show
      inner ℂ
          ((dsEquiv k ℋ₁) (((ampKrausFactor k V).toContinuousLinearMap).adjoint (dsIncl k ℋ₂ i x))
            j) y =
        inner ℂ
          (dsProj k ℋ₁ j (((ampKrausFactor k V).toContinuousLinearMap).adjoint (dsIncl k ℋ₂ i x)))
            y by
      rfl]
  rw [show
      inner ℂ ((dsEquiv k ℋ₁) (dsIncl k ℋ₁ i (V.adjoint x)) j) y =
        inner ℂ (dsProj k ℋ₁ j (dsIncl k ℋ₁ i (V.adjoint x))) y by
      rfl]
  by_cases hji : j = i
  · subst j
    calc
      inner ℂ
          (dsProj k ℋ₁ i (((ampKrausFactor k V).toContinuousLinearMap).adjoint (dsIncl k ℋ₂ i x)))
            y =
        inner ℂ (((ampKrausFactor k V).toContinuousLinearMap).adjoint (dsIncl k ℋ₂ i x))
          (dsIncl k ℋ₁ i y) := by
          simpa [dsIncl_adjoint] using
            (ContinuousLinearMap.adjoint_inner_left
              (A := dsIncl k ℋ₁ i)
              (x := y)
              (y := ((ampKrausFactor k V).toContinuousLinearMap).adjoint (dsIncl k ℋ₂ i x)))
      _ = inner ℂ (dsIncl k ℋ₂ i x)
          ((ampKrausFactor k V).toContinuousLinearMap (dsIncl k ℋ₁ i y)) := by
          exact ContinuousLinearMap.adjoint_inner_left
            (A := (ampKrausFactor k V).toContinuousLinearMap)
            (x := dsIncl k ℋ₁ i y)
            (y := dsIncl k ℋ₂ i x)
      _ = inner ℂ (dsIncl k ℋ₂ i x) (dsIncl k ℋ₂ i (V y)) := by
          change inner ℂ (dsIncl k ℋ₂ i x) (ampKrausFactor k V _) = _
          rw [hIncl]
      _ = inner ℂ (V.adjoint x) y := by
          rw [← ContinuousLinearMap.adjoint_inner_right
            (A := dsIncl k ℋ₂ i)
            (x := x)
            (y := dsIncl k ℋ₂ i (V y))]
          simp [dsIncl_adjoint, dsProj_dsIncl_apply,
            LinearMap.adjoint_inner_left]
      _ = inner ℂ (dsProj k ℋ₁ i (dsIncl k ℋ₁ i (V.adjoint x))) y := by
          simp [dsProj_dsIncl_apply]
  · calc
      inner ℂ
          (dsProj k ℋ₁ j (((ampKrausFactor k V).toContinuousLinearMap).adjoint (dsIncl k ℋ₂ i x)))
            y =
        inner ℂ (((ampKrausFactor k V).toContinuousLinearMap).adjoint (dsIncl k ℋ₂ i x))
          (dsIncl k ℋ₁ j y) := by
          simpa [dsIncl_adjoint] using
            (ContinuousLinearMap.adjoint_inner_left
              (A := dsIncl k ℋ₁ j)
              (x := y)
              (y := ((ampKrausFactor k V).toContinuousLinearMap).adjoint (dsIncl k ℋ₂ i x)))
      _ = inner ℂ (dsIncl k ℋ₂ i x)
          ((ampKrausFactor k V).toContinuousLinearMap (dsIncl k ℋ₁ j y)) := by
          exact ContinuousLinearMap.adjoint_inner_left
            (A := (ampKrausFactor k V).toContinuousLinearMap)
            (x := dsIncl k ℋ₁ j y)
            (y := dsIncl k ℋ₂ i x)
      _ = inner ℂ (dsIncl k ℋ₂ i x) (dsIncl k ℋ₂ j (V y)) := by
          change inner ℂ (dsIncl k ℋ₂ i x) (ampKrausFactor k V _) = _
          rw [hIncl]
      _ = 0 := by
          rw [← ContinuousLinearMap.adjoint_inner_right
            (A := dsIncl k ℋ₂ i)
            (x := x)
            (y := dsIncl k ℋ₂ j (V y))]
          have hij : i ≠ j := fun hij => hji hij.symm
          simp [dsIncl_adjoint, dsProj_dsIncl_apply, hij]
      _ = inner ℂ (dsProj k ℋ₁ j (dsIncl k ℋ₁ i (V.adjoint x))) y := by
          simp [dsProj_dsIncl_apply, hji]
end QuantumChannel
