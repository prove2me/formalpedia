-- Prove2me | solution 1 for GlobalTheory.T.iota_multi_change_of_basis_det
-- status  : ACCEPTED   (prove)
-- author  : @martelus trismortuus
-- created : 2026-11-28T19:47:21.978777+00:00
-- url     : https://prove2.me/submissions/1caf13d8-7e1c-4350-b3cd-28222a4177f8

import Definitions.hex_20.hex_70.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_IotaMultiChangeOfBasisDet
import Definitions.hex_ac.hex_52.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_IotaMultiChangeOfBasisDetStatement
import Mathlib
import Mathlib.Tactic

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false

set_option maxHeartbeats 1000000
theorem _root_.solution : ∀ (Ω V : Type) [Field Ω] [AddCommGroup V] [Module Ω V] (n : ℕ) (e : Fin n → V) (P : Matrix (Fin n) (Fin n) Ω), exteriorPower.ιMulti Ω n (fun i => ∑ j, P i j • e j) = P.det • exteriorPower.ιMulti Ω n e  := by
  intro Ω V _ _ _ n e P
  classical
  let L : (Fin n → Ω) →ₗ[Ω] V := Fintype.linearCombination Ω e
  let g : (Fin n → Ω) [⋀^Fin n]→ₗ[Ω] (⋀[Ω]^n V) := (exteriorPower.ιMulti Ω n).compLinearMap L
  have h : ∀ v : Fin n → (Fin n → Ω), g v = (Pi.basisFun Ω (Fin n)).det v • g (Pi.basisFun Ω (Fin n)) := by
    intro v
    have : g = (LinearMap.toSpanSingleton Ω _ (g (Pi.basisFun Ω (Fin n)))).compAlternatingMap (Pi.basisFun Ω (Fin n)).det := by
      refine Module.Basis.ext_alternating (Pi.basisFun Ω (Fin n)) fun i hi => ?_
      let σ : Equiv.Perm (Fin n) := Equiv.ofBijective i (Finite.injective_iff_bijective.mp hi)
      have hc : (fun j => (Pi.basisFun Ω (Fin n)) (i j)) = (Pi.basisFun Ω (Fin n)) ∘ σ := rfl
      rw [hc, LinearMap.compAlternatingMap_apply, AlternatingMap.map_perm, AlternatingMap.map_perm, Module.Basis.det_self]
      simp only [LinearMap.toSpanSingleton_apply, mul_one, Units.smul_def]
      rw [zsmul_eq_mul, mul_one, Int.cast_smul_eq_zsmul]
    conv_lhs => rw [this]
    rfl
  have h2 := h (fun i => P i)
  have e1 : g (fun i => P i) = exteriorPower.ιMulti Ω n (fun i => ∑ j, P i j • e j) := by
    change exteriorPower.ιMulti Ω n (fun i => L (P i)) = _
    simp [L, Fintype.linearCombination_apply]
  have e2 : g (Pi.basisFun Ω (Fin n)) = exteriorPower.ιMulti Ω n e := by
    change exteriorPower.ιMulti Ω n (fun i => L (Pi.basisFun Ω (Fin n) i)) = _
    congr 1; funext i
    simp only [L, Pi.basisFun_apply, Fintype.linearCombination_apply_single, one_smul]
  have e3 : (Pi.basisFun Ω (Fin n)).det (fun i => P i) = P.det := by
    rw [Pi.basisFun_det]
    rfl
  rw [e1, e2, e3] at h2
  exact h2
