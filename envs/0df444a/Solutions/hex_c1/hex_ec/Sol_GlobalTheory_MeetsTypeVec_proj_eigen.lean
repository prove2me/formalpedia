-- Prove2me | solution 1 for GlobalTheory.MeetsTypeVec.proj_eigen
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-27T13:10:29.831527+00:00
-- url     : https://prove2.me/submissions/98086f84-0ad2-470e-88c3-4b36646990f0

import Mathlib
import Definitions.hex_78.hex_72.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_UupEqOneOfLeOne
import Definitions.hex_25.hex_d2.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_StableSubmoduleMeetsCharacterTypeVectors

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory.MeetsGen
noncomputable section
open GlobalTheory GlobalTheory.MeetsTypeVec
namespace GlobalTheory.MeetsTypeVec
theorem _root_.solution {K G V : Type} [Field K] [Group G] [AddCommGroup V] [Module K V]
    (φ : G →* Module.End K V) (U : Subgroup G) [Fintype U] (ψ : U →* Kˣ) (y : V) (u' : U) :
    φ u' (MonoidAlgebra.lift K (Module.End K V) G φ (pU U (fun u => (((ψ u)⁻¹ : Kˣ) : K))) y)
      = ((ψ u' : Kˣ) : K) • MonoidAlgebra.lift K (Module.End K V) G φ (pU U (fun u => (((ψ u)⁻¹ : Kˣ) : K))) y := by
  have hφ : ∀ u : U, φ u' (φ u y) = φ ((u' * u : U) : G) y := by
    intro u; rw [Subgroup.coe_mul, map_mul, Module.End.mul_apply]
  simp only [pU, map_sum, MonoidAlgebra.lift_single, LinearMap.sum_apply, LinearMap.smul_apply, map_smul,
    Finset.smul_sum, hφ]
  refine Fintype.sum_equiv (Equiv.mulLeft u') _ _ fun u => ?_
  simp only [Equiv.coe_mulLeft, smul_smul]
  congr 1
  simp only [map_mul, mul_inv_rev, Units.val_mul, Units.val_inv_eq_inv_val]
  have h1 : ((ψ u' : Kˣ) : K) ≠ 0 := Units.ne_zero _
  field_simp
end GlobalTheory.MeetsTypeVec
