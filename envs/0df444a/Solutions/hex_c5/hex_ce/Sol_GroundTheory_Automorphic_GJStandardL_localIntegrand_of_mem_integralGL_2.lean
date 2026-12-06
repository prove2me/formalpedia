-- Prove2me | solution 2 for GroundTheory.Automorphic.GJStandardL.localIntegrand_of_mem_integralGL
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T01:39:51.487767+00:00
-- url     : https://prove2.me/submissions/de7c0284-c0be-4b11-8bcd-1ca47f80e6b9

import Mathlib
import Definitions.hex_dc.hex_c7.Def_GroundTheory_AutomorphicForms_GL2_GJStandardLDefs
import Definitions.hex_b6.hex_82.Def_GroundTheory_AutomorphicForms_GL2_GJStandardLTensor
import Definitions.hex_38.hex_b6.Def_GroundTheory_AutomorphicForms_GL2_GJStandardLBump
import Definitions.hex_fd.hex_a4.Def_GroundTheory_AutomorphicForms_GL2_GJStandardLEuler
import Theorems.hex_63.hex_7b.Thm_GroundTheory_Automorphic_GodementJacquet_detPow_of_mem_integralGL
import Theorems.hex_e1.hex_f0.Thm_GroundTheory_Automorphic_GodementJacquet_mem_integralMatrixSet


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory Filter Set Topology IsDedekindDomain NumberField NumberField.mixedEmbedding
open scoped NumberField.AdeleRing RestrictedProduct SchwartzMap Classical ENNReal NNReal
open GroundTheory GroundTheory.Automorphic
noncomputable section
open GroundTheory.Automorphic.GJStandardL
open GodementJacquet GLnLocal
variable {F : Type*} [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
  {n : ℕ} {V : Type*} [AddCommGroup V] [Module ℂ V]
namespace GroundTheory.Automorphic.GJStandardL
theorem _root_.solution (π : Representation ℂ (GL (Fin n) F) V) {ξ : V}
    (hξ : ξ ∈ fixedVectors π (integralGL F n)) {ℓ : Module.Dual ℂ V} (hℓ : ℓ ξ = 1) (s : ℂ)
    {k : GL (Fin n) F} (hk : k ∈ integralGL F n) :
    integralIndicator F n (k : Matrix (Fin n) (Fin n) F) * Parabolic.matrixCoeff π ξ ℓ k *
      detPow k (s + ((n : ℂ) - 1) / 2) = 1 := by
  have h1 : integralIndicator F n (k : Matrix (Fin n) (Fin n) F) = 1 := by
    rw [integralIndicator, Set.indicator_of_mem (mem_integralMatrixSet.2 ((mem_integralGL_iff F n).1 hk).1)]
    rfl
  have h2 : Parabolic.matrixCoeff π ξ ℓ k = 1 := by
    rw [Parabolic.matrixCoeff, hξ k hk, hℓ]
  rw [h1, h2, detPow_of_mem_integralGL hk, one_mul, one_mul]
end GroundTheory.Automorphic.GJStandardL
