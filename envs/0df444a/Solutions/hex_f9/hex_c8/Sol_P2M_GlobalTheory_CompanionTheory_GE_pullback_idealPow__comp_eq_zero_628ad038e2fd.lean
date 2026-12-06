-- Prove2me | solution 1 for P2M_GlobalTheory_CompanionTheory_GE_pullback_idealPow__comp_eq_zero_628ad038e2fd
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-06T00:00:46.093699+00:00
-- url     : https://prove2.me/submissions/bb410105-6de1-4a04-bc41-7d78a28b6062

import Mathlib
import Definitions.hex_e0.hex_f5.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_PowIdeal
import Definitions.hex_e3.hex_28.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_QuasicoherentSupSections
import Definitions.hex_b3.hex_3f.Def_Development_AbelianVarietyTheory_Proofs_CoherentCohomologyProofs_RestrictPullbackIsoHomAppPullbackSections
import Definitions.hex_8b.hex_fc.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ClosedSystemPullback
import Theorems.hex_61.hex_2f.Thm_GlobalTheory_CompanionTheory_GE_appTop_algebraMap
import Theorems.hex_42.hex_a7.Thm_GlobalTheory_CompanionTheory_GE_arrow_comp_cokernel_eq_zero
import Theorems.hex_49.hex_f1.Thm_GlobalTheory_CompanionTheory_GE_exists_smulHom_eq_comp_idealSumMap
import Theorems.hex_74.hex_98.Thm_GlobalTheory_CompanionTheory_GE_pullback_map_comp_eq_zero_iff
import Theorems.hex_8d.hex_88.Thm_GlobalTheory_CompanionTheory_GE_pullback_map_smulHom_appTop
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
set_option autoImplicit false
set_option autoImplicit false

section
set_option maxSynthPendingDepth 1
namespace GroundTheory.Arith.SchemeCoh
open AlgebraicGeometry CategoryTheory Opposite TopologicalSpace Limits
universe u
noncomputable section
variable {X : Scheme.{u}}
variable {A : Type u} [CommRing A] [IsNoetherianRing A] [X.Over (Spec (.of A))]
attribute [local instance] algebraOfOver
section Generators
end Generators
end
end GroundTheory.Arith.SchemeCoh
end
section
set_option maxSynthPendingDepth 1
namespace GroundTheory.Arith.SchemeCoh
open AlgebraicGeometry CategoryTheory Opposite TopologicalSpace Limits
universe u
noncomputable section
variable {X : Scheme.{u}}
variable {A : Type u} [CommRing A] [IsNoetherianRing A] [X.Over (Spec (.of A))]
attribute [local instance] algebraOfOver
section Generators
end Generators
end
end GroundTheory.Arith.SchemeCoh
end
section
set_option maxSynthPendingDepth 1
namespace GroundTheory.Arith.SchemeCoh
open AlgebraicGeometry CategoryTheory Opposite TopologicalSpace Limits
universe u
noncomputable section
variable {X : Scheme.{u}}
variable {A : Type u} [CommRing A] [IsNoetherianRing A] [X.Over (Spec (.of A))]
attribute [local instance] algebraOfOver
section Generators
end Generators
end
end GroundTheory.Arith.SchemeCoh
end
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry GroundTheory.Arith.SchemeCoh TensorProduct
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.GE
attribute [local instance] algebraOfOver
variable {X Z : Scheme.{0}}
variable {A : Type} [CommRing A] [IsNoetherianRing A] (I : Ideal A)
theorem solution [X.Over (Spec (.of A))] [Z.Over (Spec (.of A))] (φ : Z ⟶ X)
    (hφ : φ ≫ (X ↘ Spec (.of A)) = (Z ↘ Spec (.of A))) (E : X.Modules) (n : ℕ)
    {T : Subobject ((Scheme.Modules.pullback φ).obj E)}
    (hT : powSub I ((Scheme.Modules.pullback φ).obj E) n ≤ T) :
    (Scheme.Modules.pullback φ).map (idealPowι I E n) ≫ cokernel.π T.arrow = 0 := by
  have h0 : kernel.ι (cokernel.π (GroundTheory.Arith.SchemeCoh.idealSumMap
      ((Scheme.Modules.pullback φ).obj E) (I ^ n))) ≫ cokernel.π T.arrow = 0 := by
    change GroundTheory.Arith.SchemeCoh.idealPowι I ((Scheme.Modules.pullback φ).obj E) n ≫
      cokernel.π T.arrow = 0
    have e := Subobject.underlyingIso_arrow
      (GroundTheory.Arith.SchemeCoh.idealPowι I ((Scheme.Modules.pullback φ).obj E) n)
    have e2 : (Subobject.mk (GroundTheory.Arith.SchemeCoh.idealPowι I ((Scheme.Modules.pullback φ).obj E)
        n)).arrow ≫ cokernel.π T.arrow = 0 := arrow_comp_cokernel_eq_zero hT
    rw [← e, Category.assoc, e2, Limits.comp_zero]
  have hz : GroundTheory.Arith.SchemeCoh.idealSumMap ((Scheme.Modules.pullback φ).obj E) (I ^ n) ≫
      cokernel.π T.arrow = 0 := by
    rw [← kernel.lift_ι (cokernel.π (GroundTheory.Arith.SchemeCoh.idealSumMap _ (I ^ n)))
      (GroundTheory.Arith.SchemeCoh.idealSumMap _ (I ^ n)) (cokernel.condition _), Category.assoc, h0,
      Limits.comp_zero]
  have key : GroundTheory.Arith.SchemeCoh.idealSumMap E (I ^ n) ≫
      (Scheme.Modules.pullbackPushforwardAdjunction φ).homEquiv E _ (cokernel.π T.arrow) = 0 := by
    rw [GroundTheory.Arith.SchemeCoh.idealSumMap]
    apply biproduct.hom_ext'
    intro k
    rw [biproduct.ι_desc_assoc, Limits.comp_zero, ← Adjunction.homEquiv_naturality_left,
      pullback_map_smulHom_appTop, appTop_algebraMap φ hφ]
    obtain ⟨L, hL⟩ := _root_.GlobalTheory.CompanionTheory.GE.exists_smulHom_eq_comp_idealSumMap ((Scheme.Modules.pullback φ).obj E) (I ^ n)
      (GroundTheory.Arith.SchemeCoh.idealGen_mem (I ^ n) k)
    rw [hL, Category.assoc, hz, Limits.comp_zero, Adjunction.homEquiv_unit, Functor.map_zero,
      Limits.comp_zero]
  rw [pullback_map_comp_eq_zero_iff]
  rw [show GroundTheory.Arith.SchemeCoh.idealPowι I E n =
      kernel.ι (cokernel.π (GroundTheory.Arith.SchemeCoh.idealSumMap E (I ^ n))) from rfl,
    ← cokernel.π_desc (GroundTheory.Arith.SchemeCoh.idealSumMap E (I ^ n)) _ key, kernel.condition_assoc,
    Limits.zero_comp]
