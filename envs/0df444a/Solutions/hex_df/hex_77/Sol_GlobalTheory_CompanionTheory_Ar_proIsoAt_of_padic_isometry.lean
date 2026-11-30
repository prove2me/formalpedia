-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.Ar.proIsoAt_of_padic_isometry
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-29T13:50:19.397366+00:00
-- url     : https://prove2.me/submissions/4a8955fb-5dd8-4d1a-a174-8e3dc654f4f9

import Mathlib
import Definitions.hex_f3.hex_c2.Def_Development_AutomorphicSpectrum_Definitions_CommutativeAlgebra_ProIsoAt
import Definitions.hex_14.hex_6b.Def_Development_WeilBound_CoreStatements_HomogeneousNonvanishing_TwLift
import Definitions.hex_91.hex_c0.Def_Development_AutomorphicSpectrum_Proofs_AlgebraProofs_PadicIsometryEquivariance
import Theorems.hex_36.hex_e6.Thm_PositivityTheory_UnitarySelfGeneration_tw_lift


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField TensorProduct GlobalTheory.CompanionTheory.Ar
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ar
namespace GlobalTheory.CompanionTheory.Ar
theorem _root_.solution : ∀ (p : ℕ) [Fact p.Prime] (O : Type) [CommRing O] (L L' : Type) [AddCommGroup L] [Module O L] [AddCommGroup L'] [Module O L'] (B : LinearMap.BilinForm ℤ L) (B' : LinearMap.BilinForm ℤ L') [Module.Projective O L] [Module.Finite ℤ L] [Module.Free ℤ L] [Module.Finite ℤ L'] [Module.Free ℤ L'] (φ : (ℤ_[p] ⊗[ℤ] L) ≃ₗ[ℤ_[p]] (ℤ_[p] ⊗[ℤ] L')), (∀ (a : O) (x : L), φ (1 ⊗ₜ (a • x)) = LinearMap.baseChange ℤ_[p] (LinearMap.lsmul O L' a).toAddMonoidHom.toIntLinearMap (φ (1 ⊗ₜ x))) → (∀ u v, B'.baseChange ℤ_[p] (φ u) (φ v) = B.baseChange ℤ_[p] u v) → Nonempty (ProIsoAt p O B B') :=
  @PositivityTheory.UnitarySelfGeneration.tw_lift
end GlobalTheory.CompanionTheory.Ar
