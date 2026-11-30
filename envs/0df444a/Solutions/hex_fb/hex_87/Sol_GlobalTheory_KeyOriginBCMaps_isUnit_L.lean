-- Prove2me | solution 1 for GlobalTheory.KeyOriginBCMaps.isUnit_L
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-29T19:21:45.14553+00:00
-- url     : https://prove2.me/submissions/8bab52ad-4f08-492f-9acd-355e29621e18

import Mathlib
import Definitions.hex_34.hex_9a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ComapMaximalIdealEqOrigin
import Definitions.hex_6c.hex_53.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsClosureBaseChangeMapsAndRetraction

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open IsLocalRing Polynomial
open scoped TensorProduct
open GlobalTheory.LocAcyc GlobalTheory.KeyOriginNoeth GlobalTheory.KeyOriginBC
noncomputable section
open GlobalTheory GlobalTheory.KeyOriginBCMaps
attribute [local instance] closureAlg
variable {A R A₁ R₁ : Type} [CommRing A] [IsDomain A] [CommRing R] [Algebra A R]
  [CommRing A₁] [IsDomain A₁] [CommRing R₁] [Algebra A₁ R₁] {f : A →+* A₁}
  {κ : R →+* R₁} {β : GenFib A R →+* GenFib A₁ R₁}
  {DA : Type} [CommRing DA] [Algebra (GenFib A R) DA] [Algebra.IsIntegral (GenFib A R) DA]
  {S : Type} [CommRing S] [Algebra R₁ S] [Algebra R S] [Algebra R₁ (BC β DA)]
namespace GlobalTheory.KeyOriginBCMaps
theorem _root_.solution (hD : algebraMap R₁ (BC β DA) = baseHom A₁ R₁ (BC β DA)) {m : S}
    (hm : m ∈ den A₁ R₁ S) : IsUnit (algebraMap S (S ⊗[R₁] BC β DA) m) := by
  obtain ⟨a, ha, rfl⟩ := hm
  rw [RingHom.comp_apply, ← IsScalarTower.algebraMap_apply R₁ S (S ⊗[R₁] BC β DA),
    ← (Algebra.TensorProduct.includeRight : BC β DA →ₐ[R₁] S ⊗[R₁] BC β DA).commutes, hD]
  exact ((IsLocalization.map_units (GenFib A₁ R₁) (⟨algebraMap A₁ R₁ a, a, ha, rfl⟩ :
    Algebra.algebraMapSubmonoid R₁ (nonZeroDivisors A₁))).map
      (algebraMap (GenFib A₁ R₁) (BC β DA))).map _
end GlobalTheory.KeyOriginBCMaps
