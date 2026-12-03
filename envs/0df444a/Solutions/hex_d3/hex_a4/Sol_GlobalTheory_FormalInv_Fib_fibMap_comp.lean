-- Prove2me | solution 1 for GlobalTheory.FormalInv.Fib.fibMap_comp
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-12-02T23:46:03.982713+00:00
-- url     : https://prove2.me/submissions/de9232db-ef6d-4bd7-93ef-ec0056e25719

import Mathlib
import Definitions.hex_40.hex_e2.Def_Development_AbelianVarietyTheory_Statements_EllipticCurveLevels_HenselianLocalRingOfIsAdicComplete
import Definitions.hex_51.hex_e0.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_GaloisGeometry__SmoothNearbyCycles_7e48bc9f21529255
import Definitions.hex_18.hex_04.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_CmpBijectiveIff

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open CategoryTheory Limits AlgebraicGeometry IsLocalRing
open GlobalTheory GlobalTheory.FormalInv GlobalTheory.FormalInv.Fib
variable {O : Type} [CommRing O] (Ω : Type) [Field Ω] [Algebra O Ω]
namespace GlobalTheory.FormalInv.Fib
theorem _root_.solution {A : Type} [CommRing A] (g : Spec (CommRingCat.of A) ⟶ Spec (CommRingCat.of O)) {C B D : Type}
    [CommRing C] [Algebra A C] [CommRing B] [Algebra A B] [CommRing D] [Algebra A D] (u : C →ₐ[A] B)
    (v : B →ₐ[A] D) : fibMap Ω g (v.comp u) = fibMap Ω g v ≫ fibMap Ω g u := by
  apply pullback.hom_ext
  · simp only [fibMap, Category.assoc, GlobalTheory.NCyc.gfibMap_fst, GlobalTheory.NCyc.gfibMap_fst_assoc]
    rw [← Spec.map_comp, ← CommRingCat.ofHom_comp]; rfl
  · simp only [fibMap, Category.assoc, GlobalTheory.NCyc.gfibMap_snd]
end GlobalTheory.FormalInv.Fib
