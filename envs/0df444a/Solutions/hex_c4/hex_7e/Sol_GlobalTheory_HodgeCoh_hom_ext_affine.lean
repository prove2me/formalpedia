-- Prove2me | solution 1 for GlobalTheory.HodgeCoh.hom_ext_affine
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-12-03T05:22:54.793666+00:00
-- url     : https://prove2.me/submissions/0818f751-86d7-4085-af75-b61c7ba0f2c9

import Mathlib
import Definitions.hex_68.hex_d2.Def_Development_AbelianVarietyTheory_Definitions_GaloisGeometry_CoeEqAlgebraMapZeroEquiv
import Definitions.hex_02.hex_63.Def_Development_AbelianVarietyTheory_Definitions_Divisors_ExistsAlgHomOfIsBaseChange
import Definitions.hex_7d.hex_93.Def_Development_AbelianVarietyTheory_Definitions_GaloisGeometry_SurjectiveOfLocallySurjective

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
open TensorProduct
noncomputable section
open GlobalTheory GlobalTheory.HodgeCoh
open GlobalTheory.CechDR
open CategoryTheory AlgebraicGeometry Opposite TopologicalSpace
variable {X : Scheme.{0}} {G F : X.Modules}
variable (φ : ∀ U : X.affineOpens, Γ(G, U.1) →ₗ[Γ(X, U.1)] Γ(F, U.1))
  (hφ : ∀ (U V : X.affineOpens) (h : V.1 ≤ U.1) (x : Γ(G, U.1)),
    F.presheaf.map (homOfLE h).op (φ U x) = φ V (G.presheaf.map (homOfLE h).op x))
omit φ hφ
namespace GlobalTheory.HodgeCoh
theorem _root_.solution {a b : G ⟶ F}
    (h : ∀ U : X.Opens, IsAffineOpen U → ∀ x, a.app U x = b.app U x) : a = b := by
  ext U x
  refine section_ext_affine fun V hV e ↦ ?_
  have n : ∀ c : G ⟶ F, F.presheaf.map (homOfLE e).op (c.app U x) =
      c.app V (G.presheaf.map (homOfLE e).op x) := fun c ↦
    (ConcreteCategory.congr_hom (c.mapPresheaf.naturality (homOfLE e).op) x).symm
  exact (n a).trans ((h V hV _).trans (n b).symm)
end GlobalTheory.HodgeCoh
