-- Prove2me | solution 1 for UpperTheory.V.UnitaryThreeInertia.Rel.Kj_isHomogeneous
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-28T02:36:25.04132+00:00
-- url     : https://prove2.me/submissions/92369145-44e2-4dea-b742-0c6f352268cc

import Definitions.hex_37.hex_b5.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_CommutativeAlgebra_ResMapBijective
import Definitions.hex_57.hex_96.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_UnitaryThreeDeformations_RelAlg
import Theorems.hex_8c.hex_d0.Thm_UpperTheory_V_UnitaryThreeInertia_Rel_max_isHomogeneous

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open IsLocalRing MvPowerSeries UpperTheory.V.Alg
open UpperTheory UpperTheory.V UpperTheory.V.UnitaryThreeInertia UpperTheory.V.UnitaryThreeInertia.Rel
variable {O A : Type} [CommRing O] [IsLocalRing O] [CommRing A] [Algebra O A] [IsCO O A]
  (𝒜 : ℤ → Submodule O A) [GradedAlgebra 𝒜]
namespace UpperTheory.V.UnitaryThreeInertia.Rel
theorem _root_.solution [Finite A] {J : Ideal A} (hJ : J.IsHomogeneous 𝒜) (j : ℤ) : (Kj 𝒜 J j).IsHomogeneous 𝒜 :=
  ((max_isHomogeneous 𝒜).mul hJ).sup (Ideal.homogeneous_span 𝒜 _ fun _ hx => ⟨hx.2.choose, hx.2.choose_spec.2⟩)
end UpperTheory.V.UnitaryThreeInertia.Rel
