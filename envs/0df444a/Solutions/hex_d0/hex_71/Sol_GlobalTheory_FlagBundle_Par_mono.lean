-- Prove2me | solution 1 for GlobalTheory.FlagBundle.Par.mono
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-12-04T09:14:22.095041+00:00
-- url     : https://prove2.me/submissions/d24301f6-55a0-4dcd-8217-8d1063050c83

import Mathlib
import Definitions.hex_3a.hex_90.Def_Development_AbelianVarietyTheory_Definitions_Degenerations_InducedModelMorphismCompStructureMap
import Definitions.hex_73.hex_05.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_MemRiemannRochSpaceIffRegularAtEverywhere
import Definitions.hex_0d.hex_28.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ValRSpMapFromSpecStalk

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
open GlobalTheory GlobalTheory.FlagBundle
open AlgebraicGeometry CategoryTheory ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor GlobalTheory.ZH GlobalTheory.Cartier
variable {ι : Type} {m : ι → ℕ}
variable {k k' : ι → ℕ} {K K' : Type} [Field K] [Field K'] {O O' : Subring K} {g h : Mat m K}
namespace GlobalTheory.FlagBundle
namespace Par
theorem _root_.solution (hg : Par k O g) (hk : k' ≤ k) (hO : O ≤ O') : Par k' O' g := fun τ =>
  ⟨fun i j => hO ((hg τ).1 i j), (hg τ).2.1, hO (hg τ).2.2.1,
    fun i j hi => (hg τ).2.2.2 i j (lt_of_lt_of_le hi (hk τ))⟩
end Par
end GlobalTheory.FlagBundle
