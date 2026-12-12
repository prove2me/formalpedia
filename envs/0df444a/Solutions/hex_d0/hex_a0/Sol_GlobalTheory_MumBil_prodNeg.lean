-- Prove2me | solution 1 for GlobalTheory.MumBil.prodNeg
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-12T10:03:15.159492+00:00
-- url     : https://prove2.me/submissions/0bd6f84e-7cba-407d-a66d-2b8b5faf6bf9

import Mathlib
import Definitions.hex_91.hex_08.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FinProdIsGen
import Definitions.hex_e7.hex_0e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MumfordLambdaBilinearIntegralCombinations

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj IsLocalRing NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Geo.Tor
open scoped CategoryTheory.Obj
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory.Mum
noncomputable section
open GlobalTheory GlobalTheory.MumBil
variable {R : Type} [CommRing R] [IsDomain R] {D : DegPre R}
namespace GlobalTheory.MumBil
theorem _root_.solution {K : Type} [Fintype K] {U : Type} [CommGroup U] (f : K → U) (ε : K → ℤ) :
    ∏ k, f k ^ (-ε k) = (∏ k, f k ^ ε k)⁻¹ := by
  rw [← Finset.prod_inv_distrib]; exact Finset.prod_congr rfl fun k _ => zpow_neg _ _
end GlobalTheory.MumBil
