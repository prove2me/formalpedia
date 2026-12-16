-- Prove2me | solution 1 for GlobalTheory.Mum.CanonOn.canon
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-16T21:32:09.887895+00:00
-- url     : https://prove2.me/submissions/46f251cd-356e-4271-8f10-315ecc4add93

import Mathlib
import Definitions.hex_36.hex_9f.Def_Development_AbelianVarietyTheory_Definitions_Divisors_OfFactorE
import Definitions.hex_28.hex_c1.Def_Development_AbelianVarietyTheory_Definitions_Divisors_PullData
import Theorems.hex_38.hex_f6.Thm_ReciprocityTheory_L2DbarEstimates_Y_b


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj IsLocalRing NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Geo.Tor
open scoped CategoryTheory.Obj
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory.PolDeg GlobalTheory.TChart
open GlobalTheory GlobalTheory.Mum
variable {R : Type} [CommRing R] [IsDomain R] [IsLocalRing R]
variable {Q : Data R} {W W' : (Sp R).Opens} {G : Over (Sp R)} [GrpObj G] [IsCommMonObj G] {P : LB (G2 G).left}
namespace GlobalTheory.Mum
namespace CanonOn
theorem _root_.solution (h : CanonOn Q W G P) : Canon Q G P := by
  obtain ⟨h₀, D', F, A', G', a, b, U', oA, oG, inc, pr, -, h⟩ := h
  exact ⟨h₀, D', F, A', G', a, b, U', oA, oG, inc, pr, h⟩
end CanonOn
end GlobalTheory.Mum
