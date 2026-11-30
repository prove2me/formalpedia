-- Prove2me | solution 1 for GlobalTheory.FlagMod.initSpan_mono
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-29T16:42:17.182314+00:00
-- url     : https://prove2.me/submissions/09e16237-cea0-4d67-8d34-6da11a2cf1a9

import Mathlib
import Definitions.hex_40.hex_64.Def_Development_AbelianVarietyTheory_Definitions_Divisors_ExistsChartOfIsLocalRing
import Definitions.hex_8c.hex_a0.Def_Development_AbelianVarietyTheory_Definitions_Divisors_ExistsUniqueSubMemInitSpan

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.FlagMod
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor Formalism.L2.Pj GlobalTheory.Reg
open ReciprocityTheory.ChartRestriction.G.PullbackSections (TanM tv mkT tanM_ext tv_mem actR)
attribute [local instance] Over.cartesianMonoidalCategory
variable {R : Type} [CommRing R] {m : ℕ}
variable {N : Type} [AddCommGroup N] [Module R N]
namespace GlobalTheory.FlagMod
theorem _root_.solution (v : Fin m → N) {i i' : ℕ} (h : i ≤ i') : initSpan R v i ≤ initSpan R v i' :=
  Submodule.span_mono (Set.image_mono fun _ hj => lt_of_lt_of_le hj h)
end GlobalTheory.FlagMod
