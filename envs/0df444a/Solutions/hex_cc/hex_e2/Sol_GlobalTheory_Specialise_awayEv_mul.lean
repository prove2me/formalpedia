-- Prove2me | solution 1 for GlobalTheory.Specialise.awayEv_mul
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-29T04:31:53.939132+00:00
-- url     : https://prove2.me/submissions/b613eb94-08d4-46a1-b4c0-32f76fac8f00

import Mathlib
import Definitions.hex_21.hex_f8.Def_Development_AbelianVarietyTheory_Definitions_ThetaMetrics_MemRangeCompIffOfIsClosedImmersion
import Definitions.hex_2d.hex_97.Def_Development_AbelianVarietyTheory_Proofs_ThetaShiftProofs_PolarizedAbelianEmbeddingBySections
import Definitions.hex_2b.hex_32.Def_Development_AbelianVarietyTheory_Proofs_ThetaShiftProofs_ExistsUniqueSpecializes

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
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits MonoidalCategory CartesianMonoidalCategory
  TopologicalSpace
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Geo.Tor
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory GlobalTheory.Specialise
open GlobalTheory.Points GlobalTheory.AmpleSpan
variable {R K C : Type} [CommRing R] [Field K] [Field C] {i : R →+* K}
namespace GlobalTheory.Specialise
theorem _root_.solution (hi : Function.Injective i) (ev : R →+* C) {r : R} (hr : ev r ≠ 0) {z : awayRing i r} {a s : R}
    (h : (z : K) * i s = i a) : awayEv hi ev hr z * ev s = ev a := by
  rw [← awayEv_toAway hi ev hr a, ← awayEv_toAway hi ev hr s, ← map_mul]
  exact congrArg _ (Subtype.ext h)
end GlobalTheory.Specialise
