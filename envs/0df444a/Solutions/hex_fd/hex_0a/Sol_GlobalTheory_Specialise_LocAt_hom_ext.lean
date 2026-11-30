-- Prove2me | solution 1 for GlobalTheory.Specialise.LocAt.hom_ext
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-28T10:58:34.044696+00:00
-- url     : https://prove2.me/submissions/a9642a15-6c61-49b0-9c90-9be5946eb0ac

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
namespace LocAt
theorem _root_.solution {ev : R →+* C} {T : Type} [CommRing T] {g g' : LocAt ev →+* T}
    (h : ∀ a, g (algebraMap R _ a) = g' (algebraMap R _ a)) : g = g' :=
  IsLocalization.ringHom_ext (RingHom.ker ev).primeCompl (RingHom.ext h)
end LocAt
end GlobalTheory.Specialise
