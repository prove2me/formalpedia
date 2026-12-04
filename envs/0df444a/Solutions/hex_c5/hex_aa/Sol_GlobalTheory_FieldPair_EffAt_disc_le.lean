-- Prove2me | solution 1 for GlobalTheory.FieldPair.EffAt.disc_le
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-04T10:15:03.129142+00:00
-- url     : https://prove2.me/submissions/2306227d-2b27-4a1e-8641-607757fd79ae

import Mathlib
import Definitions.hex_b8.hex_ba.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__IsLogCanonicalMultipleCanonical_ba147a4b1805030e
import Definitions.hex_10.hex_5c.Def_Development_AbelianVarietyTheory_Definitions_Divisors_ExistsIsLocModelIsPrimeOf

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
open CategoryTheory AlgebraicGeometry TopologicalSpace
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open ReciprocityTheory.ChartRestriction.G.DVR.FlatBC (algX)
open GlobalTheory.Cartier GlobalTheory.TopForm GlobalTheory.Discrepancy
open GlobalTheory GlobalTheory.FieldPair
variable {k K : Type} [Field k] [Field K]
attribute [instance] Place.dvr
variable {c : k →+* K} {n : ℕ} {R R' : Subring K} {η : Forms c n} {φ : K →₀ ℚ}
namespace GlobalTheory.FieldPair
namespace EffAt
theorem _root_.solution (h : EffAt c n R η φ) {E : Place c} (hE : E.IsPrimeOf R) :
    E.disc η φ ≤ 0 := h.2.2 E hE
end EffAt
end GlobalTheory.FieldPair
