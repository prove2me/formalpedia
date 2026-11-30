-- Prove2me | solution 1 for GlobalTheory.UPel.HT.EtLev.wSub_zero
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-29T22:40:21.219102+00:00
-- url     : https://prove2.me/submissions/e61dcbb8-2f6e-4c37-bab3-82044b66879f

import Mathlib
import Definitions.hex_26.hex_04.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsEtPlace
import Definitions.hex_a4.hex_cc.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsEtLevZero

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.UPel GlobalTheory.UPel.HT GlobalTheory.UPel.HT.EtLev
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor GlobalTheory.UPel.HT
variable {p : ℕ} [Fact p.Prime] {D : Datum p} {R : Type} [CommRing R] {S : Scheme.{0}}
namespace GlobalTheory.UPel.HT.EtLev
theorem _root_.solution (D : Datum p) (w0 : Ideal (𝓞 D.F)) : wSub D w0 0 = ⊤ := by
  refine eq_top_iff.2 fun z _ => Submodule.subset_span ⟨1, by simp, z, by simp⟩
end GlobalTheory.UPel.HT.EtLev
