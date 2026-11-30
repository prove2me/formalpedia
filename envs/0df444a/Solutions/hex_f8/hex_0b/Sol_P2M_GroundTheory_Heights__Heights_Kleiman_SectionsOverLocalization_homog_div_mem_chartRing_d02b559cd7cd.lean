-- Prove2me | solution 1 for P2M_GroundTheory_Heights__Heights_Kleiman_SectionsOverLocalization_homog_div_mem_chartRing_d02b559cd7cd
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-29T11:41:24.099939+00:00
-- url     : https://prove2.me/submissions/2adefc2a-c7d0-4d38-bd8b-68af78de2ded

import Mathlib
import Definitions.hex_2c.hex_41.Def_GroundTheory_HeightsAndTheta_Heights_KleimanAmpleness_PBundlePair
import Definitions.hex_ba.hex_ad.Def_GroundTheory_HeightsAndTheta_Heights_KleimanAmpleness_ChartRingOverOneBlockBase
import Definitions.hex_23.hex_82.Def_GroundTheory_HeightsAndTheta_Heights_KleimanAmpleness_ExistsSumEqOneOfMulEqOne
import Definitions.hex_b8.hex_3c.Def_GroundTheory_HeightsAndTheta_Heights_KleimanAmpleness_PChartSecGen

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
open GroundTheory GroundTheory.Heights₂ GroundTheory.Heights₂.Heights GroundTheory.Heights₂.Heights.Kleiman GroundTheory.Heights₂.Heights.Kleiman.SectionsOverLocalization
open MvPolynomial
open ReciprocityTheory.ChartRestriction.G.ArakelovGeometry.KH (chartRingOver secOver GeneratesOver)
noncomputable section
variable {S : Type} [CommRing S] {Ω : Type} [Field Ω] [Algebra S Ω] {N : ℕ} {x : Fin (N + 1) → Ω}
namespace GroundTheory.Heights₂.Heights.Kleiman.SectionsOverLocalization
theorem _root_.solution (x : Fin (N + 1) → Ω) {g : Kleiman.Poly S N} {m : ℕ}
    (hg : g.IsHomogeneous m) (i : Fin (N + 1)) :
    aeval x g / x i ^ m ∈ ReciprocityTheory.ChartRestriction.G.Geo.chartRing S x i := by
  rw [← Kleiman.aeval_div_of_isHomogeneous hg i, ReciprocityTheory.ChartRestriction.G.Geo.chartRing,
    Algebra.adjoin_range_eq_range_aeval]
  exact ⟨g, rfl⟩
end GroundTheory.Heights₂.Heights.Kleiman.SectionsOverLocalization
