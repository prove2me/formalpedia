-- Prove2me | solution 1 for P2M_GroundTheory_Heights__Heights_Kleiman_SectionsOverLocalization_graphRing_le_joinRing_7bcd3fd5bcbe
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-29T11:41:21.354983+00:00
-- url     : https://prove2.me/submissions/e3d7a712-5580-4eaa-ad5b-521d62b1c8f1

import Mathlib
import Definitions.hex_c6.hex_47.Def_GroundTheory_HeightsAndTheta_Heights_KleimanAmpleness_ImportsMoreTer
import Definitions.hex_db.hex_10.Def_GroundTheory_HeightsAndTheta_Heights_KleimanAmpleness_PTwinEqAmple
import Definitions.hex_9e.hex_7b.Def_GroundTheory_HeightsAndTheta_Heights_KleimanAmpleness_ChartRingOverOneBlockEqChartRing
import Theorems.hex_d8.hex_23.Thm_P2M_GroundTheory_Heights__Heights_Kleiman_SectionsOverLocalization_pairRing_le_joinRing_98fb0740cae5
import Theorems.hex_e0.hex_17.Thm_P2M_GroundTheory_Heights__Heights_Kleiman_SectionsOverLocalization_chartRing_le_pairRing_9466de900539
import Theorems.hex_aa.hex_33.Thm_P2M_GroundTheory_Heights__Heights_Kleiman_SectionsOverLocalization_graphRing_le_30817d1e8ae3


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
open ReciprocityTheory.ChartRestriction.G.ArakelovGeometry.KH (chartRingOver secOver)
noncomputable section
variable {S : Type} [CommRing S] {Ω : Type} [Field Ω] [Algebra S Ω]
variable {N N' m : ℕ}
variable {x' : Fin (N' + 1) → Ω} {x : Fin (N + 1) → Ω}
namespace GroundTheory.Heights₂.Heights.Kleiman.SectionsOverLocalization
theorem _root_.solution (s : Fin m → Ω) (i' : Fin (N' + 1)) {i : Fin (N + 1)} (hi : x i ≠ 0) (j : Fin m) :
    graphRing S x s i j ≤ joinRing S x' x s i' i j :=
  graphRing_le x s hi j _ ((chartRing_le_pairRing i' hi).trans (pairRing_le_joinRing s i' i j))
    fun b => Algebra.subset_adjoin ⟨⟨Sum.inr (Sum.inr ()), b⟩, rfl⟩
end GroundTheory.Heights₂.Heights.Kleiman.SectionsOverLocalization
