-- Prove2me | solution 1 for P2M_GroundTheory_Heights__Heights_HilbertSamuel_VeroneseMonoBasis_sec_x_eq_3ee2006ad68c
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-28T15:35:54.584054+00:00
-- url     : https://prove2.me/submissions/75c7cfcb-ad8e-498a-aaeb-b9f2ad4fd9b5

import Mathlib
import Definitions.hex_9b.hex_29.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_StatementsVeroneseChiParts
import Definitions.hex_ba.hex_ec.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_PVeroneseGenDeg
import Definitions.hex_76.hex_29.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ArakelovGeometry_CSandwichStE
import Definitions.hex_56.hex_a3.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_PVeroneseMonoBasis
import Theorems.hex_93.hex_5a.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_SectionsRank_sec_eq_span_6d92aaae0ff0
import Theorems.hex_07.hex_12.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_VeroneseGenDeg_range_alt_0456dbca98c6


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
open GroundTheory GroundTheory.Heights₂ GroundTheory.Heights₂.Heights GroundTheory.Heights₂.Heights.HilbertSamuel
open MvPolynomial ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.ArakelovGeometry
open scoped Pointwise
noncomputable section
open GroundTheory.Heights₂.Heights.HilbertSamuel.VeroneseMonoBasis
namespace GroundTheory.Heights₂.Heights.HilbertSamuel.VeroneseMonoBasis
theorem _root_.solution (D n : ℕ) : sec ℤ (Veronese.x D) n = sec ℤ (Veronese.t D) (2 * n) := by
  rw [SectionsRank.sec_eq_span, SectionsRank.sec_eq_span, VeroneseGenDeg.range_alt, ← pow_mul]
end GroundTheory.Heights₂.Heights.HilbertSamuel.VeroneseMonoBasis
