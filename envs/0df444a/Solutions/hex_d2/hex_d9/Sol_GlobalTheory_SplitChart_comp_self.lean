-- Prove2me | solution 1 for GlobalTheory.SplitChart.comp_self
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-12-03T08:16:43.923969+00:00
-- url     : https://prove2.me/submissions/7e0978b2-c56c-4a35-b16c-a6a3efba809e

import Mathlib
import Definitions.hex_ae.hex_f9.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_IsIntOv
import Definitions.hex_09.hex_8c.Def_Development_AbelianVarietyTheory_Proofs_SiegelThetaTransformation_ExistsSplitIdempotentsOfRelTraceOneModTwo
import Definitions.hex_5e.hex_44.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_ExistsPlaceChartOfSplitIdempotent
import Theorems.hex_dd.hex_f8.Thm_GlobalTheory_SplitChart_comp_apply
import Theorems.hex_0b.hex_87.Thm_P2M_GlobalTheory_IdemModTwo_SplitAt_one_mul__38c5e94293ed
import Theorems.hex_0f.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_IsGrpPullback_comp


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta Formalism.L2.NTheta Formalism.IndefR.Datum IsDedekindDomain NumberField Matrix GlobalTheory.SplitHecke
open scoped TensorProduct
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory GlobalTheory.SplitChart
open GlobalTheory.IdemModTwo GlobalTheory.SplitIdem
variable {D : D7} {v : HeightOneSpectrum (𝓞 D.host.F)} {e : AE D}
namespace GlobalTheory.SplitChart
theorem _root_.solution (he : SplitAt D v e) : comp he e = 1 := by
  rw [comp_apply, sc_eq he (α := 1) (by rw [he.one_mul', he.1]), map_one]
end GlobalTheory.SplitChart
