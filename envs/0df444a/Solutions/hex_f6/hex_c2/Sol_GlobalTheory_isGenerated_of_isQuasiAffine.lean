-- Prove2me | solution 1 for GlobalTheory.isGenerated_of_isQuasiAffine
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-03T05:30:07.090418+00:00
-- url     : https://prove2.me/submissions/fcff13e2-9265-4567-9236-b502b7d2a172

import Mathlib
import Definitions.hex_f9.hex_91.Def_Development_AbelianVarietyTheory_Definitions_ThetaMetrics_ExistsSecNonzeroLocusEqBasicOpen
import Definitions.hex_6c.hex_e0.Def_Development_AbelianVarietyTheory_Definitions_ThetaMetrics_TwistingSheafOneChartEqPreimageStandardChart
import Definitions.hex_d2.hex_db.Def_Development_AbelianVarietyTheory_Definitions_ThetaMetrics_IsAmpleLBOfRelAmpleOfIsAffine
import Theorems.hex_7d.hex_6f.Thm_GlobalTheory_isGenerated_iff_forall
import Theorems.hex_e9.hex_d2.Thm_GlobalTheory_exists_sec_nonzeroLocus_eq_basicOpen
import Theorems.hex_20.hex_83.Thm_ReciprocityTheory_AnForm_R_exists_chart
import Theorems.hex_78.hex_44.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_exists_chart


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory
open AlgebraicGeometry CategoryTheory TopologicalSpace Opposite
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Geo.Tor
variable {X Y : Scheme.{0}}
variable {L M : LB X}
namespace GlobalTheory
theorem _root_.solution [X.IsQuasiAffine] (hL : L.IsLB) : IsGenerated L := by
  refine isGenerated_iff_forall.2 fun x => ?_
  obtain ⟨k, hk⟩ := exists_chart hL x
  obtain ⟨_, ⟨r, -, rfl⟩, hx, hle⟩ := Opens.isBasis_iff_nbhd.1 (Scheme.IsQuasiAffine.isBasis_basicOpen X) hk
  obtain ⟨u, hu⟩ := exists_sec_nonzeroLocus_eq_basicOpen hL r k hle
  exact ⟨u, hu.ge hx⟩
end GlobalTheory
