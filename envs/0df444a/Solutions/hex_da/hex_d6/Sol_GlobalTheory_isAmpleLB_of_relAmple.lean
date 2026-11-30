-- Prove2me | solution 1 for GlobalTheory.isAmpleLB_of_relAmple
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-28T03:44:04.608667+00:00
-- url     : https://prove2.me/submissions/5bb53bbc-65fd-4942-9056-17021871f8fe

import Mathlib
import Definitions.hex_f9.hex_91.Def_Development_AbelianVarietyTheory_Definitions_ThetaMetrics_ExistsSecNonzeroLocusEqBasicOpen
import Definitions.hex_6c.hex_e0.Def_Development_AbelianVarietyTheory_Definitions_ThetaMetrics_TwistingSheafOneChartEqPreimageStandardChart
import Definitions.hex_d2.hex_db.Def_Development_AbelianVarietyTheory_Definitions_ThetaMetrics_IsAmpleLBOfRelAmpleOfIsAffine
import Theorems.hex_e1.hex_3c.Thm_GlobalTheory_nonzeroLocus_secOfFinPow
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm
import Theorems.hex_1b.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_trans
import Theorems.hex_a9.hex_70.Thm_ReciprocityTheory_ChartRestriction_G_Semi_LB_isLB_pull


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
theorem _root_.solution {S : Scheme.{0}} (A : Over S) {L : LB A.left} (hL : L.IsLB) (h : RelAmple A L)
    (U : S.Opens) (hU : IsAffineOpen U) : IsAmpleLB (L.pull (A.hom ⁻¹ᵁ U).ι) := by
  obtain ⟨N, hN, K, s, hs, ha⟩ := h U hU
  have e : ∀ i, nonzeroLocus (secOfFinPow (s i)) = nonzeroLocus (s i) := fun i => nonzeroLocus_secOfFinPow hN (s i)
  exact isAmpleLB_of_cover (LB.isLB_pull hL _) hN (fun i => secOfFinPow (s i)) ((iSup_congr e).trans hs)
    fun i => (e i).symm ▸ (ha i).1
end GlobalTheory
