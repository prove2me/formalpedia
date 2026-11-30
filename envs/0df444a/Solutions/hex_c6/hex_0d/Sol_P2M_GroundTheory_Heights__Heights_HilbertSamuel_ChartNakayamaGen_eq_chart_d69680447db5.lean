-- Prove2me | solution 1 for P2M_GroundTheory_Heights__Heights_HilbertSamuel_ChartNakayamaGen_eq_chart_d69680447db5
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-29T11:46:10.166133+00:00
-- url     : https://prove2.me/submissions/158a4fb7-89b5-46e7-87c5-3165eb5a0816

import Mathlib
import Definitions.hex_4f.hex_c7.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_PGenTwistGenerated
import Definitions.hex_12.hex_36.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_PGenSESStep
import Definitions.hex_27.hex_1e.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_PChartNakayamaGenAgree
import Theorems.hex_18.hex_12.Thm_GroundTheory_Arith_SchemeCoh_ProjTwist_ext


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
noncomputable section
open GroundTheory.Heights₂.Heights.HilbertSamuel.ChartNakayamaGen
set_option linter.unusedSectionVars false
variable {S : Type} [CommRing S] {K : Type} [Fintype K] [LinearOrder K] {ι : K → Type}
  [∀ k, Fintype (ι k)] [∀ k, LinearOrder (ι k)]
namespace GroundTheory.Heights₂.Heights.HilbertSamuel.ChartNakayamaGen
theorem _root_.solution (J : KH.Cell K ι 0) : J = chart (fun k => (J.2.1 k).choose) := by
  apply Subtype.ext
  funext k
  have h0 : (J.1 k).card - 1 = 0 := (Finset.sum_eq_zero_iff.mp J.2.2) k (Finset.mem_univ k)
  have h1 : (J.1 k).card = 1 := by have := Finset.card_pos.mpr (J.2.1 k); omega
  obtain ⟨a, ha⟩ := Finset.card_eq_one.mp h1
  have hc : (J.2.1 k).choose ∈ J.1 k := (J.2.1 k).choose_spec
  show J.1 k = {(J.2.1 k).choose}
  generalize (J.2.1 k).choose = x at hc ⊢
  rw [ha, Finset.mem_singleton] at hc
  rw [ha, hc]
end GroundTheory.Heights₂.Heights.HilbertSamuel.ChartNakayamaGen
