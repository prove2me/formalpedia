-- Prove2me | solution 1 for PositivityTheory.Xgp.W.hasVal_valAt
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-29T17:52:16.076216+00:00
-- url     : https://prove2.me/submissions/ec399575-2b61-47dd-8216-92c16b6725d1

import Mathlib
import Definitions.hex_d9.hex_70.Def_Development_AutomorphicSpectrum_Definitions_MetricPeriods_Pull1
import Definitions.hex_99.hex_f2.Def_Development_AutomorphicSpectrum_Definitions_MetricPeriods_IsPeriodOn
import Definitions.hex_32.hex_0f.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_FlagModelBaseProjectionPoints
import Definitions.hex_21.hex_c4.Def_Development_WeilBound_CoreStatements_PluriharmonicCharts_MCoordIdealLeOfHomog
import Theorems.hex_1f.hex_03.Thm_PositivityTheory_Xgp_W_IsPt_aeval_ne
import Theorems.hex_34.hex_c6.Thm_PositivityTheory_Xgp_W_exists_hasVal_of_regAt
import Theorems.hex_b4.hex_1c.Thm_PositivityTheory_Xgp_W_eval_map_eq_aeval
import Theorems.hex_9a.hex_30.Thm_PositivityTheory_Xgp_W_isPt_iff_mem_mcPts
import Theorems.hex_3f.hex_44.Thm_P2M_GroundTheory_Heights__Heights_LowerBoundFree_valAt_eq_31bc992f98c6


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MvPolynomial Matrix ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.AI.I1 ReciprocityTheory.ChartRestriction.G.AI.I4 GlobalTheory.CompanionTheory.Ar.PB GroundTheory.Heights₂.Heights GroundTheory.Heights₂.Heights.LowerBoundFree
open scoped Classical
noncomputable section
set_option linter.unusedSectionVars false
open PositivityTheory PositivityTheory.Xgp PositivityTheory.Xgp.W
variable {K : Type} [Fintype K] {ι : K → Type} [∀ k, Fintype (ι k)] {Φ : Type} [Field Φ] {L : Type} [Field L]
variable {y : (Σ k, ι k) → Φ} {z : (Σ k, ι k) → L}
namespace PositivityTheory.Xgp.W
theorem _root_.solution {z : (Σ k, ι k) → ℂ} (hz : IsPt y z) {s : Φ} (hs : RegAt y (mCoordIdeal z) s) :
    HasVal y z s (valAt y s z) := by
  obtain ⟨v, d, g, h, hg, hh, h0, e, ev⟩ := exists_hasVal_of_regAt hs
  have : IsValueAt y s z v := ⟨d, g, h, hg, hh, hz.aeval_ne hh h0, e, by rwa [eval_map_eq_aeval], by
    rw [eval_map_eq_aeval, eval_map_eq_aeval, ev, mul_div_cancel_right₀ _ h0]⟩
  rw [valAt_eq (isPt_iff_mem_mcPts.1 hz) this]
  exact ⟨d, g, h, hg, hh, h0, e, ev⟩
end PositivityTheory.Xgp.W
