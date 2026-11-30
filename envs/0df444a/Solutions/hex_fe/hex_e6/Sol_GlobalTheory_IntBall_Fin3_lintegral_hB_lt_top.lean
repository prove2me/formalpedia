-- Prove2me | solution 1 for GlobalTheory.IntBall.Fin3.lintegral_hB_lt_top
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-29T20:22:46.379912+00:00
-- url     : https://prove2.me/submissions/56d9f0e2-e9dc-439e-8c56-3f448e69e661

import Mathlib
import Definitions.hex_18.hex_c5.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_NmatEqLowMat
import Definitions.hex_95.hex_f5.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_LintegralFintypeProdEqProd
import Definitions.hex_4e.hex_df.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LintegralCutoffGramBoundMixedBlockRankThreeLtTop
import Theorems.hex_82.hex_cf.Thm_GlobalTheory_IntBall_Fin3_measurable_dom
import Theorems.hex_66.hex_34.Thm_GlobalTheory_IntBall_Fin3_lintegral_dom_lt_top
import Theorems.hex_cc.hex_f7.Thm_GlobalTheory_IntBall_Fin3_hB_le
import Theorems.hex_ef.hex_dc.Thm_GlobalTheory_RestrMeas_lintegral_fintype_prod_eq_prod


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open ReciprocityTheory.ChartRestriction.G.FD MeasureTheory GlobalTheory.IntBall
open scoped ENNReal Matrix
open GlobalTheory GlobalTheory.IntBall GlobalTheory.IntBall.Fin3
namespace GlobalTheory.IntBall.Fin3
theorem _root_.solution : ∀ p0 : ℕ, (p0 = 1 ∨ p0 = 2) → ∫⁻ w : Low 3 → ℂ, hB p0 w < ⊤ := by
  intro p0 hp
  refine lt_of_le_of_lt (lintegral_mono fun w => hB_le p0 hp w) ?_
  have h := GlobalTheory.RestrMeas.lintegral_fintype_prod_eq_prod (E := fun _ : Low 3 => ℂ)
    (μ := fun _ => (volume : Measure ℂ)) (f := fun _ => dom) (fun _ => measurable_dom.aemeasurable)
  rw [volume_pi, h]
  exact ENNReal.prod_lt_top fun _ _ => lintegral_dom_lt_top
end GlobalTheory.IntBall.Fin3
