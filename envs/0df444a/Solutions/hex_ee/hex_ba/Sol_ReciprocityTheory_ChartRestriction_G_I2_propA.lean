-- Prove2me | solution 1 for ReciprocityTheory.ChartRestriction.G.I2.propA
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-03T15:54:30.618567+00:00
-- url     : https://prove2.me/submissions/de2258fe-26e0-476e-9d59-9c652db797dd

import Definitions.hex_d7.hex_66.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_SquareIntegrability_GCauchyStatement
import Definitions.hex_3e.hex_35.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_SquareIntegrability_PropASt
import Definitions.hex_37.hex_f7.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_SquareIntegrability_GaussianTailBound
import Definitions.hex_ad.hex_9c.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_SquareIntegrability_CardSupportLeAndSumTwoPowLe
import Definitions.hex_cc.hex_04.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_SquareIntegrability_PropAC
import Definitions.hex_ae.hex_81.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_SquareIntegrability_PaThDiffLe
import Theorems.hex_09.hex_b8.Thm_ReciprocityTheory_ChartRestriction_G_I2_propA_core
import Theorems.hex_24.hex_78.Thm_ReciprocityTheory_ChartRestriction_G_I2_gaussianInner_self
import Theorems.hex_27.hex_8c.Thm_ReciprocityTheory_ChartRestriction_G_I2_mem_paS
import Theorems.hex_3a.hex_cb.Thm_ReciprocityTheory_ChartRestriction_G_I2_paPF_mem_paPoly
import Theorems.hex_4f.hex_6d.Thm_ReciprocityTheory_ChartRestriction_G_I2_paW_pos


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open ReciprocityTheory ReciprocityTheory.ChartRestriction ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.I2
open MeasureTheory Complex
noncomputable section
namespace ReciprocityTheory.ChartRestriction.G.I2
theorem _root_.solution (hP : Ext.PackingCount) (hA : Ext.GaussianTailBound) : PropAStatement := by
  intro ι _ Y q c R0 hq hCoc hR0 hlat h270 h90 p hp
  obtain ⟨β, hβ, hjet, hl2⟩ := propA_core hP hA Y hq hR0 hCoc hlat h270 h90 (paPF_mem_paPoly hp)
  refine ⟨β, hβ, fun α hα => hjet α (mem_paS.2 hα), ?_⟩
  rw [gaussianInner_self q (paPF p), Complex.ofReal_re] at hl2
  have hnn : 0 ≤ ∫ v, ‖paPF p v‖ ^ 2 * paW q v :=
    integral_nonneg fun v => mul_nonneg (sq_nonneg _) (paW_pos q v).le
  calc Y.l2 q β ≤ 2 * ∫ v, ‖paPF p v‖ ^ 2 * paW q v := hl2
    _ ≤ 6 * ∫ v, ‖paPF p v‖ ^ 2 * paW q v := by linarith
    _ = _ := rfl
end ReciprocityTheory.ChartRestriction.G.I2
