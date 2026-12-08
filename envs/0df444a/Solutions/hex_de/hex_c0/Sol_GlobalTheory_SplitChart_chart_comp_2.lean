-- Prove2me | solution 2 for GlobalTheory.SplitChart.chart_comp
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-12-08T00:51:45.183263+00:00
-- url     : https://prove2.me/submissions/f64136ac-87e3-4be8-a80b-ee78896f444e

import Mathlib
import Definitions.hex_ae.hex_f9.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_IsIntOv
import Definitions.hex_09.hex_8c.Def_Development_AbelianVarietyTheory_Proofs_SiegelThetaTransformation_ExistsSplitIdempotentsOfRelTraceOneModTwo
import Definitions.hex_5e.hex_44.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_ExistsPlaceChartOfSplitIdempotent
import Theorems.hex_dd.hex_f8.Thm_GlobalTheory_SplitChart_comp_apply
import Theorems.hex_34.hex_c5.Thm_GlobalTheory_SplitChart_comp_fj
import Theorems.hex_d2.hex_d9.Thm_GlobalTheory_SplitChart_comp_self
import Theorems.hex_4d.hex_86.Thm_GlobalTheory_SplitChart_comp_algebraMap
import Theorems.hex_c0.hex_27.Thm_GlobalTheory_SplitChart_comp_mem
import Theorems.hex_1a.hex_a8.Thm_GlobalTheory_SplitChart_finPart_mem
import Theorems.hex_f6.hex_58.Thm_Formalism_MainNotions_G_KapIDef_mem
import Theorems.hex_8a.hex_8d.Thm_GlobalTheory_IdemModTwo_SplitAt_mem
import Theorems.hex_41.hex_f2.Thm_GlobalTheory_IdemModTwo_fj_mul_mem
import Theorems.hex_e8.hex_9c.Thm_GlobalTheory_IdemModTwo_inF_finPart
import Theorems.hex_e7.hex_49.Thm_GlobalTheory_IdemModTwo_inF_mem
import Theorems.hex_62.hex_f9.Thm_GlobalTheory_IdemModTwo_singleV_sub
import Theorems.hex_b7.hex_8a.Thm_GlobalTheory_LatVac_evalV_singleV_same
import Theorems.hex_b6.hex_76.Thm_GlobalTheory_SplitHecke_isInt_Ov
import Theorems.hex_9c.hex_18.Thm_GlobalTheory_SplitIdem_singleV_mem_intAf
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
theorem _root_.solution (he : SplitAt D v e) : Chart e v (comp he) := by
  refine ⟨fun a => ⟨fj D (singleV D.host.F v a), by rw [comp_fj, evalV_singleV_same]⟩, fun a => ⟨fun h => ?_, fun h => ?_⟩,
    comp_algebraMap he, fun a => ⟨fun h => ?_, fun h => ?_⟩⟩
  · have h0 : singleV D.host.F v 0 = 0 := by
      rw [← sub_self (0 : Fv D.host.F v), singleV_sub, sub_self]
    rw [sc_spec he, ← comp_apply, h, h0, map_zero, zero_mul]
  · rw [← one_mul (comp he a), ← comp_self he, ← map_mul, h, map_zero]
  · have h1 := comp_mem he (inF_mem h)
    rw [inF_finPart, ← mul_assoc, he.one_mul', map_mul, comp_self, one_mul] at h1
    exact isInt_Ov.2 h1
  · rw [sc_spec he]
    exact finPart_mem (fj_mul_mem (singleV_mem_intAf D.host.F v ⟨_, isInt_Ov.1 h⟩) he.mem)
end GlobalTheory.SplitChart
