-- Prove2me | solution 1 for GlobalTheory.DivLead.main
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-29T03:53:57.108034+00:00
-- url     : https://prove2.me/submissions/7dd01223-c246-4da7-9e1d-e4a8f99b4817

import Mathlib
import Definitions.hex_82.hex_4c.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ArakelovVolumes_UpperBounds_WeightFunctionOnFrames
import Definitions.hex_0c.hex_b2.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_FundamentalDomains_CuspidalExponentialDecay
import Definitions.hex_ba.hex_db.Def_Development_AbelianVarietyTheory_Proofs_TorusHaarMeasure_NmatZeroMemBor
import Definitions.hex_16.hex_93.Def_Development_AbelianVarietyTheory_Proofs_TorusHaarMeasure_NormLeOfDet
import Definitions.hex_30.hex_b6.Def_Development_AbelianVarietyTheory_Proofs_TorusHaarMeasure_ContinuousOnLeadM
import Theorems.hex_bf.hex_82.Thm_GlobalTheory_DivLead_continuousOn_leadM
import Theorems.hex_04.hex_d3.Thm_GlobalTheory_LeadJets_main
import Theorems.hex_01.hex_f9.Thm_GlobalTheory_vanS_of_isBigO
import Theorems.hex_c4.hex_5d.Thm_ReciprocityTheory_L2DbarEstimates_Ck_sub
import Theorems.hex_73.hex_89.Thm_ReciprocityTheory_L2DbarEstimates_Holo_sub
import Theorems.hex_9e.hex_89.Thm_ReciprocityTheory_L2DbarEstimates_Smooth_sub
import Theorems.hex_1e.hex_ff.Thm_ReciprocityTheory_L2DbarEstimates_WeakAdj_sub


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField ReciprocityTheory.ChartRestriction.G.FD ReciprocityTheory.ChartRestriction.G.AR ReciprocityTheory.ChartRestriction.G.AR.Inst ReciprocityTheory.ChartRestriction.G.AR.Up ReciprocityTheory.L2DbarEstimates MeasureTheory Topology
open scoped ContDiff ENNReal Matrix
open GlobalTheory GlobalTheory.DivLead
variable {E : Type} [Field E] [NumberField E] [IsCMField E]
namespace GlobalTheory.DivLead
theorem _root_.solution : DivLeadStatement (E := E) := by
  intro r X Xa Fl δ t ht hb f hf
  obtain ⟨cc, hcc⟩ := GlobalTheory.LeadJets.main r X Xa Fl Xa.Fp Xa.T (Xa.T - nd X) δ (by omega) t ht hb f hf
  refine ⟨cc, GlobalTheory.vanS_of_isBigO r X Xa Fl _ _ ?_ hcc⟩
  exact hf.1.continuousOn.sub (continuousOn_leadM X
    (fun k => (Fl.s_van k).1.1.1.1.continuousOn) Fl.weightForm_vanishes.1.1.1.1.continuousOn
    (fun k => (ht k).1.continuousOn) _ _ cc)
end GlobalTheory.DivLead
