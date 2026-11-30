-- Prove2me | solution 1 for PositivityTheory.RgUd.AB.Pf.thmB
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-29T20:47:02.442626+00:00
-- url     : https://prove2.me/submissions/314190f6-4000-4c20-b594-34c6f3da5c8d

import Definitions.hex_a3.hex_2c.Def_Development_WeilBound_RepresentationTheoryGL_UnitaryDualProof_TraceDistributionsGL_PhiIndep
import Definitions.hex_0d.hex_64.Def_Development_WeilBound_RepresentationTheoryGL_GenericUnitaryGL_WhittakerCuspidal_UnipBEqUnipotent
import Definitions.hex_1e.hex_d7.Def_Development_WeilBound_CoreStatements_TemperedRepresentationTheory_BernsteinZelevinskyGL_TopAdm
import Definitions.hex_7a.hex_9f.Def_Development_WeilBound_RepresentationTheoryGL_UnitaryDualProof_TraceDistributionsGL_FormTraceDistrGL
import Theorems.hex_4e.hex_05.Thm_PositivityTheory_RgUd_AB_Pf_formTraceDistrGL
import Theorems.hex_7d.hex_3a.Thm_PositivityTheory_RgUd_AB_Pf_theoremA_of_thmA
import Theorems.hex_6d.hex_86.Thm_PositivityTheory_RgUd_AB_Pf_thmB_of_kirillov
import Theorems.hex_54.hex_58.Thm_P2M_PositivityTheory_PfBern_Unit_kirillovForm_of_theoremA__97179c75635a


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GroundTheory.Automorphic GroundTheory.Automorphic.HeckeAlgebra GroundTheory.Automorphic.ContragredientTranspose
  GroundTheory.Automorphic.Whittaker MeasureTheory PositivityTheory.PfBern.Unit
open PositivityTheory PositivityTheory.RgUd PositivityTheory.RgUd.AB PositivityTheory.RgUd.AB.Pf
variable (k : Type) [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k]
namespace PositivityTheory.RgUd.AB.Pf
theorem _root_.solution (hA : PositivityTheory.RgUd.ThmA k) : PositivityTheory.RgUd.ThmB k :=
  thmB_of_kirillov k (kirillovForm_of_theoremA' k (theoremA_of_thmA k hA) (formTraceDistrGL k))
end PositivityTheory.RgUd.AB.Pf
