-- Prove2me | solution 1 for PositivityTheory.RgFd.nd_finrank
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-04T03:09:33.634606+00:00
-- url     : https://prove2.me/submissions/865b5aea-dd9c-48d6-8b2d-29eecd2678da

import Definitions.hex_ab.hex_62.Def_Development_WeilBound_RepresentationTheoryGL_FormalDegree_FormalDegreeHilbert_HlamStable
import Definitions.hex_a7.hex_85.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_FormalDegree_IntMuCD
import Definitions.hex_62.hex_ef.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_FormalDegree_RhoNSubNab
import Definitions.hex_94.hex_ba.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_FormalDegree_KSchur
import Definitions.hex_ee.hex_17.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_FormalDegree_HaarMirror
import Definitions.hex_39.hex_70.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_CasimirCoefficients_ToMKMulInv
import Definitions.hex_e0.hex_e4.Def_Development_WeilBound_RepresentationTheoryGL_FormalDegree_FormalDegreeHilbert_OperatorNormSigns_NormDef
import Theorems.hex_c0.hex_eb.Thm_CompanionTheory_RgFd_nd_finrank
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Finset MeasureTheory Matrix
open scoped InnerProductSpace
open PositivityTheory PositivityTheory.RgFd
open ReciprocityTheory.ChartRestriction.DS ReciprocityTheory.ChartRestriction.DS.S7
variable {n : ℕ}
theorem solution {ε : Fin n → Bool} (hq : q0 ε = 0) {lam : Fin n → ℝ} (hl : StrictAnti lam)
    (T : KType ε (lowK ε lam)) : (Module.finrank ℂ T.V : ℝ) = dimVlam lam := by
  exact CompanionTheory.RgFd.nd_finrank hq hl T
