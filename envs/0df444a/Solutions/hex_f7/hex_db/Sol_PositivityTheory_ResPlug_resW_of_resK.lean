-- Prove2me | solution 1 for PositivityTheory.ResPlug.resW_of_resK
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-17T16:44:53.212854+00:00
-- url     : https://prove2.me/submissions/496ee0c2-649a-4dd4-9bea-ee9a63d89b07

import Mathlib
import Definitions.hex_7c.hex_e9.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_ResKOfResolutionPrincipalisation
import Definitions.hex_89.hex_40.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SmoothOfRelativeDimensionOfIntegralKrullDimEqStatement
import Definitions.hex_0c.hex_2f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TopologicalKrullDimEqOfIsIsoRestrictStatement
import Definitions.hex_a7.hex_d9.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsSectionOfIsIsoRestrict
import Definitions.hex_32.hex_48.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsIdealSheafAwayFromP
import Definitions.hex_d8.hex_8d.Def_Development_AutomorphicSpectrum_Proofs_GlobalProofs_IsIntegralBlowupOfSmooth
import Definitions.hex_60.hex_3d.Def_Development_AbelianVarietyTheory_Proofs_CovolumeBounds_IsProjOverOfIsPullback
import Definitions.hex_9a.hex_f1.Def_Development_WeilBound_CoreStatements_ResolutionCharZero_WeakPair
import Theorems.hex_0a.hex_db.Thm_P2M_PositivityTheory_ResPlug_isProjOver_comp_closed__5efe01f517eb
import Theorems.hex_d8.hex_ff.Thm_GlobalTheory_AbLaw_SecKernel_Computes_refine
import Theorems.hex_44.hex_c8.Thm_GlobalTheory_ProjSpace_isProjOver_pullback_str
import Theorems.hex_00.hex_fc.Thm_GlobalTheory_Retract_smooth
import Theorems.hex_a0.hex_3b.Thm_GlobalTheory_UnivPol_smooth
import Theorems.hex_fd.hex_b8.Thm_GlobalTheory_ZH_TestMap_smooth
import Theorems.hex_29.hex_3e.Thm_GlobalTheory_ZH_TwSec_Cob_refine
import Theorems.hex_0b.hex_ba.Thm_ReciprocityTheory_L2DbarEstimates_Holo_smooth


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open AlgebraicGeometry CategoryTheory Limits TopologicalSpace
open ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.Geo.ResK ReciprocityTheory.AnForm.R
open PositivityTheory PositivityTheory.ResPlug
open GlobalTheory.CompanionTheory.Hypotheses₂ GlobalTheory.CompanionTheory.Hypotheses₂.ResKSide
namespace PositivityTheory.ResPlug
theorem _root_.solution (H : ResKStatement) : ResW := by
  intro K _ _ M D X i U hin
  obtain ⟨r, X', j, f, hj, e, hD, hiso, hd, -⟩ := H K M D X i U hin
  refine ⟨X', f, ?_, hD.smooth D _, hiso, hd⟩
  rw [reassoc_of% e]
  exact isProjOver_comp_closed' j (GlobalTheory.ProjSpace.isProjOver_pullback_str K M r)
end PositivityTheory.ResPlug
