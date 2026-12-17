-- Prove2me | solution 1 for PositivityTheory.ResPlug.needs_of_resK
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-17T17:34:51.18049+00:00
-- url     : https://prove2.me/submissions/325d5e35-07b4-41d2-81fa-844099cab955

import Mathlib
import Definitions.hex_7c.hex_e9.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_ResKOfResolutionPrincipalisation
import Definitions.hex_89.hex_40.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SmoothOfRelativeDimensionOfIntegralKrullDimEqStatement
import Definitions.hex_0c.hex_2f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TopologicalKrullDimEqOfIsIsoRestrictStatement
import Definitions.hex_a7.hex_d9.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsSectionOfIsIsoRestrict
import Definitions.hex_32.hex_48.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsIdealSheafAwayFromP
import Definitions.hex_d8.hex_8d.Def_Development_AutomorphicSpectrum_Proofs_GlobalProofs_IsIntegralBlowupOfSmooth
import Definitions.hex_60.hex_3d.Def_Development_AbelianVarietyTheory_Proofs_CovolumeBounds_IsProjOverOfIsPullback
import Definitions.hex_9a.hex_f1.Def_Development_WeilBound_CoreStatements_ResolutionCharZero_WeakPair
import Theorems.hex_c8.hex_ea.Thm_PositivityTheory_ResPlug_princNeed_of_resW
import Theorems.hex_81.hex_55.Thm_PositivityTheory_ResPlug_weakResNeed_of_resW
import Theorems.hex_f7.hex_db.Thm_PositivityTheory_ResPlug_resW_of_resK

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
theorem _root_.solution (H : ResKStatement) : ResKStatement ∧ PrincNeed ∧ WeakResNeed :=
  ⟨H, princNeed_of_resW (resW_of_resK H), weakResNeed_of_resW (resW_of_resK H)⟩
end PositivityTheory.ResPlug
