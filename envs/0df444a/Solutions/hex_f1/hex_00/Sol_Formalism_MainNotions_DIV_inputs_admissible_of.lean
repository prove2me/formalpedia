-- Prove2me | solution 1 for Formalism.MainNotions.DIV.inputs_admissible_of
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-28T22:49:44.03063+00:00
-- url     : https://prove2.me/submissions/9122bd36-b34b-4358-b553-2c6dd5cbf6ff

import Mathlib
import Definitions.hex_39.hex_7e.Def_Formalism_SharpRestriction_Divisibility_LiftErrorLocal
import Definitions.hex_51.hex_44.Def_Formalism_SharpRestriction_Divisibility_ThetaNormsAndLinks
import Definitions.hex_26.hex_53.Def_Formalism_SharpRestriction_Divisibility_FamilyThetaDenominatorValues
import Definitions.hex_09.hex_6e.Def_Formalism_SharpRestriction_Divisibility_BoundaryLocalData
import Definitions.hex_9a.hex_67.Def_Formalism_SharpRestriction_Divisibility_AdmissibleRank_NoBoundaryComponentOfAbelianAtGenericPoints
import Definitions.hex_69.hex_c7.Def_Formalism_SharpRestriction_Divisibility_ChainOperators_CutDivD
import Definitions.hex_dc.hex_85.Def_Formalism_SharpRestriction_Divisibility_ChainOperators_CutKapD
import Definitions.hex_c5.hex_fc.Def_Formalism_SharpRestriction_Divisibility_ChainOperators_RankInputBounds
import Definitions.hex_54.hex_ea.Def_Formalism_SharpRestriction_Divisibility_ChainOperators_GeometricGenericity
import Definitions.hex_38.hex_2f.Def_Formalism_SharpRestriction_Divisibility_IsotypicCorollary
import Definitions.hex_d1.hex_c2.Def_Formalism_SharpRestriction_Divisibility_AdmissibleRank_PropositionATypePrimesAdmissible
import Theorems.hex_7c.hex_cd.Thm_Formalism_MainNotions_DIV_CutDivD_projector_statement_of_stability


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.DIV
open Formalism.BasicNotions Formalism.MainNotions
variable (D : D7) (L : SizeData₂ D) {nch : NChoice D} (X : LiftErrorLocal.Loc D nch) (Z : ThetaNormsAndLinks.Loc8 X)
namespace Formalism.MainNotions.DIV
theorem _root_.solution (H : WeightAlgebra.KHyp) (C2 A2 CR CT CRd : ℝ) (hM : WeightFamilies.adm1 X.B)
    (hB : WeightFamilies.TransferenceTheoremCond) (lv : ThetaNormLinkHypotheses D L X Z H C2 A2 CR CT CRd) : ThetaNormsAndLinks.admitted D L X Z H C2 A2 CR CT CRd := by
  obtain ⟨aI, aQ, aRk, aG, ⟨aR, aG2, aBad, aTR, aGst⟩, aSp, aS, ⟨aT4, aNN, aK, aD, aW⟩, aRun⟩ := lv
  exact ⟨aI, aQ, hB, aRk, aG, ⟨aR, aG2, aBad, aTR, CutDivD.projector_statement_of_stability D aGst, aGst⟩, aSp, aS, ⟨hM, aT4, aNN, aK, aD, aW⟩, aRun⟩
end Formalism.MainNotions.DIV
