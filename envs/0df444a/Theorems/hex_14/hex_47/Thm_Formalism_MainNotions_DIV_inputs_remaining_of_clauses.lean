-- Prove2me | Theorems.hex_14.hex_47.Thm_Formalism_MainNotions_DIV_inputs_remaining_of_clauses
-- name    : Formalism.MainNotions.DIV.inputs_remaining_of_clauses
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-29T06:50:54.206864+00:00
-- url     : https://prove2.me/theorems/144715a3-d430-5fea-9e8c-fab7c122b0f3
-- title:
--   DIV: inputs remaining of clauses
-- statement:
--   The DIV construction uses the inputs remaining of clauses property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/Divisibility/AdmissibleRank/PropositionATypePrimesAdmissible.lean#L94-L104
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/Divisibility/AdmissibleRank/PropositionATypePrimesAdmissible.lean#L94-L104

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

theorem Formalism.MainNotions.DIV.inputs_remaining_of_clauses (H : WeightAlgebra.KHyp) (C2 A2 CR CT CRd : ℝ) (P : ParameterChoice' D L) (hC6 : 6 ≤ CRd)
    (TN : Formalism.L2.NExpTied D) (h4 : IsotypicCorollary.Stmt D)
    (aI : ThetaNormsAndLinks.admissible_unitary_of_inputs D X Z) (aQ : ThetaNormsAndLinks.SandwichExists D X) (aGG : ThetaNormsAndLinks.MirabolicIndexCond D) (aR : ThetaNormsAndLinks.admR D nch) (aBad : ThetaNormsAndLinks.BadRowShareBound D L nch)
    (aGst : ThetaNormsAndLinks.SupLatticeGroupStable D) (aSp : ThetaNormsAndLinks.SupSpansPsiPart D) (aSg : ThetaNormsAndLinks.AdditiveCharacterIntegrality D X) (aSr : ThetaNormsAndLinks.ScalingIntegrality D X) (aSo : ThetaNormsAndLinks.CrudeIntegrality D X)
    (aSe : ThetaNormsAndLinks.ThetaLevelPrimeIntegrality D X) (aT4 : ThetaNormsAndLinks.admT4 D X) (aNN : ThetaNormsAndLinks.NormDecompositionCond D X Z) (aK : ThetaNormsAndLinks.ThetaKGroupStable D X Z) (aD : ThetaNormsAndLinks.ThetaKEquivariantData D X Z)
    (aW : ThetaNormsAndLinks.WeightGeneratorsInLattice D X) (aRc : ThetaNormsAndLinks.RunColumnChoices D X) (aRn : ThetaNormsAndLinks.ScalarSizeConditions D L X H C2 A2 CR CT CRd) (aR4 : ThetaNormsAndLinks.FurtherSizeConditions D L X H C2 A2 CR)
    (aRs : ThetaNormsAndLinks.GlobalScalarBounds D L X H) (aRd : ThetaNormsAndLinks.RegularityOffTypePrimes D L X H) :
    ThetaNormLinkHypotheses D L X Z H C2 A2 CR CT CRd := by sorry
