-- Prove2me | Theorems.hex_35.hex_5b.Thm_Formalism_MainNotions_DIV_ONIn_of
-- name    : Formalism.MainNotions.DIV.ONIn_of
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-29T06:50:28.41171+00:00
-- url     : https://prove2.me/theorems/355b985b-3950-5168-8a58-006686910455
-- title:
--   DIV: ONIn of
-- statement:
--   The DIV construction uses the ONIn of property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/Divisibility/AdmissibleRank/PropositionATypePrimesAdmissible.lean#L400-L413
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/Divisibility/AdmissibleRank/PropositionATypePrimesAdmissible.lean#L400-L413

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
variable {D : D7} {CH : NChoice D} {Xd : DivX D}

theorem Formalism.MainNotions.DIV.ONIn_of (L : SizeData₂ D) (O : PDVN.ONObj D CH Xd) (H : WeightAlgebra.KHyp) (C2 A2 CR CT CRd C6 CA : ℝ)
    (p08 : WeightAlgebra.Conclusion1 L O.X.W H C2 A2 CR CT) (p08' : WeightAlgebra.Conclusion1 L O.X'.W H C2 A2 CR CT) (pA : LiftErrorLocal.ConjugationNormInvariance D L O.X CA)
    (pIn : ThetaNormsAndLinks.Conclusion₂ D L O.X H C2 A2 CR CT CRd)
    (r1 : ThetaNormsAndLinks.Conclusion1 D O.X') (r2 : ThetaNormsAndLinks.Conclusion2 D O.X') (r3b : ThetaNormsAndLinks.CoveringRadiusFunction D O.X' CRd) (rWB : ThetaNormsAndLinks.WeightGeneratorsInLattice D O.X')
    (r11 : ThetaNormsAndLinks.RunConditions D L O.X' H C2 A2 CR CT CRd) (rLK : ThetaNormsAndLinks.LinkLatticesEveryPlace D O.X')
    (p66 : ModuliIntegralCharts.LinkConditions D O.X.P6) (p66' : ModuliIntegralCharts.LinkConditions D O.X'.P6)
    (sLB : LiftErrorLocal.LemmaBStatementAlt D O.X CRd) (sLB' : LiftErrorLocal.LemmaBStatementAlt D O.X' CRd)
    (s02 : CartierLocalBounds.Stmt D Xd O.X.P6 O.c6 C6) (s02' : CartierLocalBounds.Stmt D Xd O.X'.P6 O.c6' C6)
    (a02 : CartierLocalBounds.admitted D Xd O.X.P6 O.c6) (a02' : CartierLocalBounds.admitted D Xd O.X'.P6 O.c6') :
    ONIn L O H C2 A2 CR CT CRd C6 CA := by sorry
