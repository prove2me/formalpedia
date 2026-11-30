-- Prove2me | solution 1 for Formalism.MainNotions.DIV.chainG_rec
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-29T16:21:27.451196+00:00
-- url     : https://prove2.me/submissions/f51f504f-6d23-49e2-af1e-918a6d7631f3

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
import Theorems.hex_51.hex_01.Thm_Formalism_MainNotions_DIV_division_admissible_of_inputs
import Theorems.hex_f1.hex_00.Thm_Formalism_MainNotions_DIV_inputs_admissible_of
import Theorems.hex_b4.hex_61.Thm_Formalism_MainNotions_DIV_quadratic_statement_of_parts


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
namespace Formalism.MainNotions.DIV
theorem _root_.solution (D : D7) (L : SizeData₂ D) (EX : ErrX D) {nch : NChoice D} (X : LiftErrorLocal.Loc D nch) (Z : ThetaNormsAndLinks.Loc8 X)
    (Y : BoundaryLocalData.Prov D X.P6) (K : WeightAlgebra.KAdm) (H : WeightAlgebra.KHyp)
    (Ch Ah Cq Aq C2h A2 CR Bx CT A ka CRd C1 C2 C3 CA CD : ℝ) (hCRd : 2 ≤ CRd)
    (s08b : WeightFamilies.Stmt L X.B K.CG K.AG K.CL K.AL K.CRm H.CK Ch Ah Cq Aq)
    (s08 : WeightAlgebra.Stmt L X.W K H Ch Ah Cq Aq C2h A2 CR Bx CT A)
    (s66b : BoundaryLocalData.Stmt D X.P6 Y ka)
    (sIn : ThetaNormsAndLinks.Stmt D L X Z H C2h A2 CR CT CRd)
    (s18 : LiftErrorLocal.Stmt D L EX X H C2h A2 CR CT CRd C1 C2 C3 CA CD)
    (a1 : WeightAlgebra.adm1 X.B) (a2 : WeightAlgebra.adm2 L X.W H.CA H.C1 H.A1 K.CG K.AG) (a3 : WeightAlgebra.adm3 L X.W H.CA K.Cf K.Af)
    (a4 : WeightAlgebra.ArchimedeanSignatureMatching L X.W H.CA H.C1 H.A1 K.CW K.AW) (b3 : WeightFamilies.adm3 X.B) (bB : WeightFamilies.TransferenceTheoremCond) (bC : WeightFamilies.ChowlaSelbergPeriod L)
    (a66 : BoundaryLocalData.admitted D X.P6 Y)
    (lv : ThetaNormLinkHypotheses D L X Z H C2h A2 CR CT CRd)
    (a7 : LiftErrorLocal.adm7 D X) (a8 : LiftErrorLocal.adm8 D X) (a9 : LiftErrorLocal.adm9 D X) (a12 : LiftErrorLocal.adm12 D) :
    WeightAlgebra.Conclusion1 L X.W H C2h A2 CR CT ∧ ThetaNormsAndLinks.Conclusion₂ D L X H C2h A2 CR CT CRd ∧ LiftErrorLocal.Conclusion₂ D L EX X CRd C1 C2 C3 CA CD := by
  have p08 := (quadratic_statement_of_parts L X.W K H Ch Ah Cq Aq C2h A2 CR Bx CT A s08b s08 a1 a2 a3 a4 b3 bB bC).1
  have p66 : ModuliIntegralCharts.LinkConditions D X.P6 := (s66b a66).2.2.2.2.1
  have pIn := sIn hCRd (inputs_admissible_of D L X Z H C2h A2 CR CT CRd a1 bB lv)
  exact ⟨p08, pIn, s18 (division_admissible_of_inputs D L X H C2h A2 CR CT CRd pIn p66 p08 a7 a8 a9 a12)⟩
end Formalism.MainNotions.DIV
