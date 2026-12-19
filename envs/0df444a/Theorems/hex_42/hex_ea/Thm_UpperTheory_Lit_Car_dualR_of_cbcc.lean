-- Prove2me | Theorems.hex_42.hex_ea.Thm_UpperTheory_Lit_Car_dualR_of_cbcc
-- name    : UpperTheory.Lit.Car.dualR_of_cbcc
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-19T02:24:13.473809+00:00
-- url     : https://prove2.me/theorems/42ea51f3-c487-5440-91cc-ec0376839f2a
-- title:
--   Car: dual R of cbcc
-- statement:
--   The Car construction uses the dual R of cbcc property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/ThetaCorrespondence/CuspidalSupport/DualROfCbcc.lean#L13-L16
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/ThetaCorrespondence/CuspidalSupport/DualROfCbcc.lean#L13-L16

import Definitions.hex_30.hex_3d.Def_Development_AutomorphicArithmetic_ThetaCorrespondence_CuspidalSupport_MemOfInduces
import Definitions.hex_66.hex_e8.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_ModularityArgument_BaseChangeUnits_CbcCOfCbcc
import Definitions.hex_3f.hex_d3.Def_Development_AutomorphicArithmetic_ThetaCorrespondence_CuspidalSupport_DualROfCbcc
import Theorems.hex_9f.hex_09.Thm_Formalism_MainNotions_ModuliIntegralCharts_H1_FBIdAd_hF
import Theorems.hex_05.hex_b0.Thm_GlobalTheory_FrameBiextId_hF

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open UpperTheory UpperTheory.Lit UpperTheory.Lit.Car

theorem UpperTheory.Lit.Car.dualR_of_cbcc (hC : UpperTheory.V.Z.Bc.CBCc) (hF : GlobalTheory.Published.AutomorphicFormsFiniteGL) (hGK : GlobalTheory.Published.GelfandKazhdanDual)
    (hP : GlobalTheory.Published.GaloisRepOfPolarizedPair) (hB : GlobalTheory.Published.DeRhamPotSemistable) (hL : GlobalTheory.Published.LocalLanglandsGL)
    (hJ : GlobalTheory.Published.JacquetShalikaRigidity) : DualR := by sorry
