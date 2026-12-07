-- Prove2me | solution 1 for GlobalTheory.T.toric_ratio_family_estimate
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-07T00:35:09.754805+00:00
-- url     : https://prove2.me/submissions/f45d0280-5b41-4b06-98b8-0556865f6f18

import Mathlib
import Definitions.hex_c3.hex_f1.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ToricRatioFamilyEstimate
import Definitions.hex_3b.hex_4f.Def_Development_AbelianVarietyTheory_Statements_PlaceShiftStatements_SizeAt
import Definitions.hex_a8.hex_8b.Def_Development_AbelianVarietyTheory_Definitions_Divisors_TieTest
import Definitions.hex_82.hex_5c.Def_Development_AbelianVarietyTheory_Statements_PlaceShiftStatements_NormSmall
import Definitions.hex_ea.hex_c6.Def_Development_AbelianVarietyTheory_BlockTheory_DivisorBase_ToricSymbols
import Definitions.hex_cf.hex_00.Def_Development_AbelianVarietyTheory_Definitions_Divisors_DiscreteSeriesHermitianUnique
import Definitions.hex_d9.hex_59.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ToricRatioFamilyEstimateStatement
import Theorems.hex_9e.hex_2c.Thm_Formalism_FourierDecayAlt_P_Qx6_HatData_Rep_apply
import Theorems.hex_f6.hex_83.Thm_GlobalTheory_AutMult_IsTensorMap_apply
import Theorems.hex_37.hex_f3.Thm_GlobalTheory_DimPartsCompare_DimPartsAny_first
import Theorems.hex_18.hex_69.Thm_GlobalTheory_IndefiniteRowSideFullHecke_ClassZetaValuationBounds_ToricDenominatorLevel_exact
import Theorems.hex_69.hex_b8.Thm_GlobalTheory_ThmAUpper_thmA_upper
import Theorems.hex_02.hex_ef.Thm_ReciprocityTheory_L2DbarEstimates_Ck_d
import Theorems.hex_55.hex_bd.Thm_UpperTheory_MUQ_mu


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.MainNotions GlobalTheory.BigTop GlobalTheory.BigTop.Fun GlobalTheory.SqTop
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : GlobalTheory.IndefiniteRowSideFullHecke.ToricSymbols.ToricRatioConjugates → SetAt → (Closed FamHyp fun Fm _ => EvPt Fm fun x _ i _ => |(Fm.L x i).logDerivativeAtOne| ≤ (Fm.L x i).sc.x ^ (Fm.L x i).sc.eps) → FieldDat → TorEx → (Lf (Fitted @Comparison₂) fun p _ d _ _ => ThA d.G p.P.A3.A.μ0 p.R.mu) := by
  first | exact @GlobalTheory.ThmAUpper.thmA_upper | exact GlobalTheory.ThmAUpper.thmA_upper | (intros; apply GlobalTheory.ThmAUpper.thmA_upper <;> assumption)
end _root_.GlobalTheory.T
