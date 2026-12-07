-- Prove2me | solution 1 for GlobalTheory.T.size_at_holds
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T19:31:40.150483+00:00
-- url     : https://prove2.me/submissions/35e41c57-9fc9-44c7-9207-a1a022729725

import Mathlib
import Definitions.hex_e4.hex_21.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SizeAtHolds
import Definitions.hex_a8.hex_8b.Def_Development_AbelianVarietyTheory_Definitions_Divisors_TieTest
import Definitions.hex_3b.hex_4f.Def_Development_AbelianVarietyTheory_Statements_PlaceShiftStatements_SizeAt
import Definitions.hex_cf.hex_00.Def_Development_AbelianVarietyTheory_Definitions_Divisors_DiscreteSeriesHermitianUnique
import Definitions.hex_b2.hex_73.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SizeAtHoldsStatement
import Theorems.hex_9e.hex_2c.Thm_Formalism_FourierDecayAlt_P_Qx6_HatData_Rep_apply
import Theorems.hex_f6.hex_83.Thm_GlobalTheory_AutMult_IsTensorMap_apply
import Theorems.hex_91.hex_3b.Thm_GlobalTheory_BigTop_Fun_SizeProof_sizeAt
import Theorems.hex_37.hex_f3.Thm_GlobalTheory_DimPartsCompare_DimPartsAny_first
import Theorems.hex_18.hex_69.Thm_GlobalTheory_IndefiniteRowSideFullHecke_ClassZetaValuationBounds_ToricDenominatorLevel_exact


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false

set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : GlobalTheory.BigTop.Fun.SizeAt := by
  first | exact @GlobalTheory.BigTop.Fun.SizeProof.sizeAt | exact GlobalTheory.BigTop.Fun.SizeProof.sizeAt | (intros; apply GlobalTheory.BigTop.Fun.SizeProof.sizeAt <;> assumption)
end _root_.GlobalTheory.T
