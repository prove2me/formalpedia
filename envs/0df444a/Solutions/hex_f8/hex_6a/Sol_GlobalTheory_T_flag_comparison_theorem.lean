-- Prove2me | solution 1 for GlobalTheory.T.flag_comparison_theorem
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-04T15:01:12.744484+00:00
-- url     : https://prove2.me/submissions/ccb20e45-c02a-4f2b-bf0e-019ce30c13ce

import Mathlib
import Definitions.hex_52.hex_d4.Def_Development_AutomorphicSpectrum_Proofs_AlgebraProofs_FlagComparisonTheorem
import Definitions.hex_0f.hex_4a.Def_ReciprocityTheory_DualLattices_CotangentSurjective
import Definitions.hex_fe.hex_60.Def_Development_AutomorphicSpectrum_Definitions_CommutativeAlgebra_IsTight
import Definitions.hex_76.hex_c6.Def_Development_AutomorphicSpectrum_Definitions_CommutativeAlgebra_StepOrderRes
import Definitions.hex_fb.hex_b5.Def_Development_AutomorphicSpectrum_Statements_AlgebraStatements_PolarisedFlagStatement
import Definitions.hex_ec.hex_f8.Def_Development_AutomorphicSpectrum_Proofs_AlgebraProofs_FlagComparisonTheoremStatement
import Theorems.hex_e7.hex_2a.Thm_GlobalTheory_CompanionTheory_Ar_GR_flagStatement_holds


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open ReciprocityTheory.PGsh.L2 ReciprocityTheory.PGsh.Up GlobalTheory.CompanionTheory.Ar.GR
open scoped Matrix
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : GlobalTheory.CompanionTheory.Ar.GR.FlagStatement := by
  first | exact @GlobalTheory.CompanionTheory.Ar.GR.flagStatement_holds | exact GlobalTheory.CompanionTheory.Ar.GR.flagStatement_holds | (intros; apply GlobalTheory.CompanionTheory.Ar.GR.flagStatement_holds <;> assumption)
end _root_.GlobalTheory.T
