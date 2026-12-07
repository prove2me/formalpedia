-- Prove2me | solution 2 for GlobalTheory.T.local_absorption_length_bound_of_blochKato
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T20:24:10.319362+00:00
-- url     : https://prove2.me/submissions/393e51f0-6d46-4728-839b-3d25d0a8e9e4

import Mathlib
import Definitions.hex_10.hex_7a.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_LocalAbsorptionLengthBoundOfBlochKato
import Definitions.hex_eb.hex_bc.Def_Formalism_SharpRestriction_LevelLetterCocycles_BlochKatoDuality
import Definitions.hex_60.hex_6f.Def_Formalism_GaloisCohomology_LocalTateDualityK
import Definitions.hex_43.hex_ff.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_GaloisCohomology__RationalDualityOfAllCoefficients_8c9efc4f333ec483
import Definitions.hex_e8.hex_7c.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_LocalAbsorptionLengthBoundOfBlochKatoStatement
import Theorems.hex_9f.hex_0b.Thm_CrisExtensionUnit_Bridge_CrisLoc_CrisExtensionUnitLemmas_main
import Theorems.hex_6c.hex_75.Thm_CrisExtension_Bridge_CrisLoc_CrisExtensionLemmas_main
import Theorems.hex_4a.hex_c5.Thm_Formalism_LIFT_CocyclePolynomialSubmodules_main
import Theorems.hex_62.hex_d7.Thm_GlobalTheory_ArtinSchreierWitt_main
import Theorems.hex_28.hex_3f.Thm_GlobalTheory_ClosingStatement_main
import Theorems.hex_68.hex_1c.Thm_GlobalTheory_DeRhamSplit_main
import Theorems.hex_11.hex_1a.Thm_GlobalTheory_DiscEval_main
import Theorems.hex_ff.hex_f6.Thm_GlobalTheory_IsolatedTheoremThree_main
import Theorems.hex_03.hex_2c.Thm_GlobalTheory_MemLoc_SecUniq_main
import Theorems.hex_bf.hex_3d.Thm_GlobalTheory_NormPowSubOne_main
import Theorems.hex_99.hex_ed.Thm_GlobalTheory_PowerImageOpen_main
import Theorems.hex_f1.hex_b5.Thm_GlobalTheory_ProofStatement_main
import Theorems.hex_75.hex_f6.Thm_GlobalTheory_SimpStatement_main
import Theorems.hex_6d.hex_df.Thm_GlobalTheory_SpanQuotientTensor_main
import Theorems.hex_77.hex_0a.Thm_GlobalTheory_TateDualFil_main
import Theorems.hex_1e.hex_da.Thm_GlobalTheory_UltrametricPowerBound_main
import Theorems.hex_50.hex_8c.Thm_MulPowEq_Bridge_CrisLoc_MulPowEqLemmas_main
import Theorems.hex_67.hex_26.Thm_PowMulEqZero_Bridge_CrisLoc_PowMulEqZeroLemmas_main


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.N
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : GlobalTheory.Published.BlochKatoLocal → Formalism.GaloisCohomology.LocalTateDualityK → Formalism.GaloisCohomology.LocalEulerCharK → ∀ (D : D7) (HW : HWOf D.loc) (F : FonOf D.loc D.locA HW) (Cm : CmpOf D.loc D.locA HW F), BlochKatoDuality.Conclusion1 D ∧ BlochKatoDuality.Conclusion2 D := by
  first | exact @GlobalTheory.ClosingStatement.main | exact GlobalTheory.ClosingStatement.main | (intros; apply GlobalTheory.ClosingStatement.main <;> assumption)
end _root_.GlobalTheory.T
