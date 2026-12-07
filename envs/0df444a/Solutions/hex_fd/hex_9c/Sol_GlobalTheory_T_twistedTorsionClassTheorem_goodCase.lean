-- Prove2me | solution 1 for GlobalTheory.T.twistedTorsionClassTheorem_goodCase
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-07T03:20:42.398958+00:00
-- url     : https://prove2.me/submissions/29eb2ff1-a017-4a2f-b01c-e270bc98d636

import Mathlib
import Definitions.hex_03.hex_e0.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_TwistedTorsionClassTheoremGoodCase
import Definitions.hex_af.hex_78.Def_Formalism_LocalRingCardinality_RhoDetPrimeEqMuTildeMulChiPow
import Definitions.hex_5e.hex_8b.Def_Formalism_SharpRestriction_LevelLetterCocycles_LocalSituation
import Definitions.hex_6a.hex_4d.Def_Development_AbelianVarietyTheory_Definitions_Foundations_HTBasis
import Definitions.hex_82.hex_d3.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_ExpStar
import Definitions.hex_96.hex_b8.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_TwistedTorsionClassTheoremGoodCaseStatement
import Theorems.hex_fe.hex_b9.Thm_GlobalTheory_TheoremTB_tb_assembled
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.WeaklyAdmissibleFiltrations Formalism.BasicNotions Formalism.BasicNotions.Loc Formalism.MainNotions.N Formalism.MainNotions.LocalSituation GlobalTheory.Cyc
set_option maxHeartbeats 1000000
theorem solution : ∀ (D : Formalism.BasicNotions.D7) (HW : HWOf D.loc) (F : FonOf D.loc D.locA HW), admitted D HW F → Conclusion5 D → Conclusion4 D HW F := by
  first | exact @GlobalTheory.TheoremTB.tb_assembled | exact GlobalTheory.TheoremTB.tb_assembled | (intros; apply GlobalTheory.TheoremTB.tb_assembled <;> assumption)
