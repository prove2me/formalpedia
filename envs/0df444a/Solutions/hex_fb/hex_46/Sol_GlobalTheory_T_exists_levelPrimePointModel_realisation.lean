-- Prove2me | solution 1 for GlobalTheory.T.exists_levelPrimePointModel_realisation
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T18:12:06.96222+00:00
-- url     : https://prove2.me/submissions/b31e01ed-454f-4cdd-8b82-6f982f305f21

import Mathlib
import Definitions.hex_39.hex_61.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_ExistsLevelPrimePointModelRealisation
import Definitions.hex_ab.hex_34.Def_Development_AbelianVarietyTheory_Definitions_GlobalTwisting_KerIsTerm
import Definitions.hex_4f.hex_9b.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_LevelChainSharpColumnValuationOfPointKernelLiftL
import Definitions.hex_85.hex_6e.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_ExistsLevelPrimePointModelRealisationStatement
import Theorems.hex_6f.hex_6c.Thm_GlobalTheory_LvT_Built_RealM_exists_real


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Formalism.BasicNotions Formalism.L2.Col Formalism.L2.DIV GlobalTheory.Mem.Col2 GlobalTheory.LvT GlobalTheory.LvT.Built
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : ∀ (D : D7) (u : D.what₂.Word) (B : Built.Dat D u) (i : ℕ) (sp : Split (B.J.A i) B.J.T), ∃ M : PtModel B.ch i, Nonempty (B.Real i sp M) := by
  first | exact @GlobalTheory.LvT.Built.RealM.exists_real | exact GlobalTheory.LvT.Built.RealM.exists_real | (intros; apply GlobalTheory.LvT.Built.RealM.exists_real <;> assumption)
end _root_.GlobalTheory.T
