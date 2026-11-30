-- Prove2me | solution 1 for Formalism.L2.GlobalTheoryTheory.TraceIntegrality.detConst_pos
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-28T19:36:51.146123+00:00
-- url     : https://prove2.me/submissions/0a0224b2-8ff6-48b0-8532-0abd3f7ce96b

import Definitions.hex_83.hex_b8.Def_Formalism_LocalToGlobal_GlobalTheory_GL4_ColAddGenCastSuccRename
import Definitions.hex_0a.hex_cf.Def_Formalism_BranchSandwichDivisors_BranchIsometryProofs_XiNorm
import Definitions.hex_c3.hex_5a.Def_Formalism_GradedWeylDivisibility_DualWeylDominanceOf
import Definitions.hex_23.hex_5e.Def_Formalism_LocalToGlobal_GlobalTheory_GL4_InitMinorIdEqLpMinor
import Theorems.hex_81.hex_4a.Thm_Formalism_L2_GlobalTheoryTheory_TraceIntegrality_xnC_pos

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.L2 Formalism.L2.GlobalTheoryTheory Formalism.L2.GlobalTheoryTheory.TraceIntegrality
open MvPolynomial Formalism.BasicNotions Formalism.GradedWeylDivisibility
namespace Formalism.L2.GlobalTheoryTheory.TraceIntegrality
theorem _root_.solution {m : ℕ} (ν : Fin (m + 1) → ℕ) (c : ℕ) : 0 < detConst ν c :=
  Finset.prod_pos fun _ _ => xnC_pos _ _
end Formalism.L2.GlobalTheoryTheory.TraceIntegrality
