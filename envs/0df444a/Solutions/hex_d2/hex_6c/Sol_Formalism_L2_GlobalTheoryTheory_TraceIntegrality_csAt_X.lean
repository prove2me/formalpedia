-- Prove2me | solution 1 for Formalism.L2.GlobalTheoryTheory.TraceIntegrality.csAt_X
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-30T16:40:17.512724+00:00
-- url     : https://prove2.me/submissions/5c04df7c-11e1-4aec-a797-94482de4299b

import Definitions.hex_32.hex_b7.Def_Formalism_LocalToGlobal_GlobalTheory_GL4_PMsShort
import Definitions.hex_32.hex_2c.Def_Formalism_LocalToGlobal_GlobalTheory_GL4_CTEqConjTranspose
import Theorems.hex_0f.hex_bb.Thm_Formalism_L2_GlobalTheoryTheory_TraceIntegrality_csAt_of_definite
import Theorems.hex_55.hex_b8.Thm_Formalism_L2_GlobalTheoryTheory_TraceIntegrality_host_star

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
open Matrix
open Formalism.BasicNotions Formalism.MainNotions.flipTwoThree
attribute [local instance] Formalism.BasicNotions.Host.cmStar
namespace Formalism.L2.GlobalTheoryTheory.TraceIntegrality
theorem _root_.solution (D : D7) (i : ℕ) (hi : i ≤ D.R.m) : CSAt (D.sp.X i) :=
  csAt_of_definite (D.sp.X i) (host_star D) (D.sp.X_sig i) (D.sp.X_def i hi)
end Formalism.L2.GlobalTheoryTheory.TraceIntegrality
