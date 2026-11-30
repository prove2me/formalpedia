-- Prove2me | solution 1 for Formalism.L2.GlobalTheoryTheory.TraceIntegrality.finrank_E
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-28T16:42:12.023667+00:00
-- url     : https://prove2.me/submissions/d73586f1-96c1-4dca-acf6-c13cf8fe5fa9

import Definitions.hex_c0.hex_84.Def_Formalism_LocalToGlobal_GlobalTheory_GL4_Statement
import Definitions.hex_f9.hex_d9.Def_Formalism_LocalToGlobal_GlobalTheory_GL4_PClsTieIdx
import Theorems.hex_78.hex_94.Thm_Formalism_FrobeniusOrbits_finrank_hostF
import Theorems.hex_de.hex_f7.Thm_Formalism_HC_HostAx_finrank_hostF


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField Formalism.BasicNotions
open Formalism Formalism.L2 Formalism.L2.GlobalTheoryTheory Formalism.L2.GlobalTheoryTheory.TraceIntegrality
attribute [local instance] Formalism.BasicNotions.Host.cmStar
namespace Formalism.L2.GlobalTheoryTheory.TraceIntegrality
theorem _root_.solution (D : D7) : Module.finrank ℚ D.host.E = 2 * D.R.f := by
  have h1 : Module.finrank ℚ D.host.F = D.R.f := D.host.finrank_hostF
  have h2 : Module.finrank D.host.F D.host.E = 2 := D.sp.cm.deg2
  rw [← Module.finrank_mul_finrank ℚ D.host.F D.host.E, h1, h2]
  ring
end Formalism.L2.GlobalTheoryTheory.TraceIntegrality
