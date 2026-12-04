-- Prove2me | solution 1 for Formalism.L2.GlobalTheoryTheory.IntegralLatticeDensity.isometry_linkage_trivial_level
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-12-03T20:44:10.624801+00:00
-- url     : https://prove2.me/submissions/77755415-d62a-4aaf-85b9-2f51570c542c

import Mathlib
import Definitions.hex_ac.hex_f8.Def_Formalism_LocalToGlobal_GlobalTheory_GL3_PFourSq
import Definitions.hex_30.hex_39.Def_Formalism_LocalToGlobal_GlobalTheory_GL3_ProvisionExtensionLink
import Definitions.hex_70.hex_da.Def_Formalism_LocalToGlobal_GlobalTheory_GL3_IsometryLinkageTrivialLevel
import Theorems.hex_eb.hex_2f.Thm_Formalism_L2_GlobalTheoryTheory_IntegralLatticeDensity_G0_iso0

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.L2 Formalism.L2.GlobalTheoryTheory Formalism.L2.GlobalTheoryTheory.IntegralLatticeDensity
open NumberField Formalism.BasicNotions Formalism.MainNotions.TaylorLogMetric Formalism.L2.Ker
namespace Formalism.L2.GlobalTheoryTheory.IntegralLatticeDensity
theorem _root_.solution : LinkIso0 := G0.iso0
end Formalism.L2.GlobalTheoryTheory.IntegralLatticeDensity
