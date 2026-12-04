-- Prove2me | solution 1 for GlobalTheory.T.unramified_padic_decomposition_hom_exists
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-12-04T12:49:43.050492+00:00
-- url     : https://prove2.me/submissions/08d0a6ea-4a46-4ed7-8f65-89af1a6f0a4f

import Mathlib
import Definitions.hex_4b.hex_81.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_UnramifiedPadicDecompositionHomExists
import Definitions.hex_ed.hex_ca.Def_ReciprocityTheory_ReductiveGroups_TraceFormulas_LatDefs
import Definitions.hex_60.hex_6f.Def_Formalism_GaloisCohomology_LocalTateDualityK
import Definitions.hex_fc.hex_8e.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_UnramifiedPadicDecompositionHomExistsStatement
import Theorems.hex_7c.hex_ca.Thm_GlobalTheory_UnrChar_unrDec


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
theorem _root_.solution : ReciprocityTheory.ChartRestriction.T2.UnrDec := by
  first | exact @GlobalTheory.UnrChar.unrDec | exact GlobalTheory.UnrChar.unrDec | (intros; apply GlobalTheory.UnrChar.unrDec <;> assumption)
end _root_.GlobalTheory.T
