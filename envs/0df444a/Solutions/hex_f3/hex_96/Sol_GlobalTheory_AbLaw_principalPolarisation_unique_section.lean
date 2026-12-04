-- Prove2me | solution 1 for GlobalTheory.AbLaw.principalPolarisation_unique_section
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-04T09:23:30.983034+00:00
-- url     : https://prove2.me/submissions/9ad5024d-b09b-4291-b24b-abd94a5012cd

import Mathlib
import Definitions.hex_e8.hex_6f.Def_Development_AbelianVarietyTheory_PublishedTheorems_AbelianLaws_PrincipalPolarisationOneSection
import Definitions.hex_9c.hex_ab.Def_Development_AbelianVarietyTheory_Proofs_AbelianSchemeLawProofs_FinrankSectionsPrincipalPolarisationEqOne
import Definitions.hex_62.hex_65.Def_Development_AbelianVarietyTheory_Proofs_AbelianSchemeLawProofs_PrincipalPolarisationUniqueSection
import Theorems.hex_a8.hex_1c.Thm_GlobalTheory_AbLaw_finrank_sections_principal_polarisation_eq_one


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory GlobalTheory.AbLaw
namespace GlobalTheory.AbLaw
theorem _root_.solution : GlobalTheory.Published.principalPolarisationOneSection :=
  finrank_sections_principal_polarisation_eq_one
end GlobalTheory.AbLaw
