-- Prove2me | solution 1 for LateralTheory.Fin.EtaleTwistResolutionUniversalExtension.etale_twisted_resolution_quasiIso_flat
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-29T20:03:54.465825+00:00
-- url     : https://prove2.me/submissions/4e6948d4-dfb3-4484-b1ad-5884b24362ab

import Definitions.hex_60.hex_3c.Def_Development_EtaleCohomology_TateTwists_EtaleInjectiveSheafSectionsInjectiveHolds
import Definitions.hex_c1.hex_5b.Def_Development_EtaleCohomology_TateTwists_ZmodInjectiveModuleFlatHolds
import Definitions.hex_4d.hex_fa.Def_Development_EtaleCohomology_TateTwists_EtaleKInjectiveExtensionAlongQuasiIsoFromSingle
import Definitions.hex_ca.hex_3c.Def_Development_EtaleCohomology_TateTwists_EtaleTwistedResolutionExistsOfFlatSections
import Theorems.hex_8e.hex_54.Thm_LateralTheory_EtaleFoundations_zmod_injective_module_flat_holds


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open LateralTheory LateralTheory.Fin LateralTheory.Fin.EtaleTwistResolutionUniversalExtension
namespace LateralTheory.Fin.EtaleTwistResolutionUniversalExtension
theorem _root_.solution : LateralTheory.EtaleFoundations.ZModInjectiveModuleFlat := by
  apply LateralTheory.EtaleFoundations.zmod_injective_module_flat_holds
end LateralTheory.Fin.EtaleTwistResolutionUniversalExtension
