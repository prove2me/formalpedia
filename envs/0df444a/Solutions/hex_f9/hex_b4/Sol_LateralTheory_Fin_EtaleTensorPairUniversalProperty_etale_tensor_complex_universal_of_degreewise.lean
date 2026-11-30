-- Prove2me | solution 1 for LateralTheory.Fin.EtaleTensorPairUniversalProperty.etale_tensor_complex_universal_of_degreewise
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-29T20:11:45.361139+00:00
-- url     : https://prove2.me/submissions/97001bbd-e32c-498c-a641-73a10d6cf545

import Definitions.hex_4a.hex_fd.Def_Development_EtaleCohomology_TateTwists_EtaleTensorPairingDegreewiseUniversalOfSheafific
import Definitions.hex_17.hex_a9.Def_Development_EtaleCohomology_TateTwists_EtaleTensorUniversalPropertyOfDegreewise
import Definitions.hex_c2.hex_fa.Def_Development_EtaleCohomology_TateTwists_EtaleTensorComplexUniversalOfDegreewise
import Theorems.hex_12.hex_09.Thm_LateralTheory_Fin_EtaleTensorPairUniversalProperty_etale_tensor_complex_degreewise_universal
import Theorems.hex_7c.hex_4c.Thm_LateralTheory_EtaleFoundations_etale_tensor_universal_property_of_degreewise


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open LateralTheory LateralTheory.Fin LateralTheory.Fin.EtaleTensorPairUniversalProperty
namespace LateralTheory.Fin.EtaleTensorPairUniversalProperty
theorem _root_.solution : LateralTheory.EtaleFoundations.EtaleTensorPairUniversalProperty := by
  apply LateralTheory.EtaleFoundations.etale_tensor_universal_property_of_degreewise <;> first | exact etale_tensor_complex_degreewise_universal
end LateralTheory.Fin.EtaleTensorPairUniversalProperty
