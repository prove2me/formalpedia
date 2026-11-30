-- Prove2me | solution 1 for LateralTheory.Fin.EtaleComplexPairingFlipExists.etale_cup_product_flip_exists_of_components
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-29T19:59:44.699085+00:00
-- url     : https://prove2.me/submissions/334738eb-d415-43f1-a1dd-1516351df564

import Definitions.hex_4e.hex_33.Def_Development_EtaleCohomology_TateTwists_IsTensorFlip
import Definitions.hex_7c.hex_74.Def_Development_EtaleCohomology_TateTwists_EtaleCupProductFlipExistsOfComponents
import Theorems.hex_d0.hex_6e.Thm_LateralTheory_EtaleFoundations_etale_complex_pairing_flip_exists


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open LateralTheory LateralTheory.Fin LateralTheory.Fin.EtaleComplexPairingFlipExists
namespace LateralTheory.Fin.EtaleComplexPairingFlipExists
theorem _root_.solution : LateralTheory.EtaleFoundations.EtaleComplexPairingFlipExists := by
  apply LateralTheory.EtaleFoundations.etale_complex_pairing_flip_exists
end LateralTheory.Fin.EtaleComplexPairingFlipExists
