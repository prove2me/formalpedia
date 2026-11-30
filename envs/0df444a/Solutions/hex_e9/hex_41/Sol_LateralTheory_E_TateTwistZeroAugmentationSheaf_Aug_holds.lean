-- Prove2me | solution 1 for LateralTheory.E.TateTwistZeroAugmentationSheaf.Aug_holds
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-29T20:11:16.230483+00:00
-- url     : https://prove2.me/submissions/0030ca70-ac60-41a7-ae62-be8cf901aa0a

import Definitions.hex_af.hex_cf.Def_Development_EtaleCohomology_EtaleSheaves_AugBij
import Definitions.hex_5b.hex_e7.Def_Development_EtaleCohomology_EtaleSheaves_AugHolds
import Theorems.hex_cc.hex_9d.Thm_LateralTheory_E_TateTwistZeroAugmentationSheaf_aug_nat
import Theorems.hex_55.hex_ad.Thm_LateralTheory_E_TateTwistZeroAugmentationSheaf_aug_gen

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open CategoryTheory Limits AlgebraicGeometry GlobalTheory.EtC
open LateralTheory LateralTheory.E LateralTheory.E.TateTwistZeroAugmentationSheaf
variable (q : ℕ)
namespace LateralTheory.E.TateTwistZeroAugmentationSheaf
theorem _root_.solution : LateralTheory.E.TateTwistZeroAugmentationBijective.Aug := fun q => ⟨aug q, fun g x => aug_nat q g x, aug_gen q⟩
end LateralTheory.E.TateTwistZeroAugmentationSheaf
