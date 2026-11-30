-- Prove2me | solution 1 for LateralTheory.EtaleFoundations.etale_tate_twist_generator_map_surjective_of_local_and_root
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-29T22:04:33.307955+00:00
-- url     : https://prove2.me/submissions/a98c1c08-6b21-43d5-8d7e-3b3e36d2b79e

import Definitions.hex_56.hex_59.Def_Development_EtaleCohomology_TateTwists_EtaleTensorPairingSectionsLocallyFiniteSums
import Definitions.hex_5a.hex_1e.Def_Development_EtaleCohomology_TateTwists_EtaleTateTwistLocalGenerationAndRootCompatOfPart
import Theorems.hex_e0.hex_3b.Thm_LateralTheory_EtaleFoundations_etale_tate_twist_generator_map_hits_products_locally
import Theorems.hex_39.hex_08.Thm_LateralTheory_EtaleFoundations_etale_tate_twist_generator_map_locally_surjective_of_pairs


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory Limits AlgebraicGeometry Opposite CochainComplex CochainComplex.HomComplex GlobalTheory.EtC
noncomputable section
namespace LateralTheory.EtaleFoundations
theorem _root_.solution (hl : LateralTheory.EtaleFoundations.EtaleTateTwistSectionsLocallyMultiplesOfGenerator)
    (hr : LateralTheory.EtaleFoundations.EtaleTateTwistGeneratorRestrictionAndRootChange) : LateralTheory.EtaleFoundations.EtaleTateTwistGeneratorMapLocallySurjective :=
  LateralTheory.EtaleFoundations.etale_tate_twist_generator_map_locally_surjective_of_pairs (LateralTheory.EtaleFoundations.etale_tate_twist_generator_map_hits_products_locally hl hr)
end LateralTheory.EtaleFoundations
