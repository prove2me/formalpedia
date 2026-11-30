-- Prove2me | solution 1 for LateralTheory.CohomologicalPurity.off_sup
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-29T19:45:04.690134+00:00
-- url     : https://prove2.me/submissions/335ecd3a-462d-4569-a05f-fef4e97c24bb

import Definitions.hex_cf.hex_5e.Def_Development_EtaleCohomology_CohomologicalPurity_LeafOffContPf
import Definitions.hex_9f.hex_48.Def_Development_EtaleCohomology_CohomologicalPurity_OffContStepPf

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open CategoryTheory Limits AlgebraicGeometry Opposite GlobalTheory.EtC
open LateralTheory LateralTheory.CohomologicalPurity
namespace LateralTheory.CohomologicalPurity
theorem _root_.solution (A : Type) [CommRing A] (I1 I2 : Ideal A) : off A (I1 ⊔ I2) = off A I1 ⊔ off A I2 := by
  apply TopologicalSpace.Opens.ext
  change (PrimeSpectrum.zeroLocus ((I1 ⊔ I2 : Ideal A) : Set A))ᶜ =
    (PrimeSpectrum.zeroLocus (I1 : Set A))ᶜ ∪ (PrimeSpectrum.zeroLocus (I2 : Set A))ᶜ
  rw [PrimeSpectrum.zeroLocus_sup, Set.compl_inter]
end LateralTheory.CohomologicalPurity
