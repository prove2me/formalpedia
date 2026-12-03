-- Prove2me | solution 1 for LateralTheory.CohomologicalPurity.TubeCut.LeafFix_of
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-03T08:04:23.216724+00:00
-- url     : https://prove2.me/submissions/6e16a057-753d-430e-b1dd-15dd6c61cb68

import Definitions.hex_36.hex_3f.Def_Development_EtaleCohomology_CohomologicalPurity_LeafExcOfEqvPf
import Definitions.hex_95.hex_a2.Def_Development_EtaleCohomology_CohomologicalPurity_LeafExcOfEqvPfSq
import Theorems.hex_1b.hex_18.Thm_LateralTheory_CohomologicalPurity_TubeCut_fix_key
import Theorems.hex_21.hex_77.Thm_P2M_LateralTheory_CohomologicalPurity_HK_pull_comp__dfd65af9b879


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
open LateralTheory LateralTheory.CohomologicalPurity LateralTheory.CohomologicalPurity.TubeCut
variable {P' P : Arrow Spc} (φ : P' ⟶ P)
namespace LateralTheory.CohomologicalPurity.TubeCut
theorem _root_.solution : LeafFix := by
  intro q n i P' P φ z hz
  have hr := (LateralTheory.CohomologicalPurity.eEquiv q n i (QQ φ)).right_inv ⟨z, hz⟩
  have hz1 : HK.pull (ZMod q) (cokernel.π ((chains (ZMod q)).map (dbl.inr (QQ φ)))) (tw q i) n
      (HK.pull (ZMod q) (LateralTheory.CohomologicalPurity.secC q (QQ φ)) (tw q i) n z) = z := congrArg Subtype.val hr
  change HK.pull (ZMod q) ((chains (ZMod q)).map (sig φ ≫ dbl.inl (QQ φ))) (tw q i) n z = z
  conv_lhs => rw [← hz1]
  rw [← LateralTheory.CohomologicalPurity.HK.pull_comp', fix_key, hz1]
end LateralTheory.CohomologicalPurity.TubeCut
