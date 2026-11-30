-- Prove2me | solution 1 for LateralTheory.CohomologicalPurity.ZlocPf.rangeU
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-29T19:45:14.309136+00:00
-- url     : https://prove2.me/submissions/102248ca-aa60-4124-bf40-0f9d27446a7a

import Definitions.hex_76.hex_c9.Def_Development_EtaleCohomology_CohomologicalPurity_LeafFlqPf
import Definitions.hex_6d.hex_06.Def_Development_EtaleCohomology_CohomologicalPurity_LeafZlocPf
import Theorems.hex_69.hex_ba.Thm_LateralTheory_CohomologicalPurity_ZlocPf_pt
import Theorems.hex_2d.hex_b4.Thm_P2M_LateralTheory_CohomologicalPurity_ZlocPf_mem__64a9005edc15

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
open LateralTheory LateralTheory.CohomologicalPurity LateralTheory.CohomologicalPurity.ZlocPf
namespace LateralTheory.CohomologicalPurity.ZlocPf
theorem _root_.solution {X : Scheme.{0}} (U : X.Opens) {V W : X.Opens} (h : V ≤ W) :
    Set.range ((V.ι ⁻¹ᵁ U).ι ≫ X.homOfLE h) ⊆ Set.range (W.ι ⁻¹ᵁ U).ι := by
  rintro _ ⟨p, rfl⟩
  rw [Scheme.Opens.range_ι]
  show W.ι (((V.ι ⁻¹ᵁ U).ι ≫ X.homOfLE h) p) ∈ U
  rw [Scheme.Hom.comp_apply, pt]
  exact memι (V.ι ⁻¹ᵁ U) p
end LateralTheory.CohomologicalPurity.ZlocPf
