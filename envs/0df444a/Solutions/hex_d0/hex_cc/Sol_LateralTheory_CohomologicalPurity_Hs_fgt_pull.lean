-- Prove2me | solution 1 for LateralTheory.CohomologicalPurity.Hs.fgt_pull
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-29T19:51:21.958895+00:00
-- url     : https://prove2.me/submissions/9892248c-c02f-4f1e-81c6-aa726a71bfd4

import Definitions.hex_cf.hex_5e.Def_Development_EtaleCohomology_CohomologicalPurity_LeafOffContPf
import Definitions.hex_9f.hex_48.Def_Development_EtaleCohomology_CohomologicalPurity_OffContStepPf
import Theorems.hex_c0.hex_4e.Thm_LateralTheory_CohomologicalPurity_dbl_inl_map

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
namespace Hs
theorem _root_.solution (q : ℕ) {P' P : Arrow Spc} (φ : P' ⟶ P) (n i : ℤ) (x : Hs q P n i) :
    Hs.fgt q P' n i (Hs.pull q φ n i x) = GlobalTheory.EtC.pull _ φ.right (tw q i) n (Hs.fgt q P n i x) := by
  change GlobalTheory.EtC.pull _ (dbl.inl P') _ n (GlobalTheory.EtC.pull _ (dbl.map φ) _ n x.1) =
    GlobalTheory.EtC.pull _ φ.right _ n (GlobalTheory.EtC.pull _ (dbl.inl P) _ n x.1)
  rw [← GlobalTheory.EtC.pull_comp, ← GlobalTheory.EtC.pull_comp, dbl.inl_map]
end Hs
end LateralTheory.CohomologicalPurity
