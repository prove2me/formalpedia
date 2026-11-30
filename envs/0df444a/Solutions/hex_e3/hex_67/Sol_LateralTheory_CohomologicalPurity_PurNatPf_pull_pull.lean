-- Prove2me | solution 1 for LateralTheory.CohomologicalPurity.PurNatPf.pull_pull
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-29T19:53:35.251649+00:00
-- url     : https://prove2.me/submissions/8be3f341-cf02-4215-88b6-746ea319a118

import Definitions.hex_b9.hex_e0.Def_Development_EtaleCohomology_CohomologicalPurity_LeafPurPf
import Definitions.hex_62.hex_85.Def_Development_EtaleCohomology_CohomologicalPurity_LeafPurNatPf
import Theorems.hex_87.hex_2f.Thm_LateralTheory_CohomologicalPurity_PurNatPf_dbl_map_comp

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open CategoryTheory Limits AlgebraicGeometry Opposite GlobalTheory.EtC CochainComplex.HomComplex
open LateralTheory LateralTheory.CohomologicalPurity
open LateralTheory.CohomologicalPurity.PurNatPf
open PurPf
namespace LateralTheory.CohomologicalPurity.PurNatPf
theorem _root_.solution (q : ℕ) {P'' P' P : Arrow Spc} (α : P'' ⟶ P') (β : P' ⟶ P) (n i : ℤ) (x : Hs q P n i) :
    Hs.pull q α n i (Hs.pull q β n i x) = Hs.pull q (α ≫ β) n i x := by
  apply Subtype.ext
  change pull _ (dbl.map α) _ n (pull _ (dbl.map β) _ n x.1) = pull _ (dbl.map (α ≫ β)) _ n x.1
  rw [← pull_comp, dbl_map_comp]
end LateralTheory.CohomologicalPurity.PurNatPf
