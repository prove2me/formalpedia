-- Prove2me | solution 1 for LateralTheory.CohomologicalPurity.PurNatPf.pull_of_right
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-29T19:53:49.060133+00:00
-- url     : https://prove2.me/submissions/3899fdad-1526-42b9-94fa-56b13c9f0f0f

import Definitions.hex_b9.hex_e0.Def_Development_EtaleCohomology_CohomologicalPurity_LeafPurPf
import Definitions.hex_62.hex_85.Def_Development_EtaleCohomology_CohomologicalPurity_LeafPurNatPf
import Theorems.hex_77.hex_1d.Thm_LateralTheory_CohomologicalPurity_PurNatPf_dbl_map_of_right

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
theorem _root_.solution (q : ℕ) {P : Arrow Spc} (ψ : P ⟶ P) (h : ψ.right = 𝟙 _) (n i : ℤ) (x : Hs q P n i) :
    Hs.pull q ψ n i x = x := by
  apply Subtype.ext
  change pull _ (dbl.map ψ) _ n x.1 = x.1
  rw [dbl_map_of_right ψ h, pull_id]
end LateralTheory.CohomologicalPurity.PurNatPf
