-- Prove2me | solution 1 for LateralTheory.CohomologicalPurity.PurNatPf.proj_pull
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-29T19:47:27.931996+00:00
-- url     : https://prove2.me/submissions/b26860d7-a32c-42a2-9e11-2781d713a1e6

import Definitions.hex_b9.hex_e0.Def_Development_EtaleCohomology_CohomologicalPurity_LeafPurPf
import Definitions.hex_62.hex_85.Def_Development_EtaleCohomology_CohomologicalPurity_LeafPurNatPf
import Theorems.hex_45.hex_ef.Thm_LateralTheory_CohomologicalPurity_PurNatPf_fold_map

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
theorem _root_.solution (q : ℕ) {P' P : Arrow Spc} (ψ : P' ⟶ P) (n i : ℤ) (c : Ht q (dbl P) n i) :
    Hs.pull q ψ n i (Hs.proj q P n i c) = Hs.proj q P' n i (pull _ (dbl.map ψ) _ n c) := by
  apply Subtype.ext
  change pull _ (dbl.map ψ) _ n (c - _) = _ - _
  rw [map_sub, ← pull_comp, fold_map, pull_comp, ← pull_comp _ (dbl.inr P') (dbl.map ψ), dbl.inr_map, pull_comp]
end LateralTheory.CohomologicalPurity.PurNatPf
