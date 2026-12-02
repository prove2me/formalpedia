-- Prove2me | solution 1 for LateralTheory.E.LevelsPf.pull_iso_bij
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-02T16:16:31.532928+00:00
-- url     : https://prove2.me/submissions/e2bebd8a-bf5e-449a-9d40-c1defef8fc8f

import Definitions.hex_09.hex_0b.Def_Development_EtaleCohomology_EtaleSheaves_TruncCokPf
import Definitions.hex_75.hex_01.Def_Development_EtaleCohomology_EtaleSheaves_CechLevelsGeneration

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open CategoryTheory Limits AlgebraicGeometry GlobalTheory.EtC LateralTheory.E.t_E3Cut LateralTheory.E.StalkCut LateralTheory.E.TruncCokPf Opposite
open LateralTheory LateralTheory.E LateralTheory.E.LevelsPf
namespace LateralTheory.E.LevelsPf
theorem _root_.solution (R : Type) [CommRing R] {E E' : Spc} (a : E ≅ E') (F : Shv R) (n : ℤ) :
    Function.Bijective (pull R a.hom F n) := by
  have h1 : ∀ x, pull R a.inv F n (pull R a.hom F n x) = x := fun x => by
    rw [← pull_comp, Iso.inv_hom_id, pull_id]
  have h2 : ∀ x, pull R a.hom F n (pull R a.inv F n x) = x := fun x => by
    rw [← pull_comp, Iso.hom_inv_id, pull_id]
  exact ⟨Function.LeftInverse.injective h1, Function.RightInverse.surjective h2⟩
end LateralTheory.E.LevelsPf
