-- Prove2me | solution 1 for GlobalTheory.Published.GrothendieckDeformation.at_dualNumber
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-29T17:17:59.525271+00:00
-- url     : https://prove2.me/submissions/48888249-ba03-4009-a933-16a6022f3d74

import Mathlib
import Definitions.hex_4b.hex_81.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__CanonicalOfAbelianDeRham_c9016fb181591eb4
import Definitions.hex_0d.hex_28.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__GrothendieckDeformation_ff6b09ea23de3379

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open DividedPowers GlobalTheory.Cris GlobalTheory.DeRham
open GlobalTheory GlobalTheory.Published
open GlobalTheory.Published.GrothendieckDeformation
set_option autoImplicit false
open DividedPowers
namespace GlobalTheory.Published.GrothendieckDeformation
namespace _root_.GlobalTheory.Published.GrothendieckDeformation
theorem _root_.solution (H : _root_.GlobalTheory.Published.GrothendieckDeformation) (R : Type)
    [CommRing R] :
    _root_.GlobalTheory.Published.GrothendieckMessing.At
      (_root_.GlobalTheory.DeRham.epsDP R) (TrivSqZeroExt.fstHom R R R).toRingHom := by
  refine H _ _ (_root_.GlobalTheory.DeRham.epsDP R) ?_ R _ (fun r => ⟨TrivSqZeroExt.inl r, rfl⟩)
    rfl
  unfold _root_.GlobalTheory.DeRham.epsDP
  exact _root_.GlobalTheory.Cris.isDPNilpotent_squareZero _
end _root_.GlobalTheory.Published.GrothendieckDeformation
end GlobalTheory.Published.GrothendieckDeformation
