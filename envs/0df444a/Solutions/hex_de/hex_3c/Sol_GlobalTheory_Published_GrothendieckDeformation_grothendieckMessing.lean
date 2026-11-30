-- Prove2me | solution 1 for GlobalTheory.Published.GrothendieckDeformation.grothendieckMessing
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-29T17:16:52.031591+00:00
-- url     : https://prove2.me/submissions/1cfe2608-b558-4638-9487-fb23e6a70a66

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
theorem _root_.solution (H : _root_.GlobalTheory.Published.GrothendieckDeformation) :
    _root_.GlobalTheory.Published.GrothendieckMessing := by
  unfold _root_.GlobalTheory.Published.GrothendieckMessing
  intro _ _ R _ _ I κ hκ R₀ _ π hπ hker
  exact H R I κ hκ R₀ π hπ hker
end _root_.GlobalTheory.Published.GrothendieckDeformation
end GlobalTheory.Published.GrothendieckDeformation
