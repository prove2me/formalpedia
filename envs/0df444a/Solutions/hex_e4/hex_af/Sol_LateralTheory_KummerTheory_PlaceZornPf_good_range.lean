-- Prove2me | solution 1 for LateralTheory.KummerTheory.PlaceZornPf.good_range
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-29T19:38:18.872769+00:00
-- url     : https://prove2.me/submissions/c070c1bf-5d31-4ba7-a23b-02a2235e9817

import Definitions.hex_16.hex_f6.Def_Development_EtaleCohomology_KummerTheory_PlaceExPf
import Definitions.hex_c9.hex_ae.Def_Development_EtaleCohomology_KummerTheory_PlaceExPfZorn

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open LateralTheory LateralTheory.KummerTheory LateralTheory.KummerTheory.PlaceZornPf
variable {k K : Type} [Field k] [Field K] [Algebra k K]
namespace LateralTheory.KummerTheory.PlaceZornPf
theorem _root_.solution : PlaceGood k K (LocalSubring.range (algebraMap k K)) := by
  refine ⟨fun c => ⟨c, rfl⟩, ?_⟩
  rintro a ⟨c, rfl⟩
  exact ⟨c, Or.inl rfl⟩
end LateralTheory.KummerTheory.PlaceZornPf
