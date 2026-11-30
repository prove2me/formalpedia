-- Prove2me | solution 1 for LateralTheory.KummerTheory.ZHomPf.ZHom_of
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-29T19:38:29.00691+00:00
-- url     : https://prove2.me/submissions/32f2de32-11a1-487e-a8ac-6f118a797cc7

import Definitions.hex_2b.hex_b2.Def_Development_EtaleCohomology_KummerTheory_BockCut
import Definitions.hex_8e.hex_1f.Def_Development_EtaleCohomology_KummerTheory_ZHomPf

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open CategoryTheory Opposite GlobalTheory.EtC
open LateralTheory LateralTheory.KummerTheory LateralTheory.KummerTheory.ZHomPf
namespace LateralTheory.KummerTheory.ZHomPf
theorem _root_.solution : LateralTheory.KummerTheory.BockCut.ZHom := by
  intro F G f hf
  refine ⟨⟨{ app := fun U => ModuleCat.ofHom (linOf (f U.unop)), naturality := ?_ }⟩, ?_⟩
  · intro X Y g
    ext a
    exact (hf Y.unop X.unop g.unop a).symm
  · intro U a
    rfl
end LateralTheory.KummerTheory.ZHomPf
