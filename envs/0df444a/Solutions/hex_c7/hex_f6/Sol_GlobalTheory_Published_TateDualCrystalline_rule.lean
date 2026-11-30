-- Prove2me | solution 1 for GlobalTheory.Published.TateDualCrystalline.rule
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-28T01:40:59.431638+00:00
-- url     : https://prove2.me/submissions/98d4a632-35d2-4245-ae6f-6ee9b1fd6bfc

import Mathlib
import Definitions.hex_5c.hex_d0.Def_Formalism_SharpRestriction_LevelLetterCocycles_LocCoh
import Definitions.hex_ab.hex_b9.Def_Formalism_LocalRingCardinality_AdicCompletionLocal_LocTied
import Definitions.hex_ca.hex_36.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_GaloisGeometry__TateDualCrystalline_c05f7fbdc389ae58

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.Published
open Formalism.BasicNotions Formalism.BasicNotions.Loc
namespace GlobalTheory.Published
namespace TateDualCrystalline
theorem _root_.solution (h : TateDualCrystalline) {l : ℕ} [Fact l.Prime] {P : LocPrime l}
    {AI : LocAinf l P} (T : LocTied l P AI) (K : FinExt l) : GlobalTheory.HTW.TateDualRule (P.PD K) :=
  h l P AI ⟨T⟩ K
end TateDualCrystalline
end GlobalTheory.Published
