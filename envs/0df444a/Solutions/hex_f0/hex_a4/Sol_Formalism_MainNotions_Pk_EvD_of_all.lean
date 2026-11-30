-- Prove2me | solution 1 for Formalism.MainNotions.Pk.EvD.of_all
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-28T08:49:15.227992+00:00
-- url     : https://prove2.me/submissions/b36095d7-e9d9-45b2-9b18-30af86b4d42a

import Definitions.hex_b3.hex_81.Def_Formalism_SharpRestriction_ParamsHeightRankConstant
import Definitions.hex_26.hex_05.Def_Formalism_SharpRestriction_SmoothDesignExistence_DGamSmooth

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.Pk
open Formalism.BasicNotions
namespace Formalism.MainNotions.Pk
namespace EvD
theorem _root_.solution {eps : ℝ} (Fm : FamP eps) {P : D7 → Prop} (h : ∀ D, P D) : EvD Fm P := ⟨0, fun _ _ _ => h _⟩
end EvD
end Formalism.MainNotions.Pk
