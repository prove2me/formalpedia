-- Prove2me | solution 1 for Formalism.MainNotions.Pk.EvD.mono
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-28T06:56:42.321641+00:00
-- url     : https://prove2.me/submissions/6a970b0d-c5ad-48e9-8dcd-60d588ce469b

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
theorem _root_.solution {eps : ℝ} {Fm : FamP eps} {P Q : D7 → Prop} (hP : EvD Fm P) (h : ∀ D, P D → Q D) : EvD Fm Q := by
  obtain ⟨x0, h0⟩ := hP
  exact ⟨x0, fun x hx i => h _ (h0 x hx i)⟩
end EvD
end Formalism.MainNotions.Pk
