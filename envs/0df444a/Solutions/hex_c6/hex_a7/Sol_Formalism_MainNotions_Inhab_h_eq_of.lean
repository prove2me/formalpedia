-- Prove2me | solution 1 for Formalism.MainNotions.Inhab.h_eq_of
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-02T09:39:39.936308+00:00
-- url     : https://prove2.me/submissions/f54d3fe9-93f8-409c-8cea-883f198009eb

import Definitions.hex_40.hex_92.Def_Formalism_LocalRingCardinality_KernelPlaceMeanBound
import Definitions.hex_5a.hex_89.Def_Formalism_SharpRestriction_InertJacobiLevels_ExtraH
import Theorems.hex_cd.hex_79.Thm_Formalism_MainNotions_Inhab_hExpl_eq

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.Inhab
open Formalism.BasicNotions Formalism.BasicNotions.DV NumberField
namespace Formalism.MainNotions.Inhab
theorem _root_.solution (D : D7) (L : SizeData₂ D) (X : DivX D) (C : ℝ) (h0 : D.what₂.Drows = 0) (hk : ∀ e, X.kapR e = 1)
    (hh : ∀ u, D.div.h u = hVal D L.sc L.aT L.etaSz L.Sc L.logDerivativeAtOne C u) :
    ∀ u, D.div.h u = hExpl6 D L X C u := fun u => (hh u).trans (hExpl_eq D L X C u h0 hk).symm
end Formalism.MainNotions.Inhab
