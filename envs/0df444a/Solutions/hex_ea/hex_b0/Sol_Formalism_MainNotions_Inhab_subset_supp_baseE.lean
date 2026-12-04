-- Prove2me | solution 1 for Formalism.MainNotions.Inhab.subset_supp_baseE
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-12-04T08:27:07.130484+00:00
-- url     : https://prove2.me/submissions/3d46261c-e27d-41fc-bb3e-993408dbd928

import Definitions.hex_09.hex_a2.Def_Formalism_SharpRestriction_InertJacobiLevels_AsmLed
import Definitions.hex_93.hex_8f.Def_Formalism_SharpRestriction_InertJacobiLevels_AsmErr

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
open Formalism.BasicNotions Formalism.FrobeniusOrbits NumberField
variable {D : D7} {sc : Scale} {aT bT : D.host.TT → ℤ} {η Cc Ct CGam : ℝ} {j0 : ℕ}
open Classical
namespace Formalism.MainNotions.Inhab
theorem _root_.solution (h : LedHyp D sc aT bT η Cc Ct CGam j0) (Nu : ∀ u, Submodule (𝓞 D.what₂.LL) (D.div.Nu u).V)
    (S1 : Finset D.what₂.places.Pl) (X : ErrX D) (K : G.Consts) (c : ErrC) : S1 ⊆ (baseE h Nu S1 X K c).supp :=
  fun _ hw => Finset.mem_union_right _ hw
end Formalism.MainNotions.Inhab
