-- Prove2me | solution 1 for Formalism.L2.sum_E_le_part
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-28T19:22:48.739473+00:00
-- url     : https://prove2.me/submissions/bc9665b6-feac-4331-82a2-1a63657dfcec

import Definitions.hex_36.hex_6c.Def_Formalism_LocalToGlobal_NormalizedHeckeFactors_CoverThm
import Definitions.hex_f4.hex_0d.Def_Formalism_LocalToGlobal_NormalizedHeckeFactors_CoverLen
import Definitions.hex_20.hex_b1.Def_Formalism_LocalToGlobal_NormalizedHeckeFactors_CoverEta
import Theorems.hex_5d.hex_57.Thm_Formalism_L2_NCov_E_le_part

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Module Module.End
open Formalism Formalism.L2
variable {D : D7} {M : MtFam D}
namespace Formalism.L2
theorem _root_.solution (T : NormalizedLocalCompatibility D M) {j : ℕ} {w : D.what₂.places.Pl} {i : D.nd.Loc}
    (h : i ∈ D.nd.locs j w) (Y : Set (D.nd.X i)) :
    (⨆ x ∈ Y, NCov.E (heckeAlg T.B j w) (T.ptX j w i h x).1) ≤ NCov.part (heckeAlg T.B j w) (T.mx j w i) :=
  iSup₂_le fun x _ => by
    have := NCov.E_le_part (heckeAlg T.B j w) (T.ptX j w i h x).1
    rwa [(T.ptX j w i h x).2.1] at this
end Formalism.L2
