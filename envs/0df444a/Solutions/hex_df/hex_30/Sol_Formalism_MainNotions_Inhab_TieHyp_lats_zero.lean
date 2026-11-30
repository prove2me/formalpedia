-- Prove2me | solution 1 for Formalism.MainNotions.Inhab.TieHyp.lats_zero
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-29T16:31:05.984385+00:00
-- url     : https://prove2.me/submissions/a5595e55-1241-4b7e-86e7-4482a2cca170

import Definitions.hex_33.hex_45.Def_Formalism_SharpRestriction_InertJacobiLevels_TiesView
import Definitions.hex_44.hex_ca.Def_Formalism_SharpRestriction_InertJacobiLevels_LambdaRealEqShiftedWeight
import Definitions.hex_31.hex_01.Def_Formalism_SharpRestriction_InertJacobiLevels_TiesAsm
import Theorems.hex_c9.hex_2e.Thm_Formalism_MainNotions_Inhab_sizeDataLat_of_Vram_bot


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
open Formalism.BasicNotions Formalism.FrobeniusOrbits
open Formalism.MainNotions.Inhab.TieHyp
variable {D : D7} {gatT : GatTies D} {L0 : SizeData₂ D} {kapI : KapI} {ep : ℕ → ℕ} (H : TieHyp gatT L0 kapI ep)
  (K : G.Consts) (Cr : ℝ) (Λ : LatIn D)
namespace Formalism.MainNotions.Inhab.TieHyp
theorem _root_.solution (w : D.what₂.places.Pl) :
    G.LatticeLengthsAtPlace (H.Gx K Cr (LatIn.zero D)) (H.Gy K Cr (LatIn.zero D)) K w :=
  sizeDataLat_of_Vram_bot _ _ _ (fun _ _ _ => rfl) (fun _ _ => rfl) w
end Formalism.MainNotions.Inhab.TieHyp
