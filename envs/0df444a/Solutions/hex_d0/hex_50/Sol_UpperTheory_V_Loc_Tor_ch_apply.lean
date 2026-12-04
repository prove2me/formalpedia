-- Prove2me | solution 1 for UpperTheory.V.Loc.Tor.ch_apply
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-04T00:44:14.972512+00:00
-- url     : https://prove2.me/submissions/c3d697d2-381c-490c-8dc6-106a2b8c8d77

import Definitions.hex_28.hex_0d.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_PadicHodgeTheory_IsInertiaInfiniteCyclotomic
import Definitions.hex_b1.hex_32.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_PadicHodgeTheory_TriDefs

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open UpperTheory UpperTheory.V UpperTheory.V.Loc
open Formalism.BasicNotions Formalism.BasicNotions.Loc UpperTheory.V.U3 ReciprocityTheory.Gal
variable {G B : Type} [Group G] [CommRing B]
open UpperTheory.V.Loc.Tor
variable {η : G →* ℤˣ} (T : Tor η B)
namespace UpperTheory.V.Loc.Tor
theorem _root_.solution (H : Subgroup G) (hH : ∀ g ∈ H, η g = 1) (i : Fin 3) (g : H) : T.ch H hH i g = T.t g i := rfl
end UpperTheory.V.Loc.Tor
