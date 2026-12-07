-- Prove2me | solution 2 for UpperTheory.V.Loc.Tor.ch_apply
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T08:35:59.866794+00:00
-- url     : https://prove2.me/submissions/aae1dcea-c0d0-41fd-bfab-2b4ba08cec1d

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
theorem solution (H : Subgroup G) (hH : ∀ g ∈ H, η g = 1) (i : Fin 3) (g : H) : T.ch H hH i g = T.t g i := by 
  first | rfl | (ext; rfl) | (ext _; rfl) | (ext _ _; rfl) | simp | simp_all
