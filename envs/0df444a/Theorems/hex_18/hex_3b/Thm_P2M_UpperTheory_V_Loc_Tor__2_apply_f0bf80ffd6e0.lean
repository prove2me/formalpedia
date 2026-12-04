-- Prove2me | Theorems.hex_18.hex_3b.Thm_P2M_UpperTheory_V_Loc_Tor__2_apply_f0bf80ffd6e0
-- name    : P2M_UpperTheory_V_Loc_Tor__2_apply_f0bf80ffd6e0
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-04T00:14:24.163502+00:00
-- url     : https://prove2.me/theorems/183b605d-b134-506a-89c1-caf2b72f299b
-- title:
--   P2 M Upper Theory V Loc Tor  2 apply f0bf80ffd6e0: P2 M Upper Theory V Loc Tor  2 apply f0bf80ffd6e0
-- statement:
--   The P2 M Upper Theory V Loc Tor  2 apply f0bf80ffd6e0 construction uses the P2 M Upper Theory V Loc Tor  2 apply f0bf80ffd6e0 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/PadicHodgeTheory/TriDefs.lean#L95-L95
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/PadicHodgeTheory/TriDefs.lean#L95-L95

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

theorem P2M_UpperTheory_V_Loc_Tor__2_apply_f0bf80ffd6e0 (g : G) : (T.χ2 g : B) = ((η g : ℤ) : B) * ((T.t g 0 / T.t g 2 : Bˣ) : B) := by sorry

alias «UpperTheory».«V».«Loc».«Tor».«χ2_apply» := P2M_UpperTheory_V_Loc_Tor__2_apply_f0bf80ffd6e0
