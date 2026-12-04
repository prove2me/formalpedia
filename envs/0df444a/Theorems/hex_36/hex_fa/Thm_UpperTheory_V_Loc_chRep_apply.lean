-- Prove2me | Theorems.hex_36.hex_fa.Thm_UpperTheory_V_Loc_chRep_apply
-- name    : UpperTheory.V.Loc.chRep_apply
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-04T00:12:20.187368+00:00
-- url     : https://prove2.me/theorems/36fa316a-2ff1-5488-a58f-ddab0f7a5ce9
-- title:
--   Loc: ch Rep apply
-- statement:
--   The Loc construction uses the ch Rep apply property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/PadicHodgeTheory/TriDefs.lean#L46-L46
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/PadicHodgeTheory/TriDefs.lean#L46-L46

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

theorem UpperTheory.V.Loc.chRep_apply (a : G →* Bˣ) (g : G) (v : B) : chRep a g v = (a g : B) * v := by sorry
