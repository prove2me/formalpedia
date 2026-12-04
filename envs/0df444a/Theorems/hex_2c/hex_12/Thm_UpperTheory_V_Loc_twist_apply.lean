-- Prove2me | Theorems.hex_2c.hex_12.Thm_UpperTheory_V_Loc_twist_apply
-- name    : UpperTheory.V.Loc.twist_apply
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-12-04T00:14:48.673087+00:00
-- url     : https://prove2.me/theorems/2c12b353-8618-5c8c-b9ac-ce7120f6a980
-- title:
--   Loc: twist apply
-- statement:
--   The Loc construction uses the twist apply property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/PadicHodgeTheory/TriDefs.lean#L48-L49
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/PadicHodgeTheory/TriDefs.lean#L48-L49

import Definitions.hex_28.hex_0d.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_PadicHodgeTheory_IsInertiaInfiniteCyclotomic
import Definitions.hex_b1.hex_32.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_PadicHodgeTheory_TriDefs
import Theorems.hex_b6.hex_5b.Thm_Formalism_HN_twist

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

theorem UpperTheory.V.Loc.twist_apply {V : Type} [AddCommGroup V] [Module B V] (a : G →* Bˣ) (ρ : Representation B G V) (g : G)
    (v : V) : twist a ρ g v = (a g : B) • ρ g v := by sorry
