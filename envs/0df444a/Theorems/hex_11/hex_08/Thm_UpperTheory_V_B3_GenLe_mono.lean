-- Prove2me | Theorems.hex_11.hex_08.Thm_UpperTheory_V_B3_GenLe_mono
-- name    : UpperTheory.V.B3.GenLe.mono
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T07:53:43.295577+00:00
-- url     : https://prove2.me/theorems/1108f8c8-42b9-5c65-9368-8ef64b2df286
-- title:
--   Gen Le: mono
-- statement:
--   The Gen Le construction uses the mono property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/PlacesOfRationals/GenLeOfFintype.lean#L33-L35
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/PlacesOfRationals/GenLeOfFintype.lean#L33-L35

import Mathlib
import Definitions.hex_79.hex_e7.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_StmtFields
import Definitions.hex_c2.hex_4f.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_GaloisLibrary_KummerTheory_ClPullApply
import Definitions.hex_8a.hex_79.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_GaloisLibrary_StickelbergerTheorem_StickelbergerAt
import Definitions.hex_38.hex_61.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_PlacesOfRationals_GenLeOfFintype
import Theorems.hex_08.hex_c3.Thm_GroundTheory_LocalField_Abstract_IsAbelianExtension_mono
import Theorems.hex_ca.hex_0c.Thm_UpperTheory_Top_VVle_mono

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain Formalism.ConjugateSelfDual ReciprocityTheory.Gal UpperTheory.V.Kum
open UpperTheory UpperTheory.V UpperTheory.V.B3
variable {Γ : Type} [Group Γ]

theorem UpperTheory.V.B3.GenLe.mono {H : Subgroup Γ} {r s : ℕ} (h : GenLe H r) (hrs : r ≤ s) : GenLe H s := by sorry
