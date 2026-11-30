-- Prove2me | Theorems.hex_1d.hex_9e.Thm_GlobalTheory_NormSurjMod_exists_bar_sub_notMem
-- name    : GlobalTheory.NormSurjMod.exists_bar_sub_notMem
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-27T10:49:27.169221+00:00
-- url     : https://prove2.me/theorems/1d9e2623-eeff-46b2-a13d-dda5d46c8198
-- title:
--   Norm Surj Mod: exists bar sub not Mem
-- statement:
--   The Norm Surj Mod construction uses the exists bar sub not Mem property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/NormEquationModN.lean#L44-L68
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/NormEquationModN.lean#L44-L68

import Mathlib
import Definitions.hex_58.hex_d6.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_HeckeKer
import Definitions.hex_4f.hex_55.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_NormOntoOfLeRadical
import Definitions.hex_41.hex_87.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_NormEquationModN
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField ReciprocityTheory.ChartRestriction.G.Geo.Tor
open GlobalTheory GlobalTheory.NormSurjMod
variable {E : Type} [Field E] [NumberField E] [IsCMField E]

theorem GlobalTheory.NormSurjMod.exists_bar_sub_notMem (H : Host E) (I : Ideal (𝓞 E)) (hI : I ≠ ⊤) : ∃ b, H.bar b - b ∉ I := by sorry
