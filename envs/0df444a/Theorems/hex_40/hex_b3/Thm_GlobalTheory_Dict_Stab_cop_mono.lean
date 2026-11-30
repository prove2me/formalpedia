-- Prove2me | Theorems.hex_40.hex_b3.Thm_GlobalTheory_Dict_Stab_cop_mono
-- name    : GlobalTheory.Dict.Stab.cop_mono
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-28T16:37:03.381828+00:00
-- url     : https://prove2.me/theorems/40b33efd-36f1-5734-9ccd-47e6d65c491b
-- title:
--   Stab: cop mono
-- statement:
--   The Stab construction uses the cop mono property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SiegelThetaTransformation/DetFrameNeZero.lean#L12-L15
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SiegelThetaTransformation/DetFrameNeZero.lean#L12-L15

import Mathlib
import Definitions.hex_9a.hex_38.Def_Development_AbelianVarietyTheory_Definitions_SpanningFamilies_IsStabForm
import Definitions.hex_a5.hex_d5.Def_Development_AbelianVarietyTheory_Proofs_SiegelThetaTransformation_LevelStructureProperties
import Definitions.hex_8b.hex_b6.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_IsIntegralDetSubOne
import Definitions.hex_e9.hex_4e.Def_Development_AbelianVarietyTheory_Proofs_SiegelThetaTransformation_DetFrameNeZero
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory GlobalTheory.Dict GlobalTheory.Dict.Stab
open Matrix NumberField GlobalTheory GlobalTheory.SW GlobalTheory.SW.Lev GlobalTheory.ThFr ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.FD
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {r : ℕ} {X : Data E r}

theorem GlobalTheory.Dict.Stab.cop_mono {O : Type} [CommRing O] {𝔞 𝔟 : Ideal O} {s : O} (h : 𝔞 ≤ 𝔟)
    (hs : IsCoprime (Ideal.span {s}) 𝔞) : IsCoprime (Ideal.span {s}) 𝔟 := by sorry
