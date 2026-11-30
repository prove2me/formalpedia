-- Prove2me | Theorems.hex_1d.hex_ed.Thm_GlobalTheory_Dict_Stab_quo_mem
-- name    : GlobalTheory.Dict.Stab.quo_mem
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-28T22:59:29.735135+00:00
-- url     : https://prove2.me/theorems/1ded9e06-62f6-401f-ba92-b25a3b2a4ab3
-- title:
--   Stab: quo mem
-- statement:
--   The Stab construction uses the quo mem property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SiegelThetaTransformation/DetFrameNeZero.lean#L82-L102
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SiegelThetaTransformation/DetFrameNeZero.lean#L82-L102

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
variable {D : SW.Level X} {𝔐 : Ideal (𝓞 E)}

theorem GlobalTheory.Dict.Stab.quo_mem {M : ℕ} (hM : M ≠ 0) (hn : 𝔐 * conjI 𝔐 = Ideal.span {(M : 𝓞 E)})
    (hc : IsCoprime 𝔐 (conjI 𝔐)) {L : Lt E r} (hL : SelfD X L) {ga : GL (Fin r) E} (hu : IsUn X ga)
    (h : ∀ u ∈ L, lin ga u - u ∈ 𝔐 • L) (h' : ∀ u ∈ L, lin ga⁻¹ u - u ∈ 𝔐 • L)
    {u : Fin r → E} (hmem : u ∈ L) : quo ga M u ∈ L := by sorry
