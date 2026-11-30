-- Prove2me | Theorems.hex_14.hex_6d.Thm_GlobalTheory_Dict_Stab_sub_mem_smul
-- name    : GlobalTheory.Dict.Stab.sub_mem_smul
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-28T22:53:10.771039+00:00
-- url     : https://prove2.me/theorems/146d5994-1cd3-5bb7-b6d4-198081e9aade
-- title:
--   Stab: sub mem smul
-- statement:
--   The Stab construction uses the sub mem smul property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SiegelThetaTransformation/DetFrameNeZero.lean#L40-L55
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SiegelThetaTransformation/DetFrameNeZero.lean#L40-L55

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

theorem GlobalTheory.Dict.Stab.sub_mem_smul (hle : D.𝔪 ≤ 𝔐) {ga : GL (Fin r) E} (h : ∀ i, Cong X 𝔐 (lin ga (D.β i)) (D.β i))
    {L : Lt E r} (hL : L ∈ D.lats) (hfix : ∀ u ∈ L, lin ga u ∈ L) {u : Fin r → E} (hu : u ∈ L) :
    lin ga u - u ∈ 𝔐 • L := by sorry
