-- Prove2me | Theorems.hex_3f.hex_ee.Thm_GlobalTheory_OddFrame_levelOne_mul_slash
-- name    : GlobalTheory.OddFrame.levelOne_mul_slash
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-27T11:45:44.12144+00:00
-- url     : https://prove2.me/theorems/3fee7173-83e8-4d16-b41d-821e76d38f8f
-- title:
--   Odd Frame: level One mul slash
-- statement:
--   The Odd Frame construction uses the level One mul slash property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/SumFinrankLevelOneLeFinrankCuspFormOfFrame.lean#L10-L14
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/SumFinrankLevelOneLeFinrankCuspFormOfFrame.lean#L10-L14

import Mathlib
import Definitions.hex_a4.hex_d8.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_FiniteIndexOfGammaLe
import Definitions.hex_de.hex_e8.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_SumFinrankLevelOneLeFinrankCuspFormOfFrame
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open UpperHalfPlane Filter GlobalTheory.OddFrame
open ModularForm (E₄ E₆)
open scoped MatrixGroups ModularForm Manifold Topology
noncomputable section
open GlobalTheory GlobalTheory.OddFrame

theorem GlobalTheory.OddFrame.levelOne_mul_slash {k w : ℤ} (g : ModularForm 𝒮ℒ (k - w)) (F : ℍ → ℂ) (x : SL(2, ℤ)) :
    ((⇑g) * F) ∣[k] x = (⇑g) * (F ∣[w] x) := by sorry
