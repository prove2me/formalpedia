-- Prove2me | Theorems.hex_31.hex_be.Thm_GlobalTheory_KZ_FracGen_eq_top_of_fix
-- name    : GlobalTheory.KZ.FracGen.eq_top_of_fix
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-29T16:43:00.99719+00:00
-- url     : https://prove2.me/theorems/31bea1f9-bd7d-5edc-8129-f438dfaed01d
-- title:
--   Frac Gen: eq top of fix
-- statement:
--   The Frac Gen construction uses the eq top of fix property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/PrincipalCongruenceFunctionMemAdjoinJSiegelUnits.lean#L15-L33
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/PrincipalCongruenceFunctionMemAdjoinJSiegelUnits.lean#L15-L33

import Mathlib
import Definitions.hex_cb.hex_c8.Def_Development_AbelianVarietyTheory_Definitions_Foundations_ApplyEqOfMemAdjoin
import Definitions.hex_1e.hex_4a.Def_Development_AbelianVarietyTheory_Definitions_Foundations_IsTopWTopWOfExists
import Definitions.hex_88.hex_d3.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_SiegelUnitInTowerSlActionRowVector
import Definitions.hex_bd.hex_93.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_SmoothedSiegelUnitIndexAddIntVector
import Definitions.hex_73.hex_a3.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ModularTowerMemAdjoinJOfSlTwoIntInvariantStatement
import Definitions.hex_f1.hex_d4.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_SiegelInvarianceImpliesCongruenceStatement
import Definitions.hex_25.hex_30.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_PrincipalCongruenceFunctionMemAdjoinJSiegelUnits
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped MatrixGroups
open GlobalTheory.KZ GlobalTheory.Glue GlobalTheory.K5 GlobalTheory.KummerEisensteinGalois
noncomputable section
open GlobalTheory GlobalTheory.KZ GlobalTheory.KZ.FracGen

theorem GlobalTheory.KZ.FracGen.eq_top_of_fix {E : Type} [Field E] (G : Type) [Group G] [Finite G] [MulSemiringAction G E]
    (L : Subfield E) (hL : FixedPoints.subfield G E ≤ L)
    (hfix : ∀ g : G, (∀ x ∈ L, g • x = x) → ∀ x : E, g • x = x) : L = ⊤ := by sorry
