-- Prove2me | Theorems.hex_1c.hex_47.Thm_P2M_GlobalTheory_GoodDepth_ConjPkg_sum_two__08d339714aab
-- name    : P2M_GlobalTheory_GoodDepth_ConjPkg_sum_two__08d339714aab
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-29T04:11:22.422852+00:00
-- url     : https://prove2.me/theorems/1c478491-be17-5953-acf1-ababda462f17
-- title:
--   P2 M Global Theory Good Depth Conj Pkg sum two  08d339714aab: P2 M Global Theory Good Depth Conj Pkg sum two  08d339714aab
-- statement:
--   The P2 M Global Theory Good Depth Conj Pkg sum two  08d339714aab construction uses the P2 M Global Theory Good Depth Conj Pkg sum two  08d339714aab property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/JetHarmonics/ComplexConjFrobeniusDepthContentBoundProof.lean#L143-L143
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/JetHarmonics/ComplexConjFrobeniusDepthContentBoundProof.lean#L143-L143

import Mathlib
import Definitions.hex_36.hex_8a.Def_Development_AbelianVarietyTheory_Definitions_Jets_DepthNumbersThresholdEq
import Definitions.hex_09.hex_ab.Def_Development_AbelianVarietyTheory_Proofs_UnramifiedDepth_OddLevelBlockBoundAttainedStatement
import Definitions.hex_c4.hex_d6.Def_Development_AbelianVarietyTheory_Proofs_UnramifiedDepth_CharacterBlocksAttainBound
import Definitions.hex_0e.hex_9a.Def_Development_AbelianVarietyTheory_Proofs_UnramifiedDepth_MonomialBlockSupplyBothTypingsStatement
import Definitions.hex_c6.hex_7b.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_ComplexConjFrobeniusDepthContentBoundProof
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.L2.FormalSeriesBounds Formalism.IncomingBounds Formalism.UnitaryBoundIntegral
open scoped BigOperators
open GlobalTheory GlobalTheory.GoodDepth GlobalTheory.GoodDepth.ConjPkg

theorem P2M_GlobalTheory_GoodDepth_ConjPkg_sum_two__08d339714aab (f : ZMod 2 → ℕ) : ∑ a, f a = f 0 + f 1 := by sorry

alias «GlobalTheory».«GoodDepth».«ConjPkg».«sum_two'» := P2M_GlobalTheory_GoodDepth_ConjPkg_sum_two__08d339714aab
