-- Prove2me | Theorems.hex_2e.hex_c9.Thm_P2M_GlobalTheory_T_finrank_La_ringOfIntegers__28bfacbb2069
-- name    : P2M_GlobalTheory_T_finrank_La_ringOfIntegers__28bfacbb2069
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-29T23:27:32.110179+00:00
-- url     : https://prove2.me/theorems/2ec9942c-6ab9-5d7c-b817-1838e0b9222e
-- title:
--   P2 M Global Theory T finrank La ring Of Integers  28bfacbb2069: P2 M Global Theory T finrank La ring Of Integers  28bfacbb2069
-- statement:
--   The P2 M Global Theory T finrank La ring Of Integers  28bfacbb2069 construction uses the P2 M Global Theory T finrank La ring Of Integers  28bfacbb2069 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/FinrankLaRingOfIntegersStatement.lean#L7-L8
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/FinrankLaRingOfIntegersStatement.lean#L7-L8

import Mathlib
import Definitions.hex_8d.hex_43.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FinrankLaRingOfIntegers
import Mathlib
import Definitions.hex_7c.hex_32.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsSplittingFw
import Definitions.hex_cf.hex_95.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FinrankLaRingOfIntegersStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField GlobalTheory.UPel.HT
set_option maxHeartbeats 1000000

theorem P2M_GlobalTheory_T_finrank_La_ringOfIntegers__28bfacbb2069 : ∀ {p : ℕ} [Fact p.Prime] (D : GlobalTheory.UPel.HT.Datum p), letI : Module (𝓞 D.F) D.La := Module.compHom D.La (algebraMap (𝓞 D.F) D.O); Module.finrank (𝓞 D.F) D.La = D.m * D.n := by sorry

alias «GlobalTheory».«T».«finrank_La_ringOfIntegers'» := P2M_GlobalTheory_T_finrank_La_ringOfIntegers__28bfacbb2069
