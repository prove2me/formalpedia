-- Prove2me | Theorems.hex_16.hex_9c.Thm_GlobalTheory_SteinFibre_under_le_of_specializes
-- name    : GlobalTheory.SteinFibre.under_le_of_specializes
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-27T11:15:00.735583+00:00
-- url     : https://prove2.me/theorems/169c8c87-125a-512e-b144-e30b12590ed1
-- title:
--   Stein Fibre: under le of specializes
-- statement:
--   The Stein Fibre construction uses the under le of specializes property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/OrdEqZeroOfUnderEqBot.lean#L20-L27
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/OrdEqZeroOfUnderEqBot.lean#L20-L27

import Mathlib
import Definitions.hex_9e.hex_46.Def_Development_AbelianVarietyTheory_Definitions_ThetaMetrics_CoeNonzeroLocusCanonicalEqComplRange
import Definitions.hex_52.hex_11.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_OrdEqZeroOfUnderEqBot
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
open CategoryTheory AlgebraicGeometry
open GlobalTheory GlobalTheory.SteinFibre

theorem GlobalTheory.SteinFibre.under_le_of_specializes {X : Scheme.{0}} {z x : X} (h : z ⤳ x) : under z ≤ under x := by sorry
