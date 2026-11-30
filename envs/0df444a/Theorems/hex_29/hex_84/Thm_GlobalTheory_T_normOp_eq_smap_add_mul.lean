-- Prove2me | Theorems.hex_29.hex_84.Thm_GlobalTheory_T_normOp_eq_smap_add_mul
-- name    : GlobalTheory.T.normOp_eq_smap_add_mul
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-27T12:25:44.917954+00:00
-- url     : https://prove2.me/theorems/29844c51-1898-4537-a129-9e1ec6df431d
-- title:
--   T: norm Op eq smap add mul
-- statement:
--   The T construction uses the norm Op eq smap add mul property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/NormOpFrobStatement.lean#L6-L7
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/NormOpFrobStatement.lean#L6-L7

import Mathlib
import Definitions.hex_fc.hex_07.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_NormOpFrob
import Definitions.hex_c2.hex_c9.Def_Development_AbelianVarietyTheory_Definitions_Foundations_CyclotomicDvdExpandOfCoprime
import Definitions.hex_34.hex_09.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_NormOpFrobStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory.Col PowerSeries
set_option maxHeartbeats 1000000

theorem GlobalTheory.T.normOp_eq_smap_add_mul : ∀ (R : Type) [CommRing R] (p : ℕ) [hp : Fact p.Prime] (σ : R ≃+* R), FrobLift R p σ → ∀ h : PowerSeries R, ∃ r : PowerSeries R, normOp p h = smap σ h + (p : PowerSeries R) * r := by sorry
