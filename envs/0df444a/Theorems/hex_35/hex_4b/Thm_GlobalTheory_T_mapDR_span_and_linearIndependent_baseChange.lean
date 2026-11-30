-- Prove2me | Theorems.hex_35.hex_4b.Thm_GlobalTheory_T_mapDR_span_and_linearIndependent_baseChange
-- name    : GlobalTheory.T.mapDR_span_and_linearIndependent_baseChange
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-29T20:52:56.334674+00:00
-- url     : https://prove2.me/theorems/354b74cf-ef0d-5cc1-b5b6-9bec74a40582
-- title:
--   T: map DR span and linear Independent base Change
-- statement:
--   The T construction uses the map DR span and linear Independent base Change property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SatakeParameters/FormsBaseChangeStatement.lean#L7-L8
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SatakeParameters/FormsBaseChangeStatement.lean#L7-L8

import Mathlib
import Definitions.hex_e4.hex_e6.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_FormsBaseChange
import Mathlib
import Definitions.hex_63.hex_5b.Def_Development_AbelianVarietyTheory_Definitions_GaloisGeometry_KaehlerOneFormsToExtensionDeRhamMulSelf
import Definitions.hex_16.hex_e3.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_FormsBaseChangeStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory.W1 GlobalTheory.PD GlobalTheory.CechDR KaehlerDifferential
set_option maxHeartbeats 1000000

theorem GlobalTheory.T.mapDR_span_and_linearIndependent_baseChange : ∀ (k K L : Type) [Field k] [CharZero k] [Field K] [Field L] [Algebra k K] [Algebra k L] [Algebra K L] [IsScalarTower k K L] [FiniteDimensional K L], (∀ y : DR k L, ∃ (m : ℕ) (b : Fin m → L) (ω : Fin m → DR k K), y = ∑ j, b j • mapDR k K L (ω j)) ∧ ∀ (m : ℕ) (b : Fin m → L) (ω : Fin m → DR k K), LinearIndependent K b → ∑ j, b j • mapDR k K L (ω j) = 0 → ∀ j, ω j = 0 := by sorry
