-- Prove2me | Theorems.hex_01.hex_3e.Thm_GlobalTheory_T_card_mul_herbrandPhi_natCast_totallyRamified
-- name    : GlobalTheory.T.card_mul_herbrandPhi_natCast_totallyRamified
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-04T02:21:11.987375+00:00
-- url     : https://prove2.me/theorems/013e636a-1960-57a9-96e1-fb2976ea275b
-- title:
--   T: card mul herbrand Phi nat Cast totally Ramified
-- statement:
--   The T construction uses the card mul herbrand Phi nat Cast totally Ramified property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/CardMulHerbrandPhiNatCastTotallyRamifiedStatement.lean#L6-L7
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/CardMulHerbrandPhiNatCastTotallyRamifiedStatement.lean#L6-L7

import Mathlib
import Definitions.hex_4a.hex_d5.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_CardMulHerbrandPhiNatCastTotallyRamified
import Definitions.hex_59.hex_5d.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_NoTowerQ
import Definitions.hex_6c.hex_49.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_CardMulHerbrandPhiNatCastTotallyRamifiedStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.BasicNotions.Loc ValuativeRel GroundTheory.LocalField GlobalTheory.PMon.Ram
set_option maxHeartbeats 1000000

theorem GlobalTheory.T.card_mul_herbrandPhi_natCast_totallyRamified : ∀ (F L : Type) [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F] [Field L] [ValuativeRel L] [TopologicalSpace L] [IsNonarchimedeanLocalField L] [Algebra F L] [ValuativeExtension F L] [FiniteDimensional F L] [IsGalois F L], lowerRamificationGroup F L 0 = ⊤ → ∀ a : ℕ, (Nat.card (L ≃ₐ[F] L) : ℝ) * herbrandPhi F L a = ((∑ t ∈ Finset.range a, Nat.card ↥(wild F L t) : ℕ) : ℝ) := by sorry
