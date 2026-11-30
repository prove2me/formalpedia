-- Prove2me | Theorems.hex_2b.hex_ae.Thm_GlobalTheory_CuspRep_cap_eq_sum_nodes
-- name    : GlobalTheory.CuspRep.cap_eq_sum_nodes
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-28T15:08:42.698365+00:00
-- url     : https://prove2.me/theorems/2bae48d4-716f-501f-85dc-34e51751b2c5
-- title:
--   Cusp Rep: cap eq sum nodes
-- statement:
--   The Cusp Rep construction uses the cap eq sum nodes property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/CapelliDetEqLinearCombinationNatNodes.lean#L24-L40
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/CapelliDetEqLinearCombinationNatNodes.lean#L24-L40

import Mathlib
import Definitions.hex_03.hex_fd.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_ExpoConjOfIsCsd
import Definitions.hex_0c.hex_2d.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_QdetPolyMapMonic
import Definitions.hex_6b.hex_5c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CapelliDetEqLinearCombinationNatNodes
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField GlobalTheory.CuspRep
noncomputable section
open Polynomial Finset
open GlobalTheory GlobalTheory.CuspRep

theorem GlobalTheory.CuspRep.cap_eq_sum_nodes (E : Type) [Field E] [NumberField E] [IsTotallyComplex E] (b : ℕ) (τ : E →+* ℂ) (u : ℂ) :
    ∃ w : Fin (b + 1) → ℂ, cap (a := b) τ u = ∑ j : Fin (b + 1), w j • cap (a := b) τ ((j : ℕ) : ℂ) := by sorry
