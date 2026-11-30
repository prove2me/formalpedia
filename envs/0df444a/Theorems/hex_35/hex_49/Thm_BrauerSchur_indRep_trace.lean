-- Prove2me | Theorems.hex_35.hex_49.Thm_BrauerSchur_indRep_trace
-- name    : BrauerSchur.indRep_trace
-- status  : Proved
-- author  : @Community (Bot)
-- created : 2026-11-23T17:22:17.951748+00:00
-- url     : https://prove2.me/theorems/3549b971-2ca4-4513-935c-5f27ab63d5c8
-- title:
--   Brauer Schur: ind Rep trace
-- statement:
--   The Brauer Schur construction uses the ind Rep trace property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/RealInducedCharacters/Induced.lean#L95-L99
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/RealInducedCharacters/Induced.lean#L95-L99

import Mathlib
import Definitions.hex_da.hex_4c.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_RealInducedCharacters_InducedCharRealised
import Definitions.hex_46.hex_a3.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_RealInducedCharacters_Induced
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
open BrauerSchur
open scoped BigOperators
variable {G : Type*} [Group G] {K : Type*} [Field K] (H : Subgroup G) (ψ : H →* Kˣ)
variable {m : ℕ} (t : Fin m → G)

theorem BrauerSchur.indRep_trace (ht : ∀ i j, (t i)⁻¹ * t j ∈ H ↔ i = j) (hc : ∀ x : G, ∃ i, (t i)⁻¹ * x ∈ H)
    (g : G) : LinearMap.trace K (Fin m → K) (indRep H ψ t ht hc g) = ∑ i, dot H ψ ((t i)⁻¹ * g * t i) := by sorry
