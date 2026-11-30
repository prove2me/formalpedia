-- Prove2me | Theorems.hex_33.hex_de.Thm_GlobalTheory_T_doubleCosetMass_eq_relIndex_mul_mass
-- name    : GlobalTheory.T.doubleCosetMass_eq_relIndex_mul_mass
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-27T17:34:46.630255+00:00
-- url     : https://prove2.me/theorems/33dea054-e9de-44a4-8ee1-977b7c2e8683
-- title:
--   T: double Coset Mass eq rel Index mul mass
-- statement:
--   The T construction uses the double Coset Mass eq rel Index mul mass property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/DoubleCosetMassEqRelIndexMulMassStatement.lean#L7-L8
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/DoubleCosetMassEqRelIndexMulMassStatement.lean#L7-L8

import Mathlib
import Definitions.hex_9f.hex_f8.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_DoubleCosetMassEqRelIndexMulMass
import Mathlib
import Definitions.hex_c6.hex_d9.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_FiniteDcOfCover
import Definitions.hex_1e.hex_30.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_DoubleCosetMassEqRelIndexMulMassStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory.UnimodMass
set_option maxHeartbeats 1000000

theorem GlobalTheory.T.doubleCosetMass_eq_relIndex_mul_mass : ∀ (G : Type) [Group G] (Γ W K : Subgroup G), W ≤ K → Finite (GlobalTheory.UnimodMass.DC Γ W) → (∀ t : G, Finite {γ : Γ // t⁻¹ * (γ : G) * t ∈ K}) → W.relIndex K ≠ 0 ∧ GlobalTheory.UnimodMass.mass Γ W = (W.relIndex K : ℚ) * GlobalTheory.UnimodMass.mass Γ K := by sorry
