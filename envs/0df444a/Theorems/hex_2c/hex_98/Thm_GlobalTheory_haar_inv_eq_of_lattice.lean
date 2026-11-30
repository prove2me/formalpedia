-- Prove2me | Theorems.hex_2c.hex_98.Thm_GlobalTheory_haar_inv_eq_of_lattice
-- name    : GlobalTheory.haar_inv_eq_of_lattice
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-29T08:16:03.790057+00:00
-- url     : https://prove2.me/theorems/2c984673-a55a-5fea-8021-b24cdeb8e2f9
-- title:
--   Global Theory: haar inv eq of lattice
-- statement:
--   The Global Theory construction uses the haar inv eq of lattice property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/HaarInvEqOfLattice.lean#L8-L35
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/HaarInvEqOfLattice.lean#L8-L35

import Mathlib
import Definitions.hex_01.hex_5f.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_QuotientIntegrationFormulaDiscreteSubgroupLeft
import Definitions.hex_49.hex_e5.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HaarInvEqOfLattice
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory
open GlobalTheory

theorem GlobalTheory.haar_inv_eq_of_lattice : ∀ (N : Type) [Group N] [TopologicalSpace N] [IsTopologicalGroup N] [LocallyCompactSpace N] [SecondCountableTopology N]
    [T2Space N] [MeasurableSpace N] [BorelSpace N] (Λ : Subgroup N) [Countable Λ] (ν : MeasureTheory.Measure N) [ν.IsHaarMeasure]
    (𝓕 : Set N), MeasureTheory.IsFundamentalDomain Λ 𝓕 ν → ν 𝓕 ≠ 0 → ν 𝓕 ≠ ⊤ →
    MeasureTheory.Measure.map (fun n : N => n⁻¹) ν = ν := by sorry
