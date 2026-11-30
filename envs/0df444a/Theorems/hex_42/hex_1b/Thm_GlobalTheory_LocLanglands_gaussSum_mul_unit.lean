-- Prove2me | Theorems.hex_42.hex_1b.Thm_GlobalTheory_LocLanglands_gaussSum_mul_unit
-- name    : GlobalTheory.LocLanglands.gaussSum_mul_unit
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-29T05:38:34.942963+00:00
-- url     : https://prove2.me/theorems/421b05be-b226-58e0-98d9-5fa2df3994f7
-- title:
--   Loc Langlands: gauss Sum mul unit
-- statement:
--   The Loc Langlands construction uses the gauss Sum mul unit property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/GaussSumNeZeroOfRamified.lean#L150-L158
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/GaussSumNeZeroOfRamified.lean#L150-L158

import Mathlib
import Definitions.hex_11.hex_38.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_AutomorphicForms__HasExponentZeroIff_7c7b69a025385da3
import Definitions.hex_e3.hex_4e.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_AddCharConductorAndHaarIntegersExist
import Definitions.hex_f0.hex_e1.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_GaussSumNeZeroOfRamified
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open ValuativeRel
open scoped Topology
open GlobalTheory.PRep GlobalTheory.SmGL GlobalTheory.SplitWeil
open GlobalTheory GlobalTheory.LocLanglands
variable {k : Type} [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k]
variable {ψ : AddChar k Circle} {χ : kˣ →* ℂˣ} {c : kˣ} {a : ℕ} {R R' : Finset kˣ}

theorem GlobalTheory.LocLanglands.gaussSum_mul_unit (hψ : HasConductor ψ c) (hχ : HasExponent χ a) (h : IsShellReps c a R) {x : k}
    (hx : valuation k x ≤ 1) {u : kˣ} (hu : valuation k (u : k) = 1) :
    ∑ r ∈ R, (((χ r)⁻¹ : ℂˣ) : ℂ) * (ψ (x * u * r) : ℂ) =
      χ u * ∑ r ∈ R, (((χ r)⁻¹ : ℂˣ) : ℂ) * (ψ (x * r) : ℂ) := by sorry
