-- Prove2me | Theorems.hex_3a.hex_48.Thm_GlobalTheory_LocLanglands_gaussSum_eq_zero
-- name    : GlobalTheory.LocLanglands.gaussSum_eq_zero
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-29T05:38:34.922343+00:00
-- url     : https://prove2.me/theorems/3a4884a7-4737-5e49-a000-b0790eae08e7
-- title:
--   Loc Langlands: gauss Sum eq zero
-- statement:
--   The Loc Langlands construction uses the gauss Sum eq zero property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/GaussSumNeZeroOfRamified.lean#L160-L172
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/GaussSumNeZeroOfRamified.lean#L160-L172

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

theorem GlobalTheory.LocLanglands.gaussSum_eq_zero (hψ : HasConductor ψ c) (hχ : HasExponent χ (a + 1)) (h : IsShellReps c (a + 1) R) {x : k}
    (hx : valuation k x < 1) : ∑ r ∈ R, (((χ r)⁻¹ : ℂˣ) : ℂ) * (ψ (x * r) : ℂ) = 0 := by sorry
