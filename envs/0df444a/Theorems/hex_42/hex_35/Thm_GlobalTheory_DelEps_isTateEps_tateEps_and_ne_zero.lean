-- Prove2me | Theorems.hex_42.hex_35.Thm_GlobalTheory_DelEps_isTateEps_tateEps_and_ne_zero
-- name    : GlobalTheory.DelEps.isTateEps_tateEps_and_ne_zero
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-06T14:07:37.27339+00:00
-- url     : https://prove2.me/theorems/42357183-a13d-51e1-9c8e-8f1dc7109cea
-- title:
--   Del Eps: is Tate Eps tate Eps and ne zero
-- statement:
--   The Del Eps construction uses the is Tate Eps tate Eps and ne zero property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/IsTateEpsTateEpsAndNeZero.lean#L13-L23
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/IsTateEpsTateEpsAndNeZero.lean#L13-L23

import Mathlib
import Definitions.hex_5b.hex_d6.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_ExistsLocExtFinrankEq
import Definitions.hex_f0.hex_e1.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_GaussSumNeZeroOfRamified
import Definitions.hex_19.hex_a7.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_IsTateEpsTateEpsAndNeZero
import Theorems.hex_eb.hex_10.Thm_GlobalTheory_LocalData_isLocalField

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain ValuativeRel Formalism.ConjugateSelfDual ReciprocityTheory.Gal GlobalTheory.PRep GlobalTheory.SmGL GlobalTheory.SplitWeil GlobalTheory.LocGL GlobalTheory.WeilDeligne GlobalTheory.LocLanglands GlobalTheory.DelEps
attribute [local instance] GlobalTheory.LocalData.complRel GlobalTheory.LocalData.isLocalField
open GlobalTheory GlobalTheory.DelEps

theorem GlobalTheory.DelEps.isTateEps_tateEps_and_ne_zero : ∀ (k : Type) [Field k] [ValuativeRel k] [TopologicalSpace k]
    [IsNonarchimedeanLocalField k] (ψ : AddChar k Circle), Continuous ψ → ψ ≠ 1 → ∀ (χ : kˣ →* ℂˣ), IsSmoothChar χ →
    IsTateEps ψ χ (tateEps ψ χ) ∧ tateEps ψ χ ≠ 0 := by sorry
