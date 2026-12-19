-- Prove2me | Theorems.hex_24.hex_b7.Thm_GlobalTheory_JSW_Rigid_abs_re_logRS_bdd
-- name    : GlobalTheory.JSW.Rigid.abs_re_logRS_bdd
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-19T01:59:18.911844+00:00
-- url     : https://prove2.me/theorems/24b7e3b2-d3f6-59bd-8bff-e4184658e753
-- title:
--   Rigid: abs re log RS bdd
-- statement:
--   The Rigid construction uses the abs re log RS bdd property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/JacquetShalikaRigidityHolds.lean#L62-L76
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/JacquetShalikaRigidityHolds.lean#L62-L76

import Mathlib
import Definitions.hex_36.hex_71.Def_Development_AbelianVarietyTheory_Definitions_Divisors_UnrOutside
import Definitions.hex_5f.hex_38.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsIsUnitaryTwistAbsPow
import Definitions.hex_01.hex_ee.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_LocalRankinSelbergLogarithmFormulaStatement
import Definitions.hex_d2.hex_cc.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_RankinSelbergPartialLTendstoNeZeroAtOneStatement
import Definitions.hex_5b.hex_2f.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_RankinSelbergPartialLPoleAtOneConjStatement
import Definitions.hex_75.hex_87.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_RsTerm
import Definitions.hex_63.hex_9c.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_JacquetShalikaRigidityHolds
import Theorems.hex_3d.hex_7e.Thm_ReciprocityTheory_L2DbarEstimates_Ck_re

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain Filter Topology GlobalTheory.CuspRep GlobalTheory.JSW GlobalTheory.HeckeGal.Model
open GlobalTheory GlobalTheory.JSW GlobalTheory.JSW.Rigid
variable {E : Type} [Field E] [NumberField E] [IsTotallyComplex E]

theorem GlobalTheory.JSW.Rigid.abs_re_logRS_bdd : ∀ (E : Type) [Field E] [NumberField E] [IsTotallyComplex E] (a b : ℕ) (σ : CG E a) (σ' : CG E b), 1 ≤ a → 1 ≤ b → σ.IsUnitary → σ'.IsUnitary → (⟨a, σ⟩ : Σ a, CG E a) ≠ ⟨b, σ'⟩ → ∀ T : Finset (HeightOneSpectrum (𝓞 E)), UnrOutside T σ → UnrOutside T σ' → ∃ C : ℝ, ∀ᶠ x in 𝓝[>] (1 : ℝ), |(logRS T σ σ' x).re| ≤ C := by sorry
