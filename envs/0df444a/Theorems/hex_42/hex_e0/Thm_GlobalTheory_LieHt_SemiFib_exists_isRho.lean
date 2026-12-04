-- Prove2me | Theorems.hex_42.hex_e0.Thm_GlobalTheory_LieHt_SemiFib_exists_isRho
-- name    : GlobalTheory.LieHt.SemiFib.exists_isRho
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-12-03T22:39:18.034087+00:00
-- url     : https://prove2.me/theorems/42e01adc-2ae4-56c9-8f24-85a0659365b5
-- title:
--   Semi Fib: exists is Rho
-- statement:
--   The Semi Fib construction uses the exists is Rho property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsIsLeastHermLength.lean#L105-L116
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsIsLeastHermLength.lean#L105-L116

import Mathlib
import Definitions.hex_e9.hex_2b.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SecJets4
import Definitions.hex_1c.hex_af.Def_Development_AbelianVarietyTheory_Proofs_CubicalLineBundles_LinearIndependentOfIsLieBasis
import Definitions.hex_0f.hex_0c.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_ThetaUniformisationComplexAbelianVariety
import Definitions.hex_22.hex_cc.Def_Development_AbelianVarietyTheory_Proofs_AbelianSchemeLawProofs_AbelianSchemeLawsUnconditional
import Definitions.hex_13.hex_9a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsIsLeastHermLength
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonObj NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.GeometryOfNumbersTheory
open scoped ComplexOrder
noncomputable section
open GlobalTheory GlobalTheory.LieHt GlobalTheory.LieHt.SemiFib
variable {K : Type} [Field K] [NumberField K] (F : SemiFib K)

theorem GlobalTheory.LieHt.SemiFib.exists_isRho (hg : 0 < F.P₀.g) : ∃ ρ : (K →+* ℂ) → ℝ, F.IsRho ρ ∧ ∀ σ, 0 < ρ σ := by sorry
