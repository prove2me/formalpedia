-- Prove2me | Theorems.hex_03.hex_b5.Thm_GlobalTheory_CompanionTheory_RankinTestVector_sum_gU_eq_zero
-- name    : GlobalTheory.CompanionTheory.RankinTestVector.sum_gU_eq_zero
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-06T08:16:40.004125+00:00
-- url     : https://prove2.me/theorems/03b5665c-2365-566f-999c-e352d0618ebb
-- title:
--   Rankin Test Vector: sum g U eq zero
-- statement:
--   The Rankin Test Vector construction uses the sum g U eq zero property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/NewformMultiplicityOne.lean#L297-L344
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/NewformMultiplicityOne.lean#L297-L344

import Mathlib
import Definitions.hex_f8.hex_e7.Def_PositivityTheory_AutomorphicForms_PublishedInputs_CuspidalContinuity_ArchimedeanCuspidal_VerticalStrips_UnramifiedEulerProductIntegral
import Definitions.hex_d9.hex_84.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_WhittakerRightTranslation
import Definitions.hex_e8.hex_b9.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_WhittakerWellDefined
import Definitions.hex_f1.hex_e8.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_WhittakerLinearity
import Definitions.hex_0c.hex_88.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_NewformMultiplicityOne
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MeasureTheory Matrix GroundTheory.LocalField GroundTheory.Automorphic Ad3
open scoped ValuativeRel
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.RankinTestVector
variable {F : Type} [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]

theorem GlobalTheory.CompanionTheory.RankinTestVector.sum_gU_eq_zero {n : ℕ} (hn : 1 ≤ n) {μ : Fˣ →* ℂˣ} (hk : unitFiltrationUnits F n ≤ μ.ker)
    {v : Fˣ} (hv : v ∈ unitFiltrationUnits F (n - 1)) (hv1 : μ v ≠ 1) {ϖ : Fˣ} {B : Finset F}
    (hB : Ad3.R.Reps ϖ B) {x y : F} (hx0 : x ≠ 0) (hx : ord x = (n : ℤ) - 1) :
    ∑ b ∈ B, gU μ (x * b + y) = 0 := by sorry
