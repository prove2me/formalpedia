-- Prove2me | Theorems.hex_3d.hex_d0.Thm_GlobalTheory_CompanionTheory_RankinTestVector_exists_Gt
-- name    : GlobalTheory.CompanionTheory.RankinTestVector.exists_Gt
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-06T08:16:31.102608+00:00
-- url     : https://prove2.me/theorems/3dd0cd31-30be-587a-a91f-ec27f2b07967
-- title:
--   Rankin Test Vector: exists Gt
-- statement:
--   The Rankin Test Vector construction uses the exists Gt property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/NewformMultiplicityOne.lean#L521-L533
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/NewformMultiplicityOne.lean#L521-L533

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
variable [MeasurableSpace F] [BorelSpace F]

theorem GlobalTheory.CompanionTheory.RankinTestVector.exists_Gt {ψ : AddChar F Circle} (hψ : IsStd ψ) {μ : Fˣ →* ℂˣ} {n : ℕ} (hn : 1 ≤ n)
    (hk : unitFiltrationUnits F n ≤ μ.ker) : ∃ t, Gt ψ μ t ≠ 0 := by sorry
