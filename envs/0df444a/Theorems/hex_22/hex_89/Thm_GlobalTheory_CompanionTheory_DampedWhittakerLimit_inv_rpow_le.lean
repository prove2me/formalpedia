-- Prove2me | Theorems.hex_22.hex_89.Thm_GlobalTheory_CompanionTheory_DampedWhittakerLimit_inv_rpow_le
-- name    : GlobalTheory.CompanionTheory.DampedWhittakerLimit.inv_rpow_le
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T14:30:27.508479+00:00
-- url     : https://prove2.me/theorems/22891b80-7f75-594e-93d6-f4f4f192a089
-- title:
--   Damped Whittaker Limit: inv rpow le
-- statement:
--   The Damped Whittaker Limit construction uses the inv rpow le property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/DampedWhittakerLimitAsTwistVanishes.lean#L36-L52
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/DampedWhittakerLimitAsTwistVanishes.lean#L36-L52

import Mathlib
import Definitions.hex_8f.hex_d6.Def_PositivityTheory_AutomorphicForms_PublishedInputs_CuspidalContinuity_ArchimedeanCuspidal_KFiniteVectors_LocalWhittakerDuality_WhittakerFunctionalEquationAdditive
import Definitions.hex_54.hex_e2.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_WhittakerGaugeBound
import Definitions.hex_f1.hex_e8.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_WhittakerLinearity
import Definitions.hex_82.hex_f0.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_DampedWhittakerLimitAsTwistVanishes
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory Matrix GroundTheory.LocalField GroundTheory.Automorphic Ad3 Ad3.K.GL2LocalData
open scoped ValuativeRel
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.DampedWhittakerLimit
variable {F : Type} [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]

theorem GlobalTheory.CompanionTheory.DampedWhittakerLimit.inv_rpow_le {m Q δ : ℝ} (hm : 0 < m) (h1 : m ≤ Q) (h2 : m⁻¹ ≤ Q) (hδ : |δ| ≤ 1) :
    (m ^ δ)⁻¹ ≤ Q := by sorry
