-- Prove2me | Theorems.hex_2e.hex_d4.Thm_GlobalTheory_CompanionTheory_WeilGaussScale_mul_mem_valBall_add_ord_iff
-- name    : GlobalTheory.CompanionTheory.WeilGaussScale.mul_mem_valBall_add_ord_iff
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-06T08:26:18.687014+00:00
-- url     : https://prove2.me/theorems/2ed4a3cc-ef3b-5ee2-9297-122b04042304
-- title:
--   Weil Gauss Scale: mul mem val Ball add ord iff
-- statement:
--   The Weil Gauss Scale construction uses the mul mem val Ball add ord iff property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/NormFormBallIntegralScaling.lean#L14-L18
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/NormFormBallIntegralScaling.lean#L14-L18

import Mathlib
import Definitions.hex_44.hex_6c.Def_PositivityTheory_AutomorphicForms_PublishedInputs_CuspidalContinuity_ArchimedeanCuspidal_KFiniteVectors_LocalWhittakerDuality_WSteps
import Definitions.hex_66.hex_80.Def_GroundTheory_LocalFields_QuadraticAbelian_WeilRepQuadratic
import Definitions.hex_c8.hex_16.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_UnstatedLocalWeilLemma
import Definitions.hex_93.hex_be.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_NormFormBallIntegralScaling
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory Matrix GroundTheory.LocalField GroundTheory.Automorphic Ad3 Ad3.K.GL2LocalData
open GroundTheory.LocalField.FiltrationCocycleLiftCriterion.WeilRep
open scoped ValuativeRel
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.WeilGaussScale

theorem GlobalTheory.CompanionTheory.WeilGaussScale.mul_mem_valBall_add_ord_iff {K : Type} [Field K] [ValuativeRel K] [TopologicalSpace K]
    [IsNonarchimedeanLocalField K] {t : K} (ht : t ≠ 0) (n : ℤ) (u : K) :
    t * u ∈ (valBall K (n + ord t) : Set K) ↔ u ∈ (valBall K n : Set K) := by sorry
