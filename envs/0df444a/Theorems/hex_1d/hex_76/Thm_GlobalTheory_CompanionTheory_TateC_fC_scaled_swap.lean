-- Prove2me | Theorems.hex_1d.hex_76.Thm_GlobalTheory_CompanionTheory_TateC_fC_scaled_swap
-- name    : GlobalTheory.CompanionTheory.TateC.fC_scaled_swap
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-06T08:18:39.991121+00:00
-- url     : https://prove2.me/theorems/1d762742-7b5a-5acb-9bcc-54c0d94ab2db
-- title:
--   Tate C: f C scaled swap
-- statement:
--   The Tate C construction uses the f C scaled swap property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/TateLocalL1.lean#L270-L307
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/TateLocalL1.lean#L270-L307

import Mathlib
import Definitions.hex_c1.hex_bd.Def_PositivityTheory_AutomorphicForms_PublishedInputs_CuspidalContinuity_ArchimedeanCuspidal_KFiniteVectors_LocallyConstantMajorants_GammaSplitting_FunctionalEquationGL2GL1Complex
import Definitions.hex_42.hex_99.Def_GroundTheory_GlobalFields_TateThesis_GaussianComplexFourier
import Definitions.hex_95.hex_7a.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_TateLocalL1
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MeasureTheory Complex Ad3.K Ad3.K.LC Ad3.K.LC.C
open scoped Real
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.TateC

theorem GlobalTheory.CompanionTheory.TateC.fC_scaled_swap (f g : ℂ → ℂ) (hf : Integrable f) (hg : Integrable g) (t : ℂ) :
    ∫ x : ℂ, g x * fC f (t * x) = ∫ x : ℂ, f x * fC g (t * x) := by sorry
