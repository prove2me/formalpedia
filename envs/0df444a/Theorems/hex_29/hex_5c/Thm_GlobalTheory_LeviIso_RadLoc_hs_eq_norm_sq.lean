-- Prove2me | Theorems.hex_29.hex_5c.Thm_GlobalTheory_LeviIso_RadLoc_hs_eq_norm_sq
-- name    : GlobalTheory.LeviIso.RadLoc.hs_eq_norm_sq
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-29T00:31:59.476465+00:00
-- url     : https://prove2.me/theorems/295cd87d-f98e-5e26-8793-375bd3be3f0d
-- title:
--   Rad Loc: hs eq norm sq
-- statement:
--   The Rad Loc construction uses the hs eq norm sq property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/HasEuclideanBallVolumeHaarComplexGLInverse.lean#L15-L17
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/HasEuclideanBallVolumeHaarComplexGLInverse.lean#L15-L17

import Mathlib
import Definitions.hex_02.hex_fc.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_SigmaFiniteOfRealSmul
import Definitions.hex_b0.hex_d1.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_PoissonSummationInfinitePlaceGaussianLattice
import Definitions.hex_92.hex_ee.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_HasEuclideanBallVolumeHaarComplexGLInverse
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory NumberField Matrix Finset Formalism.MainNotions.S GlobalTheory.Count GlobalTheory.FlagMeas GlobalTheory.FlagBase GlobalTheory.LeviIso
open Formalism.REAL (hs)
noncomputable section
open GlobalTheory GlobalTheory.LeviIso GlobalTheory.LeviIso.RadLoc
open scoped Matrix.Norms.Frobenius

theorem GlobalTheory.LeviIso.RadLoc.hs_eq_norm_sq {j : ℕ} (M : Matrix (Fin j) (Fin j) ℂ) : hs M = ‖M‖ ^ 2 := by sorry
