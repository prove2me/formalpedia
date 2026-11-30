-- Prove2me | Theorems.hex_0a.hex_74.Thm_GlobalTheory_GaussMean_Sphere_gaussDens_sphere
-- name    : GlobalTheory.GaussMean.Sphere.gaussDens_sphere
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-28T23:47:36.15827+00:00
-- url     : https://prove2.me/theorems/0a74f0b7-cf02-51ba-aec2-44aa920cbbfc
-- title:
--   Sphere: gauss Dens sphere
-- statement:
--   The Sphere construction uses the gauss Dens sphere property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/GaussDensSphere.lean#L92-L108
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/GaussDensSphere.lean#L92-L108

import Mathlib
import Definitions.hex_26.hex_3e.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_GaugeUnfold
import Definitions.hex_35.hex_52.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_GaussDensSphere
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory NumberField Matrix Finset Formalism.MainNotions.S GlobalTheory.Count GlobalTheory.FlagMeas GlobalTheory.GaussMean
noncomputable section
open GlobalTheory GlobalTheory.GaussMean GlobalTheory.GaussMean.Sphere

theorem GlobalTheory.GaussMean.Sphere.gaussDens_sphere (n : ℕ) :
    gaussDens (allPos (n + 1)) 1 = Real.pi ^ (n + 1) * Real.exp (-1) / (n.factorial : ℝ) := by sorry
