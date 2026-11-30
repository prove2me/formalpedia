-- Prove2me | Theorems.hex_39.hex_1d.Thm_GlobalTheory_VolHeckeCheck_not_hasInfExp_third
-- name    : GlobalTheory.VolHeckeCheck.not_hasInfExp_third
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-29T08:14:05.096816+00:00
-- url     : https://prove2.me/theorems/391d501a-0021-5366-a5b9-f7de1ab151e2
-- title:
--   Vol Hecke Check: not has Inf Exp third
-- statement:
--   The Vol Hecke Check construction uses the not has Inf Exp third property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Counterexamples/HeightSurvey/NotHasInfExpThird.lean#L56-L60
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Counterexamples/HeightSurvey/NotHasInfExpThird.lean#L56-L60

import Mathlib
import Definitions.hex_c2.hex_29.Def_Formalism_LocalToGlobal_BesselHermitianTheta_DefsReal
import Definitions.hex_05.hex_9d.Def_Development_AbelianVarietyTheory_Counterexamples_HeightSurvey_NotHasInfExpThird
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta MeasureTheory Matrix
open scoped TensorProduct
open GlobalTheory GlobalTheory.VolHeckeCheck
attribute [local instance] Formalism.BasicNotions.Host.cmStar

theorem GlobalTheory.VolHeckeCheck.not_hasInfExp_third (D : D7) (χ : (AE D)ˣ →* Circle) (τ : D.what₂.Tau) : ¬ HasInfExp D χ τ (1 / 3) := by sorry
