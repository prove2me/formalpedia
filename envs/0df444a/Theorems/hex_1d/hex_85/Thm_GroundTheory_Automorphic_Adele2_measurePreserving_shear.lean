-- Prove2me | Theorems.hex_1d.hex_85.Thm_GroundTheory_Automorphic_Adele2_measurePreserving_shear
-- name    : GroundTheory.Automorphic.Adele2.measurePreserving_shear
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-29T03:44:08.848805+00:00
-- url     : https://prove2.me/theorems/1d850a90-b720-4a4c-8520-56c54d17f030
-- title:
--   Adele2: measure Preserving shear
-- statement:
--   The Adele2 construction uses the measure Preserving shear property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/AutomorphicForms/GL2/IdeleModuleDetOfMemMaxCompact.lean#L200-L208
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/AutomorphicForms/GL2/IdeleModuleDetOfMemMaxCompact.lean#L200-L208

import Mathlib
import Definitions.hex_9f.hex_00.Def_GroundTheory_GlobalFields_TateThesis_AdeleScaling
import Definitions.hex_cd.hex_c1.Def_GroundTheory_AutomorphicForms_ReductionIwasawa
import Definitions.hex_25.hex_52.Def_GroundTheory_AutomorphicForms_NormDetDiagUnitsPosRealToUnits
import Definitions.hex_47.hex_be.Def_GroundTheory_AutomorphicForms_ReductionMeasure
import Definitions.hex_8d.hex_9e.Def_GroundTheory_AutomorphicForms_GL2_IdeleModuleDetOfMemMaxCompact
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GroundTheory GroundTheory.Automorphic GroundTheory.Automorphic.Adele2
open NumberField IsDedekindDomain MeasureTheory Measure Matrix GroundTheory.Global
  GroundTheory.Automorphic.Reduction
open scoped NumberField.AdeleRing ENNReal
noncomputable section
variable (K : Type*) [Field K] [NumberField K]
variable {K}

theorem GroundTheory.Automorphic.Adele2.measurePreserving_shear (t : 𝔸[K]) :
    MeasurePreserving (fun p : 𝔸[K] × 𝔸[K] => (p.1, p.1 * t + p.2))
      ((adeleMeasure K).prod (adeleMeasure K)) ((adeleMeasure K).prod (adeleMeasure K)) := by sorry
