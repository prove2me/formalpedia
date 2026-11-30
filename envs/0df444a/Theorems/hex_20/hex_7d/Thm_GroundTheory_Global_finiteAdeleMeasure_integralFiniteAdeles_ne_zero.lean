-- Prove2me | Theorems.hex_20.hex_7d.Thm_GroundTheory_Global_finiteAdeleMeasure_integralFiniteAdeles_ne_zero
-- name    : GroundTheory.Global.finiteAdeleMeasure_integralFiniteAdeles_ne_zero
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-25T01:09:32.709977+00:00
-- url     : https://prove2.me/theorems/207db8b2-53fb-4784-8591-a35e077cfb86
-- title:
--   Global: finite Adele Measure integral Finite Adeles ne zero
-- statement:
--   The Global construction uses the finite Adele Measure integral Finite Adeles ne zero property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/GlobalFields/TateThesis/FiniteAdeleScaling.lean#L116-L119
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/GlobalFields/TateThesis/FiniteAdeleScaling.lean#L116-L119

import Mathlib
import Definitions.hex_81.hex_78.Def_GroundTheory_GlobalFields_TateThesis_AdeleMeasure
import Definitions.hex_3f.hex_95.Def_GroundTheory_GlobalFields_LocalFieldAtPlace
import Definitions.hex_48.hex_43.Def_GroundTheory_GlobalFields_IdeleGroups_IdeleNorms
import Definitions.hex_cb.hex_c5.Def_GroundTheory_GlobalFields_TateThesis_FiniteAdeleScaling
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
set_option synthInstance.maxHeartbeats 400000
-- END pinned source Lake options
set_option autoImplicit false
open GroundTheory GroundTheory.Global
open NumberField IsDedekindDomain MeasureTheory Measure
open scoped NumberField.AdeleRing ENNReal NNReal Pointwise
noncomputable section
variable {K : Type*} [Field K] [NumberField K]
variable (K)

theorem GroundTheory.Global.finiteAdeleMeasure_integralFiniteAdeles_ne_zero :
    finiteAdeleMeasure K (integralFiniteAdeles (𝓞 K) K) ≠ 0 := by sorry
