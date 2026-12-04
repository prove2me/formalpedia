-- Prove2me | Theorems.hex_46.hex_bf.Thm_GroundTheory_Global_normOneClassMeasure_univ_toReal_eq
-- name    : GroundTheory.Global.normOneClassMeasure_univ_toReal_eq
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-12-03T21:16:37.551007+00:00
-- url     : https://prove2.me/theorems/46bfbac3-6205-5a60-bc52-fc2f1e33bcc3
-- title:
--   Global: norm One Class Measure univ to Real eq
-- statement:
--   The Global construction uses the norm One Class Measure univ to Real eq property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/GlobalFields/TateThesis/DedekindContinuation.lean#L162-L168
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/GlobalFields/TateThesis/DedekindContinuation.lean#L162-L168

import Mathlib
import Definitions.hex_23.hex_7a.Def_GroundTheory_GlobalFields_TateThesis_HeckeTheorem
import Definitions.hex_a8.hex_26.Def_GroundTheory_GlobalFields_TateThesis_DedekindContinuation
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
set_option synthInstance.maxHeartbeats 400000
-- END pinned source Lake options
set_option autoImplicit false
open NumberField InfinitePlace IsDedekindDomain MeasureTheory Complex Topology Filter Set
open scoped NumberField.AdeleRing Real
open GroundTheory GroundTheory.Global
noncomputable section
variable {K : Type*} [Field K] [NumberField K]
open IdeleGroup
open HeckeCharacter
variable (K)

theorem GroundTheory.Global.normOneClassMeasure_univ_toReal_eq :
    (normOneClassMeasure K univ).toReal = Real.sqrt |(discr K : ℝ)| * dedekindZeta_residue K := by sorry
