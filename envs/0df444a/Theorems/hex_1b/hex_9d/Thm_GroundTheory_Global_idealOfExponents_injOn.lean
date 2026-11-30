-- Prove2me | Theorems.hex_1b.hex_9d.Thm_GroundTheory_Global_idealOfExponents_injOn
-- name    : GroundTheory.Global.idealOfExponents_injOn
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-28T11:18:48.504961+00:00
-- url     : https://prove2.me/theorems/1b9d9837-08be-42fe-9435-1d5eb040bd48
-- title:
--   Global: ideal Of Exponents inj On
-- statement:
--   The Global construction uses the ideal Of Exponents inj On property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/GlobalFields/TateThesis/GlobalZetaFinite.lean#L174-L182
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/GlobalFields/TateThesis/GlobalZetaFinite.lean#L174-L182

import Mathlib
import Definitions.hex_5c.hex_f4.Def_GroundTheory_GlobalFields_TateThesis_IdeleMeasureCosets
import Definitions.hex_1a.hex_5f.Def_GroundTheory_GlobalFields_TateThesis_HeckeLFunction
import Definitions.hex_2d.hex_6b.Def_GroundTheory_GlobalFields_TateThesis_SchwartzBruhatFinite
import Definitions.hex_80.hex_b2.Def_GroundTheory_GlobalFields_TateThesis_GlobalZetaFinite
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
set_option synthInstance.maxHeartbeats 400000
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Topology Filter MeasureTheory
open scoped NumberField.AdeleRing ENNReal NNReal nonZeroDivisors
open GroundTheory GroundTheory.Global
noncomputable section
variable {K : Type*} [Field K] [NumberField K]
open IdeleGroup WithZero

theorem GroundTheory.Global.idealOfExponents_injOn :
    Set.InjOn (idealOfExponents (K := K)) {k | ∀ v, 0 ≤ k v} := by sorry
