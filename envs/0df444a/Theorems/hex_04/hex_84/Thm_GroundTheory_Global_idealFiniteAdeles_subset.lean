-- Prove2me | Theorems.hex_04.hex_84.Thm_GroundTheory_Global_idealFiniteAdeles_subset
-- name    : GroundTheory.Global.idealFiniteAdeles_subset
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-28T11:17:37.094762+00:00
-- url     : https://prove2.me/theorems/04844aac-5824-55dc-8bea-2c5c6e036d80
-- title:
--   Global: ideal Finite Adeles subset
-- statement:
--   The Global construction uses the ideal Finite Adeles subset property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/GlobalFields/TateThesis/GlobalZetaFinite.lean#L284-L289
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/GlobalFields/TateThesis/GlobalZetaFinite.lean#L284-L289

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

theorem GroundTheory.Global.idealFiniteAdeles_subset {I J : (FractionalIdeal (𝓞 K)⁰ K)ˣ}
    (h : (I : FractionalIdeal (𝓞 K)⁰ K) ≤ J) :
    (idealFiniteAdeles I : Set (FiniteAdeleRing (𝓞 K) K)) ⊆ idealFiniteAdeles J := by sorry
