-- Prove2me | Theorems.hex_32.hex_58.Thm_GroundTheory_Global_continuous_adelicChar_mul_const
-- name    : GroundTheory.Global.continuous_adelicChar_mul_const
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-29T03:44:48.290582+00:00
-- url     : https://prove2.me/theorems/32583360-5966-5248-b914-cdf33c1061b5
-- title:
--   Global: continuous adelic Char mul const
-- statement:
--   The Global construction uses the continuous adelic Char mul const property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/GlobalFields/TateThesis/SchwartzBruhat.lean#L67-L69
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/GlobalFields/TateThesis/SchwartzBruhat.lean#L67-L69

import Mathlib
import Definitions.hex_2d.hex_6b.Def_GroundTheory_GlobalFields_TateThesis_SchwartzBruhatFinite
import Definitions.hex_9f.hex_00.Def_GroundTheory_GlobalFields_TateThesis_AdeleScaling
import Definitions.hex_aa.hex_98.Def_GroundTheory_GlobalFields_TateThesis_SchwartzBruhat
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
open NumberField NumberField.mixedEmbedding IsDedekindDomain MeasureTheory Measure Filter
open scoped NumberField.AdeleRing ENNReal NNReal SchwartzMap FourierTransform Real Classical
noncomputable section
variable {K : Type*} [Field K] [NumberField K]

theorem GroundTheory.Global.continuous_adelicChar_mul_const (y : 𝔸[K]) :
    Continuous fun x : 𝔸[K] ↦ (adelicChar K (x * y) : ℂ) := by sorry
