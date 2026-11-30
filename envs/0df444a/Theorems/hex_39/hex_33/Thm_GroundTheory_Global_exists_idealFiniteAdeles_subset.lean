-- Prove2me | Theorems.hex_39.hex_33.Thm_GroundTheory_Global_exists_idealFiniteAdeles_subset
-- name    : GroundTheory.Global.exists_idealFiniteAdeles_subset
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-28T11:17:31.791832+00:00
-- url     : https://prove2.me/theorems/3933651d-3c00-5c82-a94a-6f105d5e4897
-- title:
--   Global: exists ideal Finite Adeles subset
-- statement:
--   The Global construction uses the exists ideal Finite Adeles subset property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/GlobalFields/TateThesis/SchwartzBruhatFinite.lean#L28-L55
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/GlobalFields/TateThesis/SchwartzBruhatFinite.lean#L28-L55

import Mathlib
import Definitions.hex_85.hex_e9.Def_GroundTheory_GlobalFields_TateThesis_SchwartzBruhatDual
import Definitions.hex_2d.hex_6b.Def_GroundTheory_GlobalFields_TateThesis_SchwartzBruhatFinite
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
open NumberField IsDedekindDomain IsDedekindDomain.HeightOneSpectrum MeasureTheory Measure WithZero
  Topology Filter
open scoped NumberField.AdeleRing ENNReal NNReal Pointwise nonZeroDivisors
noncomputable section
variable {K : Type*} [Field K] [NumberField K]

theorem GroundTheory.Global.exists_idealFiniteAdeles_subset {W : Set 𝔸ᶠ[K]} (hW : W ∈ 𝓝 (0 : 𝔸ᶠ[K])) :
    ∃ I : (FractionalIdeal (𝓞 K)⁰ K)ˣ, (idealFiniteAdeles I : Set 𝔸ᶠ[K]) ⊆ W := by sorry
