-- Prove2me | Theorems.hex_37.hex_b7.Thm_GroundTheory_Global_exists_eq_sum_cosetIndicator
-- name    : GroundTheory.Global.exists_eq_sum_cosetIndicator
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-28T14:52:29.348347+00:00
-- url     : https://prove2.me/theorems/37b7ec62-1b2d-5d5d-b2eb-f35a21600fc8
-- title:
--   Global: exists eq sum coset Indicator
-- statement:
--   The Global construction uses the exists eq sum coset Indicator property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/GlobalFields/TateThesis/SchwartzBruhatFinite.lean#L140-L169
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/GlobalFields/TateThesis/SchwartzBruhatFinite.lean#L140-L169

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

theorem GroundTheory.Global.exists_eq_sum_cosetIndicator {f : 𝔸ᶠ[K] → ℂ} (hf : f ∈ finiteSchwartzBruhat K) :
    ∃ (I : (FractionalIdeal (𝓞 K)⁰ K)ˣ) (s : Finset 𝔸ᶠ[K]),
      f = ∑ a ∈ s, f a • cosetIndicator I a := by sorry
