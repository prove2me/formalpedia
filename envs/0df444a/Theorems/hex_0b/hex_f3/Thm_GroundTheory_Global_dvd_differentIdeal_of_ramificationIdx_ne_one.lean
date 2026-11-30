-- Prove2me | Theorems.hex_0b.hex_f3.Thm_GroundTheory_Global_dvd_differentIdeal_of_ramificationIdx_ne_one
-- name    : GroundTheory.Global.dvd_differentIdeal_of_ramificationIdx_ne_one
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-25T03:14:07.232808+00:00
-- url     : https://prove2.me/theorems/0bf35cb6-ad96-58eb-b917-2f4c9a0ca677
-- title:
--   Global: dvd different Ideal of ramification Idx ne one
-- statement:
--   The Global construction uses the dvd different Ideal of ramification Idx ne one property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/GlobalFields/TateThesis/DegreeOneDensity.lean#L324-L342
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/GlobalFields/TateThesis/DegreeOneDensity.lean#L324-L342

import Mathlib
import Definitions.hex_76.hex_22.Def_GroundTheory_GlobalFields_TateThesis_DegreeOnePrimes
import Definitions.hex_39.hex_01.Def_GroundTheory_GlobalFields_TateThesis_PrimeZetaPole
import Definitions.hex_f0.hex_89.Def_GroundTheory_GlobalFields_KummerTheory_Splitting
import Definitions.hex_72.hex_8b.Def_GroundTheory_GlobalFields_TateThesis_DegreeOneDensity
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
open NumberField IsDedekindDomain Filter Topology Set Ideal
noncomputable section
variable {K : Type*} [Field K] [NumberField K] {L : Type*} [Field L] [NumberField L]
  [Algebra K L]

theorem GroundTheory.Global.dvd_differentIdeal_of_ramificationIdx_ne_one {w : HeightOneSpectrum (𝓞 L)}
    (h : w.asIdeal.ramificationIdx (𝓞 K) ≠ 1) :
    w.asIdeal ∣ differentIdeal (𝓞 K) (𝓞 L) := by sorry
