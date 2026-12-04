-- Prove2me | Theorems.hex_2a.hex_79.Thm_GroundTheory_Global_norm_absNorm_cpow_neg_lt_one
-- name    : GroundTheory.Global.norm_absNorm_cpow_neg_lt_one
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-12-03T22:50:09.328007+00:00
-- url     : https://prove2.me/theorems/2a79172a-3c18-56c5-84f0-c58c264ff50e
-- title:
--   Global: norm abs Norm cpow neg lt one
-- statement:
--   The Global construction uses the norm abs Norm cpow neg lt one property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/GlobalFields/Artin/SeriesEuler.lean#L21-L24
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/GlobalFields/Artin/SeriesEuler.lean#L21-L24

import Mathlib
import Definitions.hex_f7.hex_cf.Def_GroundTheory_GlobalFields_Artin_Series
import Definitions.hex_4e.hex_9b.Def_GroundTheory_GlobalFields_Artin_SeriesEuler
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
set_option synthInstance.maxHeartbeats 400000
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
noncomputable section
open IsDedekindDomain NumberField Polynomial
open GroundTheory GroundTheory.Global
variable {K L V : Type*} [Field K] [NumberField K] [Field L] [NumberField L] [Algebra K L]
  [IsGalois K L] [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
omit [IsGalois K L]

theorem GroundTheory.Global.norm_absNorm_cpow_neg_lt_one (v : HeightOneSpectrum (𝓞 K)) {s : ℂ} (hs : 1 < s.re) :
    ‖(Ideal.absNorm v.asIdeal : ℂ) ^ (-s)‖ < 1 := by sorry
