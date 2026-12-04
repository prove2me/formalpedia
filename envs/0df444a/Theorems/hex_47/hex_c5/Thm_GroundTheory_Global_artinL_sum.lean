-- Prove2me | Theorems.hex_47.hex_c5.Thm_GroundTheory_Global_artinL_sum
-- name    : GroundTheory.Global.artinL_sum
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-03T23:05:32.559221+00:00
-- url     : https://prove2.me/theorems/47c560b9-2708-5554-beb4-99906dce1544
-- title:
--   Global: artin L sum
-- statement:
--   The Global construction uses the artin L sum property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/GlobalFields/Artin/Series.lean#L286-L291
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/GlobalFields/Artin/Series.lean#L286-L291

import Mathlib
import Definitions.hex_6c.hex_cc.Def_GroundTheory_GlobalFields_Artin_MemInvariantsCompSubtypeIff
import Definitions.hex_1a.hex_5f.Def_GroundTheory_GlobalFields_TateThesis_HeckeLFunction
import Definitions.hex_b6.hex_60.Def_GroundTheory_GlobalFields_TateThesis_NonvanishingPrimes
import Definitions.hex_f7.hex_cf.Def_GroundTheory_GlobalFields_Artin_Series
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
open IsDedekindDomain NumberField Filter Topology ComplexConjugate
open GroundTheory GroundTheory.Global
variable {K L : Type*} [Field K] [NumberField K] [Field L] [NumberField L] [Algebra K L]
  [IsGalois K L]

theorem GroundTheory.Global.artinL_sum {ι : Type*} (t : Finset ι) (F : ι → Gal(L/K) → ℂ) {s : ℂ} (hs : 1 < s.re) :
    artinL K L (∑ i ∈ t, F i) s = ∏ i ∈ t, artinL K L (F i) s := by sorry
