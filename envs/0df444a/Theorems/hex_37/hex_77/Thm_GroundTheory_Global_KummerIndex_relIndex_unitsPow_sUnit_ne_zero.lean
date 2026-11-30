-- Prove2me | Theorems.hex_37.hex_77.Thm_GroundTheory_Global_KummerIndex_relIndex_unitsPow_sUnit_ne_zero
-- name    : GroundTheory.Global.KummerIndex.relIndex_unitsPow_sUnit_ne_zero
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-29T03:45:42.345263+00:00
-- url     : https://prove2.me/theorems/37771b67-9ec4-51ed-b946-a4ade37787a0
-- title:
--   Kummer Index: rel Index units Pow s Unit ne zero
-- statement:
--   The Kummer Index construction uses the rel Index units Pow s Unit ne zero property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/GlobalFields/KummerTheory/KummerIndexLemma/Places.lean#L105-L113
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/GlobalFields/KummerTheory/KummerIndexLemma/Places.lean#L105-L113

import Mathlib
import Definitions.hex_79.hex_56.Def_GroundTheory_GlobalFields_KummerTheory_KummerIndexLemma_PowerPlaces
import Definitions.hex_f1.hex_db.Def_GroundTheory_GlobalFields_SUnits
import Definitions.hex_4f.hex_13.Def_GroundTheory_GlobalFields_KummerTheory_KummerIndexLemma_Places
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
set_option synthInstance.maxHeartbeats 400000
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GroundTheory GroundTheory.Global
open IsDedekindDomain IsDedekindDomain.HeightOneSpectrum NumberField GroundTheory.ProfCoh
open GroundTheory.Global.KummerIndex
variable {K : Type*} [Field K] [NumberField K]
variable {p : ℕ} [Fact p.Prime] [HasEnoughRootsOfUnity K p]
universe u
variable {K : Type u} [Field K] [NumberField K] [HasEnoughRootsOfUnity K p]
omit [HasEnoughRootsOfUnity K p]

theorem GroundTheory.Global.KummerIndex.relIndex_unitsPow_sUnit_ne_zero (S : Finset (HeightOneSpectrum (𝓞 K))) :
    (unitsPow K p).relIndex ((S : Set (HeightOneSpectrum (𝓞 K))).unit K) ≠ 0 := by sorry
