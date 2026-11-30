-- Prove2me | Theorems.hex_2a.hex_ed.Thm_GroundTheory_Global_KummerIndex_natCard_localUnitClasses
-- name    : GroundTheory.Global.KummerIndex.natCard_localUnitClasses
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-24T23:40:55.124686+00:00
-- url     : https://prove2.me/theorems/2aed9100-7f83-488a-8d12-f40f6994185e
-- title:
--   Kummer Index: nat Card local Unit Classes
-- statement:
--   The Kummer Index construction uses the nat Card local Unit Classes property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/GlobalFields/KummerTheory/KummerIndexLemma/HasEnoughRootsOfUnityOfRingHom.lean#L145-L155
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/GlobalFields/KummerTheory/KummerIndexLemma/HasEnoughRootsOfUnityOfRingHom.lean#L145-L155

import Mathlib
import Definitions.hex_b4.hex_40.Def_GroundTheory_GlobalFields_KummerTheory_LocalIndexAtPlace
import Definitions.hex_04.hex_de.Def_GroundTheory_GlobalFields_IdeleGroups_IndexProductFormula
import Definitions.hex_c9.hex_94.Def_GroundTheory_ProfiniteCohomology_KummerBasic
import Definitions.hex_f4.hex_f0.Def_GroundTheory_GlobalFields_KummerTheory_KummerIndexLemma_HasEnoughRootsOfUnityOfRingHom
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
open IsDedekindDomain IsDedekindDomain.HeightOneSpectrum NumberField GroundTheory.ProfCoh WithZero
open GroundTheory.Global.KummerIndex
variable {K : Type*} [Field K] [NumberField K] (v : HeightOneSpectrum (𝓞 K))

theorem GroundTheory.Global.KummerIndex.natCard_localUnitClasses (p : ℕ) [NeZero p] [HasEnoughRootsOfUnity K p]
    (hv : (p : 𝓞 K) ∉ v.asIdeal) : Nat.card (localUnitClasses v p) = p := by sorry
