-- Prove2me | Theorems.hex_42.hex_6d.Thm_GroundTheory_Global_FirstInequality_exists_place_relIndex_unitsPowAt_insert
-- name    : GroundTheory.Global.FirstInequality.exists_place_relIndex_unitsPowAt_insert
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-29T03:45:34.834272+00:00
-- url     : https://prove2.me/theorems/426ddd51-8b7d-5fe4-b959-0e0e6196811e
-- title:
--   First Inequality: exists place rel Index units Pow At insert
-- statement:
--   The First Inequality construction uses the exists place rel Index units Pow At insert property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/GlobalFields/KummerTheory/KummerIndexLemma/Places.lean#L115-L154
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/GlobalFields/KummerTheory/KummerIndexLemma/Places.lean#L115-L154

import Mathlib
import Definitions.hex_79.hex_56.Def_GroundTheory_GlobalFields_KummerTheory_KummerIndexLemma_PowerPlaces
import Definitions.hex_f1.hex_db.Def_GroundTheory_GlobalFields_SUnits
import Definitions.hex_4f.hex_13.Def_GroundTheory_GlobalFields_KummerTheory_KummerIndexLemma_Places
import Theorems.hex_13.hex_02.Thm_P2M_UpperTheory_Reformulated_B_AdicCompleteRootExistence_exists_root_of_dvd__8130b8fccf10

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

theorem GroundTheory.Global.FirstInequality.exists_place_relIndex_unitsPowAt_insert
    (hFI : FirstInequality.{u}) [DecidableEq (HeightOneSpectrum (𝓞 K))]
    (S : Finset (HeightOneSpectrum (𝓞 K)))
    (hpS : ∀ v, (p : 𝓞 K) ∈ v.asIdeal → v ∈ S) {a : Kˣ}
    (ha : a ∈ (S : Set (HeightOneSpectrum (𝓞 K))).unit K) {T : Finset (HeightOneSpectrum (𝓞 K))}
    (hidx : (unitsPowAt p T).relIndex ((S : Set (HeightOneSpectrum (𝓞 K))).unit K) =
      p ^ T.card)
    {x : Kˣ} (hxΔ : x ∈ (S : Set (HeightOneSpectrum (𝓞 K))).unit K) (hxT : x ∈ unitsPowAt p T)
    (hxa : x ∉ radicalGroup K p a) :
    ∃ v, v ∉ S ∧ v ∉ T ∧ a ∈ unitsPowIn K p (v.adicCompletion K) ∧
      (unitsPowAt p (insert v T)).relIndex ((S : Set (HeightOneSpectrum (𝓞 K))).unit K) =
        p ^ (T.card + 1) := by sorry
