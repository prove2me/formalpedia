-- Prove2me | solution 1 for GroundTheory.Global.IdeleGroup.finrank_infiniteCompletion_eq_ite
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-29T12:14:36.058136+00:00
-- url     : https://prove2.me/submissions/d7acdd60-e611-4577-83f7-fe32e5eef096

import Mathlib
import Definitions.hex_98.hex_d6.Def_GroundTheory_GlobalFields_IdeleGroups_SIdeleHerbrand
import Definitions.hex_8a.hex_43.Def_GroundTheory_GlobalFields_HerbrandQuotients_SUnits
import Definitions.hex_65.hex_77.Def_GroundTheory_GlobalFields_IdeleGroups_LocalNormsEverywhere
import Definitions.hex_82.hex_5c.Def_GroundTheory_GlobalFields_IdeleGroups_GaloisOnAdeles_Action
import Definitions.hex_40.hex_38.Def_GroundTheory_GlobalFields_CompletionAtPlace_Degree
import Definitions.hex_b5.hex_6a.Def_GroundTheory_GlobalFields_FirstInequality_HerbrandClass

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
open NumberField IsDedekindDomain IsDedekindDomain.HeightOneSpectrum GroundTheory.GroupCoh Module
open scoped NumberField.LiesOver
open SemiLocal (PlacesOver)
noncomputable section
variable {K L : Type*} [Field K] [NumberField K] [Field L] [NumberField L] [Algebra K L]
open GroundTheory.Global.IdeleGroup
omit [NumberField K] [NumberField L]
open scoped Classical
namespace GroundTheory.Global.IdeleGroup
theorem _root_.solution [IsGalois K L] (v : InfinitePlace K)
    (w : InfinitePlace L) [w.LiesOver v] :
    (finrank v.Completion w.Completion : ℚ) = if v.IsUnramifiedIn L then 1 else 2 := by
  have hv : w.comap (algebraMap K L) = v := NumberField.InfinitePlace.LiesOver.comap_eq w v
  have hiff : v.IsUnramifiedIn L ↔ w.IsUnramified K := by
    rw [← hv]
    exact NumberField.InfinitePlace.isUnramifiedIn_comap
  rcases w.isUnramified_or_isRamified K with h | h
  · rw [if_pos (hiff.2 h), h.finrank_eq_one v, Nat.cast_one]
  · have hn : ¬ v.IsUnramifiedIn L := fun h' ↦ by
      have := hiff.1 h'
      rw [NumberField.InfinitePlace.IsRamified] at h
      exact h this
    rw [if_neg hn, h.finrank_eq_two v, Nat.cast_ofNat]
end GroundTheory.Global.IdeleGroup
