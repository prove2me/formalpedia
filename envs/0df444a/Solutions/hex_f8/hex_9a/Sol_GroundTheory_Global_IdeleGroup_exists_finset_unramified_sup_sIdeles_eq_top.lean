-- Prove2me | solution 1 for GroundTheory.Global.IdeleGroup.exists_finset_unramified_sup_sIdeles_eq_top
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-29T12:09:47.111486+00:00
-- url     : https://prove2.me/submissions/621bc9d1-7c7e-484a-925b-ab3a068f1dc4

import Mathlib
import Definitions.hex_98.hex_d6.Def_GroundTheory_GlobalFields_IdeleGroups_SIdeleHerbrand
import Definitions.hex_8a.hex_43.Def_GroundTheory_GlobalFields_HerbrandQuotients_SUnits
import Definitions.hex_65.hex_77.Def_GroundTheory_GlobalFields_IdeleGroups_LocalNormsEverywhere
import Definitions.hex_82.hex_5c.Def_GroundTheory_GlobalFields_IdeleGroups_GaloisOnAdeles_Action
import Definitions.hex_40.hex_38.Def_GroundTheory_GlobalFields_CompletionAtPlace_Degree
import Definitions.hex_b5.hex_6a.Def_GroundTheory_GlobalFields_FirstInequality_HerbrandClass
import Theorems.hex_97.hex_53.Thm_GroundTheory_Global_IdeleGroup_exists_finset_superset_sup_sIdeles_placesAbove_eq_top
import Theorems.hex_b4.hex_cd.Thm_GroundTheory_Global_IdeleNorm_eventually_ramificationIdx_eq_one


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
open AdeleBaseChange
namespace GroundTheory.Global.IdeleGroup
theorem _root_.solution :
    ∃ S : Finset (HeightOneSpectrum (𝓞 K)),
      (∀ v ∉ (S : Set (HeightOneSpectrum (𝓞 K))), ∀ w : PlacesOver L v,
        w.1.asIdeal.ramificationIdx (𝓞 K) = 1) ∧
      (diagonal L).range ⊔ sIdeles (placesAbove L (S : Set (HeightOneSpectrum (𝓞 K)))) = ⊤ := by
  classical
  have hfin := Filter.eventually_cofinite.1 (IdeleNorm.eventually_ramificationIdx_eq_one K L)
  obtain ⟨S, hS₀, htop⟩ := exists_finset_superset_sup_sIdeles_placesAbove_eq_top (L := L)
    (hfin.toFinset.image (below K))
  refine ⟨S, fun v hv w ↦ ?_, htop⟩
  by_contra h
  apply hv
  apply hS₀
  rw [Finset.mem_image]
  exact ⟨w.1, hfin.mem_toFinset.2 h, (below_eq_iff w.1 v).2 inferInstance⟩
end GroundTheory.Global.IdeleGroup
