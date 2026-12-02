-- Prove2me | solution 1 for GroundTheory.Global.mem_range_norm_iff_forall_local_of_finrank_eq_two
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-12-02T10:44:40.352631+00:00
-- url     : https://prove2.me/submissions/1e263003-3c3b-4b8e-86ca-e353c9c0c032

import Mathlib
import Definitions.hex_ec.hex_04.Def_GroundTheory_GlobalFields_SecondInequality_Cyclic
import Definitions.hex_65.hex_77.Def_GroundTheory_GlobalFields_IdeleGroups_LocalNormsEverywhere
import Definitions.hex_82.hex_5c.Def_GroundTheory_GlobalFields_IdeleGroups_GaloisOnAdeles_Action
import Definitions.hex_8c.hex_82.Def_GroundTheory_GlobalFields_HasseNorm
import Theorems.hex_e2.hex_c5.Thm_GroundTheory_Global_mem_range_norm_iff_forall_local
import Theorems.hex_a8.hex_17.Thm_GroundTheory_Global_isGalois_isCyclic_of_finrank_eq_two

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
open NumberField GroundTheory.GroupCoh Module IsDedekindDomain AdeleBaseChange
universe u
variable {K L : Type u} [Field K] [NumberField K] [Field L] [NumberField L] [Algebra K L]
namespace GroundTheory.Global
theorem _root_.solution (h : finrank K L = 2) (x : Kˣ) :
    x ∈ (Units.map (Algebra.norm K : L →* K)).range ↔
      (∀ v, IdeleGroup.finiteProj v (IdeleGroup.diagonal K x) ∈
          (IdeleNorm.finiteLocalNorm L v).range) ∧
        ∀ v, IdeleGroup.infiniteProj v (IdeleGroup.diagonal K x) ∈
          (IdeleNorm.infiniteLocalNorm L v).range := by
  obtain ⟨_, _⟩ := isGalois_isCyclic_of_finrank_eq_two h
  exact mem_range_norm_iff_forall_local x
end GroundTheory.Global
