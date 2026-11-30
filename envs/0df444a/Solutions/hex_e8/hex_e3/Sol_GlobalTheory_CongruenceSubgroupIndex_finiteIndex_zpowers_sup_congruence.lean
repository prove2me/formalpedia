-- Prove2me | solution 1 for GlobalTheory.CongruenceSubgroupIndex.finiteIndex_zpowers_sup_congruence
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-29T06:24:14.672946+00:00
-- url     : https://prove2.me/submissions/642fbb73-c228-414f-b061-3dddf97d8d2d

import Mathlib
import Definitions.hex_71.hex_bd.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_GaloisCohomology__ChevalleyUnits_44a913e24a17d21a
import Definitions.hex_bb.hex_07.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_GaloisCohomology__StandardCosocleGL_b40d423be58a90da
import Definitions.hex_e9.hex_a1.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_FiniteIndexZpowersSupCongruence
import Theorems.hex_17.hex_ce.Thm_GlobalTheory_CongruenceSubgroupIndex_isOpen_congruence_subgroup
import Theorems.hex_4a.hex_d4.Thm_GlobalTheory_CongruenceSubgroupIndex_finiteIndex_of_isOpen

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open ValuativeRel
open GlobalTheory GlobalTheory.CongruenceSubgroupIndex
variable {K : Type} [Field K] [ValuativeRel K] [TopologicalSpace K] [IsNonarchimedeanLocalField K]
namespace GlobalTheory.CongruenceSubgroupIndex
theorem _root_.solution (γ : ValueGroupWithZero K) (hγ : γ ≤ 1) (h0 : γ ≠ 0) {x : Kˣ}
    (hx : GlobalTheory.SmGL.ord K x = 1) : (Subgroup.zpowers x ⊔ f0 γ hγ h0).FiniteIndex :=
  finiteIndex_of_isOpen (Subgroup.isOpen_mono le_sup_right (isOpen_congruence_subgroup γ hγ h0)) hx
    (Subgroup.mem_sup_left (Subgroup.mem_zpowers x))
end GlobalTheory.CongruenceSubgroupIndex
