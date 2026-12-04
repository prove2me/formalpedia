-- Prove2me | solution 1 for GlobalTheory.CuspRep.Central.mem_scal
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-03T22:42:21.092697+00:00
-- url     : https://prove2.me/submissions/8e357b0d-2557-401c-9ca6-083b8f937a34

import Mathlib
import Definitions.hex_67.hex_88.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_IsUnitaryOfCharIff
import Definitions.hex_33.hex_6d.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_QdetTopThreeOrders
import Definitions.hex_fd.hex_15.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsHasCentChar
import Theorems.hex_9b.hex_9a.Thm_GlobalTheory_CuspRep_Central_infId_mem
import Theorems.hex_a2.hex_2a.Thm_GlobalTheory_CuspRep_Central_rs_diag
import Theorems.hex_84.hex_41.Thm_GlobalTheory_CuspRep_Central_finId_mem_of_pow
import Theorems.hex_70.hex_c1.Thm_GlobalTheory_CuspRep_Central_finId_mem_of_int
import Theorems.hex_47.hex_47.Thm_Formalism_FrobeniusOrbits_Group_key
import Theorems.hex_1d.hex_2a.Thm_Formalism_FrobeniusOrbits_ThickOrbit_key
import Theorems.hex_51.hex_7a.Thm_Formalism_MainNotions_G_EpDef_le
import Theorems.hex_c3.hex_34.Thm_Formalism_MainNotions_G_KapIDef_le
import Theorems.hex_de.hex_f7.Thm_GlobalTheory_CuspRep_RankOne_obo_apply
import Theorems.hex_e0.hex_2e.Thm_GlobalTheory_LFun_IsSatVecU_map
import Theorems.hex_59.hex_6c.Thm_GlobalTheory_Mem_UnitIndex_finiteIndex_unitIdl_sup
import Theorems.hex_cb.hex_c2.Thm_GlobalTheory_SmGL_IsSubquotient_trans


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain Topology Matrix Neutral.B1 ReciprocityTheory.Neutral.Bridge.HCFR Formalism.L2.Host
open GlobalTheory GlobalTheory.CuspRep GlobalTheory.CuspRep.Central
variable {E : Type} [Field E] [NumberField E] [IsTotallyComplex E] {a : ℕ}
namespace GlobalTheory.CuspRep.Central
theorem _root_.solution (π : CuspSub E a) (z : Ideles E) : z ∈ scal π := by
  rw [← infId_mul_finId z]
  refine mul_mem (infId_mem π _) ?_
  set k := Units.map (pFin E).toMonoidHom z
  obtain ⟨n, hn, -, h1⟩ := Subgroup.exists_pow_mem_of_index_ne_zero
    (GlobalTheory.Mem.UnitIndex.finiteIndex_unitIdl_sup E).index_ne_zero (finId E k)
  refine finId_mem_of_pow π k hn ?_
  obtain ⟨u, hu, _, ⟨γ, rfl⟩, e⟩ := Subgroup.mem_sup.1 h1
  rw [← e]
  refine mul_mem ?_ ⟨1, fun ψ hψ => (rs_diag π γ hψ).trans (one_smul _ _).symm⟩
  rw [← infId_mul_finId u]
  refine mul_mem (infId_mem π _) ?_
  have key : ∀ u ∈ GlobalTheory.Mem.Chr.unitIdl E, ∀ i j, (RankOne.obo _ (Units.map (pFin E).toMonoidHom u)).val i j ∈
      GlobalTheory.GLIntegral.intSubring E := fun u hu i j v => by
    rw [RankOne.obo_apply]
    exact (hu v).le
  have h2 := finId_mem_of_int π (RankOne.obo _ (Units.map (pFin E).toMonoidHom u))
    ⟨key u hu, by rw [← map_inv, ← map_inv]; exact key _ (inv_mem hu)⟩
  rwa [show GeneralLinearGroup.det (RankOne.obo _ (Units.map (pFin E).toMonoidHom u)) = _ from CG.det_oneByOne _] at h2
end GlobalTheory.CuspRep.Central
