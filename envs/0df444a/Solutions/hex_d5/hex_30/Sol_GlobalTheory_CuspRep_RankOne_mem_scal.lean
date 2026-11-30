-- Prove2me | solution 1 for GlobalTheory.CuspRep.RankOne.mem_scal
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-29T01:03:46.324019+00:00
-- url     : https://prove2.me/submissions/aa5591dc-35ca-4bd3-9e7d-e80b9ef435b3

import Mathlib
import Definitions.hex_03.hex_fd.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_ExpoConjOfIsCsd
import Definitions.hex_8d.hex_24.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_FiniteIndexUnitIdlSup
import Definitions.hex_1d.hex_97.Def_Development_AbelianVarietyTheory_Proofs_AdelicLatticeProofs_ExistsIsOpenIsCompact
import Definitions.hex_01.hex_1c.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_FinGLMemOfPow
import Theorems.hex_0b.hex_ce.Thm_GlobalTheory_CuspRep_RankOne_obo_det
import Theorems.hex_de.hex_f7.Thm_GlobalTheory_CuspRep_RankOne_obo_apply
import Theorems.hex_e9.hex_10.Thm_GlobalTheory_CuspRep_RankOne_infGL_mem
import Theorems.hex_8b.hex_21.Thm_GlobalTheory_CuspRep_RankOne_rt_ratGL
import Theorems.hex_6a.hex_01.Thm_GlobalTheory_CuspRep_RankOne_finGL_mem_of_pow
import Theorems.hex_82.hex_a4.Thm_GlobalTheory_CuspRep_RankOne_finGL_mem_of_int
import Theorems.hex_47.hex_47.Thm_Formalism_FrobeniusOrbits_Group_key
import Theorems.hex_1d.hex_2a.Thm_Formalism_FrobeniusOrbits_ThickOrbit_key
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_51.hex_7a.Thm_Formalism_MainNotions_G_EpDef_le
import Theorems.hex_c3.hex_34.Thm_Formalism_MainNotions_G_KapIDef_le
import Theorems.hex_59.hex_6c.Thm_GlobalTheory_Mem_UnitIndex_finiteIndex_unitIdl_sup


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain Topology Matrix MeasureTheory Neutral.B1 ReciprocityTheory.Neutral.Bridge.HCFR Formalism.L2.Host GlobalTheory.CuspRep
open GlobalTheory GlobalTheory.CuspRep GlobalTheory.CuspRep.RankOne
variable {E : Type} [Field E] [NumberField E] [IsTotallyComplex E]
namespace GlobalTheory.CuspRep.RankOne
theorem _root_.solution (π : CuspSub E 1) (g : GA E 1) : g ∈ scal π := by
  rw [← infGL_mul_finGL g]
  refine mul_mem (infGL_mem π _) ?_
  set k := GeneralLinearGroup.map (pFin E) g
  obtain ⟨n, hn, -, h1⟩ := Subgroup.exists_pow_mem_of_index_ne_zero
    (GlobalTheory.Mem.UnitIndex.finiteIndex_unitIdl_sup E).index_ne_zero (GeneralLinearGroup.det (finGL E 1 k))
  refine finGL_mem_of_pow π k hn ?_
  obtain ⟨u, hu, _, ⟨γ, rfl⟩, e⟩ := Subgroup.mem_sup.1 h1
  rw [← obo_det (_ ^ n), map_pow, ← e, map_mul]
  refine mul_mem ?_ ⟨1, fun ψ hψ => ?_⟩
  · rw [← infGL_mul_finGL (obo _ u)]
    refine mul_mem (infGL_mem π _) (finGL_mem_of_int π _ ?_)
    have key : ∀ u ∈ GlobalTheory.Mem.Chr.unitIdl E, ∀ i j, (GeneralLinearGroup.map (pFin E) (obo _ u)).val i j ∈
        GlobalTheory.GLIntegral.intSubring E := fun u hu i j v => by
      change pFin E ((obo _ u).val i j) v ∈ _
      rw [obo_apply]
      exact (hu v).le
    exact ⟨key u hu, by rw [← map_inv, ← map_inv]; exact key _ (inv_mem hu)⟩
  · have e2 : obo _ (diagUnits E γ) = ratGL E 1 (obo _ γ) := by
      ext i j : 2
      change _ = algebraMap E (Ad E) ((obo _ γ).val i j)
      rw [obo_apply, obo_apply]
      rfl
    rw [e2, one_smul]
    exact rt_ratGL π _ hψ
end GlobalTheory.CuspRep.RankOne
