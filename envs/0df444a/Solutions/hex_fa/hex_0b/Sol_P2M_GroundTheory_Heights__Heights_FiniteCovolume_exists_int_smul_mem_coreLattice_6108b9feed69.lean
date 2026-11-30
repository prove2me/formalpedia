-- Prove2me | solution 1 for P2M_GroundTheory_Heights__Heights_FiniteCovolume_exists_int_smul_mem_coreLattice_6108b9feed69
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-29T08:00:41.841631+00:00
-- url     : https://prove2.me/submissions/38af2b8a-7234-4b0d-a8ce-11ea405f3bae

import Mathlib
import Definitions.hex_bc.hex_da.Def_GroundTheory_AutomorphicForms_DefiniteClassNumber_AdelicLattice
import Definitions.hex_80.hex_a1.Def_GroundTheory_HeightsAndTheta_Heights_FiniteCovolume_CoreLatticeEqOfMemCoreStabilizer
import Theorems.hex_85.hex_bc.Thm_P2M_GroundTheory_Heights__Heights_FiniteCovolume_zsmul_smul_vec_24f9eeb8d35d
import Theorems.hex_18.hex_c9.Thm_P2M_GroundTheory_Heights__Heights_FiniteCovolume_mem_coreLattice_iff_7b411d71168d
import Theorems.hex_93.hex_70.Thm_GroundTheory_Automorphic_AdelicGLn_diagonal_apply
import Theorems.hex_a5.hex_26.Thm_GroundTheory_Automorphic_RestrictedProduct_matrixUnitsEquiv_apply
import Theorems.hex_a2.hex_dd.Thm_GroundTheory_Automorphic_coe_diagonalGL
import Theorems.hex_bc.hex_05.Thm_GroundTheory_Automorphic_conj_conj
import Theorems.hex_d1.hex_70.Thm_GroundTheory_Automorphic_exists_int_smul_includeRight_mem
import Theorems.hex_45.hex_f3.Thm_GroundTheory_Automorphic_hermTraceBilin_apply
import Theorems.hex_20.hex_f1.Thm_GroundTheory_Automorphic_intSmul_mem_adelicLattice
import Theorems.hex_76.hex_44.Thm_GroundTheory_Automorphic_matrixCoords_zero
import Theorems.hex_78.hex_8f.Thm_GroundTheory_Automorphic_unitaryPiEquiv_apply
import Theorems.hex_00.hex_9b.Thm_GroundTheory_Global_IdeleGroup_coe_finiteEmbedding
import Theorems.hex_16.hex_4a.Thm_GroundTheory_Global_IdeleGroup_coe_finiteProj
import Theorems.hex_04.hex_92.Thm_GroundTheory_Global_IdeleGroup_coe_finiteProj_diagonal
import Theorems.hex_4e.hex_63.Thm_GroundTheory_Global_IdeleGroup_coe_infiniteEmbedding
import Theorems.hex_f3.hex_08.Thm_GroundTheory_Global_IdeleGroup_coe_infiniteProj
import Theorems.hex_cb.hex_99.Thm_GroundTheory_Global_IdeleGroup_coe_infiniteProj_diagonal
import Theorems.hex_a4.hex_30.Thm_GroundTheory_Global_IdeleGroup_finiteAdeleSingle_apply_self
import Theorems.hex_01.hex_52.Thm_GroundTheory_Global_IdeleGroup_finiteProj_finiteEmbedding
import Theorems.hex_75.hex_53.Thm_GroundTheory_Global_IdeleGroup_finiteUnitsEquiv_apply
import Theorems.hex_c6.hex_e8.Thm_GroundTheory_Global_IdeleGroup_infiniteProj_infiniteEmbedding
import Theorems.hex_df.hex_db.Thm_GroundTheory_Global_IdeleGroup_prodRestrictedEquiv_apply_fst
import Theorems.hex_13.hex_87.Thm_GroundTheory_Global_IdeleGroup_prodRestrictedEquiv_apply_snd
import Theorems.hex_58.hex_1c.Thm_GroundTheory_Global_RestrictedProduct_continuousUnitsEquiv_apply
import Theorems.hex_f8.hex_84.Thm_GroundTheory_Global_adeleRing_mul_fst
import Theorems.hex_18.hex_00.Thm_GroundTheory_Global_adeleRing_mul_snd
import Theorems.hex_e2.hex_48.Thm_GroundTheory_Global_finiteAdeleInr_fst
import Theorems.hex_ad.hex_96.Thm_GroundTheory_Global_finiteAdeleInr_snd
import Theorems.hex_05.hex_c8.Thm_GroundTheory_Global_finiteAdeleSingleAdd_apply_self
import Theorems.hex_f4.hex_5f.Thm_GroundTheory_Global_infiniteAdeleInl_fst
import Theorems.hex_d3.hex_d5.Thm_GroundTheory_Global_infiniteAdeleInl_snd
import Theorems.hex_73.hex_db.Thm_GroundTheory_Global_infinitePlaceIncl_snd
import Theorems.hex_62.hex_08.Thm_GroundTheory_Global_residueFieldEquiv_mk
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GroundTheory.Automorphic.AdelicGLn.diagonal_apply
attribute [local simp] GroundTheory.Automorphic.RestrictedProduct.matrixUnitsEquiv_apply
attribute [local simp] GroundTheory.Automorphic.coe_diagonalGL
attribute [local simp] GroundTheory.Automorphic.conj_conj
attribute [local simp] GroundTheory.Automorphic.hermTraceBilin_apply
attribute [local simp] GroundTheory.Automorphic.matrixCoords_zero
attribute [local simp] GroundTheory.Automorphic.unitaryPiEquiv_apply
attribute [local simp] GroundTheory.Global.IdeleGroup.coe_finiteEmbedding
attribute [local simp] GroundTheory.Global.IdeleGroup.coe_finiteProj
attribute [local simp] GroundTheory.Global.IdeleGroup.coe_finiteProj_diagonal
attribute [local simp] GroundTheory.Global.IdeleGroup.coe_infiniteEmbedding
attribute [local simp] GroundTheory.Global.IdeleGroup.coe_infiniteProj
attribute [local simp] GroundTheory.Global.IdeleGroup.coe_infiniteProj_diagonal
attribute [local simp] GroundTheory.Global.IdeleGroup.finiteAdeleSingle_apply_self
attribute [local simp] GroundTheory.Global.IdeleGroup.finiteProj_finiteEmbedding
attribute [local simp] GroundTheory.Global.IdeleGroup.finiteUnitsEquiv_apply
attribute [local simp] GroundTheory.Global.IdeleGroup.infiniteProj_infiniteEmbedding
attribute [local simp] GroundTheory.Global.IdeleGroup.prodRestrictedEquiv_apply_fst
attribute [local simp] GroundTheory.Global.IdeleGroup.prodRestrictedEquiv_apply_snd
attribute [local simp] GroundTheory.Global.RestrictedProduct.continuousUnitsEquiv_apply
attribute [local simp] GroundTheory.Global.adeleRing_mul_fst
attribute [local simp] GroundTheory.Global.adeleRing_mul_snd
attribute [local simp] GroundTheory.Global.finiteAdeleInr_fst
attribute [local simp] GroundTheory.Global.finiteAdeleInr_snd
attribute [local simp] GroundTheory.Global.finiteAdeleSingleAdd_apply_self
attribute [local simp] GroundTheory.Global.infiniteAdeleInl_fst
attribute [local simp] GroundTheory.Global.infiniteAdeleInl_snd
attribute [local simp] GroundTheory.Global.infinitePlaceIncl_snd
attribute [local simp] GroundTheory.Global.residueFieldEquiv_mk



set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
open GroundTheory GroundTheory.Heights₂ GroundTheory.Heights₂.Heights GroundTheory.Heights₂.Heights.FiniteCovolume
open Module Matrix TensorProduct Topology NumberField IsDedekindDomain GroundTheory.Automorphic
  GroundTheory.Global
attribute [local instance] tensorTopology finite_of_isQuadraticExtension isModuleTopology_tensor
  isTopologicalRing_tensor
variable {K : Type*} [Field K] [NumberField K]
variable {E : Type*} [Field E] [NumberField E] [Algebra K E] [Algebra.IsQuadraticExtension K E]
variable {ι : Type*} [Fintype ι] [DecidableEq ι]
variable {κ : Type*} [Fintype κ] (b : Basis κ K E)
variable (H : Matrix ι ι E)
variable {H}
variable (H)
namespace GroundTheory.Heights₂.Heights.FiniteCovolume
theorem _root_.solution : ∃ N : ℤ, N ≠ 0 ∧
    ∀ (g : unitaryPoints K E H (FinAdele K)) (x : ι → K ⊗[K] E), x ∈ adelicLattice b H g →
      (N : K) • x ∈ coreLattice b H g := by
  classical
  choose D hD0 hD using fun s => exists_int_smul_includeRight_mem b H
    ((RingOfIntegers.basis E s : 𝓞 E) : E)
  refine ⟨∏ s, D s, Finset.prod_ne_zero_iff.2 fun s _ => hD0 s, fun g x hx => ?_⟩
  rw [mem_coreLattice_iff]
  intro β
  have hβ : (β : E) = ∑ s, ((RingOfIntegers.basis E).repr β s) •
      ((RingOfIntegers.basis E s : 𝓞 E) : E) := by
    have := congrArg (algebraMap (𝓞 E) E) ((RingOfIntegers.basis E).sum_repr β)
    rw [map_sum] at this
    simp only [map_zsmul] at this
    exact this.symm
  rw [hβ, tmul_sum, Finset.sum_smul]
  refine AddSubgroup.sum_mem _ fun s _ => ?_
  rw [tmul_smul, zsmul_smul_vec]
  refine zsmul_mem ?_ _
  have hN : ((∏ s, D s : ℤ) : K) = ((∏ t ∈ Finset.univ.erase s, D t : ℤ) : K) * (D s : K) := by
    rw [← Int.cast_mul, Finset.prod_erase_mul _ _ (Finset.mem_univ s)]
  have hcomm : ∀ (z : K ⊗[K] E) (c : K) (y : ι → K ⊗[K] E), z • (c • y) = c • (z • y) := by
    intro z c y
    funext i
    simp only [Pi.smul_apply, smul_eq_mul, mul_smul_comm]
  rw [hN, hcomm, mul_smul]
  have h1 := hD s g x hx
  rw [Algebra.TensorProduct.includeRight_apply] at h1
  have h2 := intSmul_mem_adelicLattice h1 ((∏ t ∈ Finset.univ.erase s, D t : ℤ) : 𝓞 K)
  rwa [RingOfIntegers.coe_eq_algebraMap, map_intCast] at h2
end GroundTheory.Heights₂.Heights.FiniteCovolume
