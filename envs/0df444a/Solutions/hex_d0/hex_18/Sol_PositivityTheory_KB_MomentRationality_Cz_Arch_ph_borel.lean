-- Prove2me | solution 1 for PositivityTheory.KB.MomentRationality.Cz.Arch.ph_borel
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-29T16:37:17.001247+00:00
-- url     : https://prove2.me/submissions/46593db5-2867-462e-8935-cc9cff858f9a

import Definitions.hex_f7.hex_19.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_LiteratureResults_KTheoryStability_ReductionBoundsTorsion_MomentEntryBounds_ExistsFinsetCosets
import Definitions.hex_25.hex_9f.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_LiteratureResults_KTheoryStability_ReductionBoundsTorsion_MomentEntryBounds_UnitaryConeEstimates_PhMemUnitary
import Theorems.hex_0a.hex_2c.Thm_PositivityTheory_KB_MomentRationality_Cz_Arch_ph_apply
import Theorems.hex_93.hex_70.Thm_GroundTheory_Automorphic_AdelicGLn_diagonal_apply
import Theorems.hex_95.hex_ea.Thm_GroundTheory_Automorphic_GLnLocal_quotientEquivLattice_mk
import Theorems.hex_3c.hex_59.Thm_GroundTheory_Automorphic_Reduction_chamberCoords_castSucc
import Theorems.hex_04.hex_0b.Thm_GroundTheory_Automorphic_Reduction_chamberCoords_last
import Theorems.hex_14.hex_cc.Thm_GroundTheory_Automorphic_Reduction_coe_blockOneHom
import Theorems.hex_2d.hex_d9.Thm_GroundTheory_Automorphic_Reduction_coe_diagUnits
import Theorems.hex_74.hex_aa.Thm_GroundTheory_Automorphic_Reduction_finAt_apply
import Theorems.hex_a0.hex_32.Thm_GroundTheory_Automorphic_Reduction_finEval_apply
import Theorems.hex_44.hex_41.Thm_GroundTheory_Automorphic_Reduction_infAt_apply
import Theorems.hex_d1.hex_45.Thm_GroundTheory_Automorphic_Reduction_infEval_apply
import Theorems.hex_a5.hex_26.Thm_GroundTheory_Automorphic_RestrictedProduct_matrixUnitsEquiv_apply
import Theorems.hex_ad.hex_41.Thm_GroundTheory_Automorphic_coe_diagConj
import Theorems.hex_4d.hex_d9.Thm_GroundTheory_Automorphic_coe_iwasawaHomeomorph_apply
import Theorems.hex_e5.hex_41.Thm_GroundTheory_Automorphic_diagUnipotentHomeomorph_apply
import Theorems.hex_a4.hex_54.Thm_GroundTheory_Automorphic_iwasawaDelta_one
import Theorems.hex_b7.hex_a6.Thm_GroundTheory_Global_IdeleClassGroup_ideleModule_mk
import Theorems.hex_00.hex_9b.Thm_GroundTheory_Global_IdeleGroup_coe_finiteEmbedding
import Theorems.hex_16.hex_4a.Thm_GroundTheory_Global_IdeleGroup_coe_finiteProj
import Theorems.hex_04.hex_92.Thm_GroundTheory_Global_IdeleGroup_coe_finiteProj_diagonal
import Theorems.hex_4e.hex_63.Thm_GroundTheory_Global_IdeleGroup_coe_infiniteEmbedding
import Theorems.hex_f3.hex_08.Thm_GroundTheory_Global_IdeleGroup_coe_infiniteProj
import Theorems.hex_cb.hex_99.Thm_GroundTheory_Global_IdeleGroup_coe_infiniteProj_diagonal
import Theorems.hex_c7.hex_30.Thm_GroundTheory_Global_IdeleGroup_coe_standardOpenSubgroupEquiv_symm_apply
import Theorems.hex_f7.hex_08.Thm_GroundTheory_Global_IdeleGroup_coe_unitsToUnits
import Theorems.hex_a4.hex_30.Thm_GroundTheory_Global_IdeleGroup_finiteAdeleSingle_apply_self
import Theorems.hex_01.hex_52.Thm_GroundTheory_Global_IdeleGroup_finiteProj_finiteEmbedding
import Theorems.hex_32.hex_dd.Thm_GroundTheory_Global_IdeleGroup_finiteProj_infiniteEmbedding
import Theorems.hex_75.hex_53.Thm_GroundTheory_Global_IdeleGroup_finiteUnitsEquiv_apply
import Theorems.hex_7d.hex_23.Thm_GroundTheory_Global_IdeleGroup_infiniteProj_finiteEmbedding
import Theorems.hex_c6.hex_e8.Thm_GroundTheory_Global_IdeleGroup_infiniteProj_infiniteEmbedding
import Theorems.hex_df.hex_db.Thm_GroundTheory_Global_IdeleGroup_prodRestrictedEquiv_apply_fst
import Theorems.hex_13.hex_87.Thm_GroundTheory_Global_IdeleGroup_prodRestrictedEquiv_apply_snd
import Theorems.hex_f4.hex_50.Thm_GroundTheory_Global_IdeleGroup_standardOpenSubgroupEquiv_apply_fst
import Theorems.hex_00.hex_61.Thm_GroundTheory_Global_IdeleGroup_standardOpenSubgroupEquiv_apply_snd
import Theorems.hex_58.hex_1c.Thm_GroundTheory_Global_RestrictedProduct_continuousUnitsEquiv_apply
import Theorems.hex_17.hex_07.Thm_GroundTheory_Global_coe_integerEquivAdicCompletionIntegers
import Theorems.hex_62.hex_08.Thm_GroundTheory_Global_residueFieldEquiv_mk
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GroundTheory.Automorphic.AdelicGLn.diagonal_apply
attribute [local simp] GroundTheory.Automorphic.GLnLocal.quotientEquivLattice_mk
attribute [local simp] GroundTheory.Automorphic.Reduction.chamberCoords_castSucc
attribute [local simp] GroundTheory.Automorphic.Reduction.chamberCoords_last
attribute [local simp] GroundTheory.Automorphic.Reduction.coe_blockOneHom
attribute [local simp] GroundTheory.Automorphic.Reduction.coe_diagUnits
attribute [local simp] GroundTheory.Automorphic.Reduction.finAt_apply
attribute [local simp] GroundTheory.Automorphic.Reduction.finEval_apply
attribute [local simp] GroundTheory.Automorphic.Reduction.infAt_apply
attribute [local simp] GroundTheory.Automorphic.Reduction.infEval_apply
attribute [local simp] GroundTheory.Automorphic.RestrictedProduct.matrixUnitsEquiv_apply
attribute [local simp] GroundTheory.Automorphic.coe_diagConj
attribute [local simp] GroundTheory.Automorphic.coe_iwasawaHomeomorph_apply
attribute [local simp] GroundTheory.Automorphic.diagUnipotentHomeomorph_apply
attribute [local simp] GroundTheory.Automorphic.iwasawaDelta_one
attribute [local simp] GroundTheory.Global.IdeleClassGroup.ideleModule_mk
attribute [local simp] GroundTheory.Global.IdeleGroup.coe_finiteEmbedding
attribute [local simp] GroundTheory.Global.IdeleGroup.coe_finiteProj
attribute [local simp] GroundTheory.Global.IdeleGroup.coe_finiteProj_diagonal
attribute [local simp] GroundTheory.Global.IdeleGroup.coe_infiniteEmbedding
attribute [local simp] GroundTheory.Global.IdeleGroup.coe_infiniteProj
attribute [local simp] GroundTheory.Global.IdeleGroup.coe_infiniteProj_diagonal
attribute [local simp] GroundTheory.Global.IdeleGroup.coe_standardOpenSubgroupEquiv_symm_apply
attribute [local simp] GroundTheory.Global.IdeleGroup.coe_unitsToUnits
attribute [local simp] GroundTheory.Global.IdeleGroup.finiteAdeleSingle_apply_self
attribute [local simp] GroundTheory.Global.IdeleGroup.finiteProj_finiteEmbedding
attribute [local simp] GroundTheory.Global.IdeleGroup.finiteProj_infiniteEmbedding
attribute [local simp] GroundTheory.Global.IdeleGroup.finiteUnitsEquiv_apply
attribute [local simp] GroundTheory.Global.IdeleGroup.infiniteProj_finiteEmbedding
attribute [local simp] GroundTheory.Global.IdeleGroup.infiniteProj_infiniteEmbedding
attribute [local simp] GroundTheory.Global.IdeleGroup.prodRestrictedEquiv_apply_fst
attribute [local simp] GroundTheory.Global.IdeleGroup.prodRestrictedEquiv_apply_snd
attribute [local simp] GroundTheory.Global.IdeleGroup.standardOpenSubgroupEquiv_apply_fst
attribute [local simp] GroundTheory.Global.IdeleGroup.standardOpenSubgroupEquiv_apply_snd
attribute [local simp] GroundTheory.Global.RestrictedProduct.continuousUnitsEquiv_apply
attribute [local simp] GroundTheory.Global.coe_integerEquivAdicCompletionIntegers
attribute [local simp] GroundTheory.Global.residueFieldEquiv_mk


section
noncomputable section
set_option linter.unusedSectionVars false
open NumberField NumberField.InfinitePlace Matrix UpperTheory.V.KT UpperTheory.V.KL GroundTheory.Automorphic
open scoped NumberField.AdeleRing
namespace PositivityTheory.KB.MomentRationality.Cz.Arch
open PositivityTheory.KB.MomentRationality.RedGL
variable {L : Type} [Field L] [NumberField L] {N : ℕ}
private theorem infAt_apply_entry_eq_adele_component (w : InfinitePlace L) (g : AdelicGLn.AdelicGL L N) (i j : Fin N) :
    ((Reduction.infAt w g : GL (Fin N) w.Completion) : Matrix (Fin N) (Fin N) w.Completion) i j =
      ((g : Matrix (Fin N) (Fin N) 𝔸[𝓞 L, L]) i j).1 w := rfl
private theorem infAt_inv' (w : InfinitePlace L) (g : AdelicGLn.AdelicGL L N) :
    Reduction.infAt w g⁻¹ = (Reduction.infAt w g)⁻¹ := by
  unfold Reduction.infAt
  rw [map_inv]
  rfl
private theorem infAt_blockTriangular_of_mem_adelicBorel (w : InfinitePlace L) {b : AdelicGLn.AdelicGL L N}
    (hB : b ∈ Reduction.adelicBorel) :
    ((Reduction.infAt w b : GL (Fin N) w.Completion) : Matrix (Fin N) (Fin N) w.Completion).BlockTriangular id := by
  intro i j hij
  rw [infAt_apply_entry_eq_adele_component]
  have h0 : (b : Matrix (Fin N) (Fin N) 𝔸[𝓞 L, L]) i j = 0 := hB hij
  rw [h0]
  rfl
private theorem diag_mul_diag_eq_one_of_blockTriangular_mul_eq_one {K : Type*} [Field K] (A C : Matrix (Fin N) (Fin N) K)
    (hA : A.BlockTriangular id) (hC : C.BlockTriangular id) (h : A * C = 1) (i : Fin N) :
    A i i * C i i = 1 := by
  have := congrFun (congrFun h i) i
  rw [Matrix.mul_apply, Matrix.one_apply_eq, Finset.sum_eq_single i] at this
  · exact this
  · intro k _ hk
    rcases lt_or_gt_of_ne hk with hlt | hgt
    · rw [hA hlt, zero_mul]
    · rw [hC hgt, mul_zero]
  · simp
private theorem norm_ringEquivComplexOfIsComplex {w : InfinitePlace L} (hw : w.IsComplex) (x : w.Completion) :
    ‖Completion.ringEquivComplexOfIsComplex hw x‖ = ‖x‖ := by
  rw [Completion.ringEquivComplexOfIsComplex_apply]
  exact (Completion.isometry_extensionEmbedding w).norm_map_of_map_zero (map_zero _) x
end PositivityTheory.KB.MomentRationality.Cz.Arch
namespace PositivityTheory.KB
open MomentRationality MomentRationality.RedGL MomentRationality.Cz.Arch
end PositivityTheory.KB
end
end

set_option autoImplicit false
noncomputable section
set_option linter.unusedSectionVars false
open NumberField NumberField.InfinitePlace Matrix UpperTheory.V.KT UpperTheory.V.KL GroundTheory.Automorphic
open scoped NumberField.AdeleRing
open PositivityTheory PositivityTheory.KB PositivityTheory.KB.MomentRationality PositivityTheory.KB.MomentRationality.Cz PositivityTheory.KB.MomentRationality.Cz.Arch
open PositivityTheory.KB.MomentRationality.RedGL
variable {L : Type} [Field L] [NumberField L] {N : ℕ}
namespace PositivityTheory.KB.MomentRationality.Cz.Arch
theorem _root_.solution {w : InfinitePlace L} (hw : w.IsComplex) {b : AdelicGLn.AdelicGL L N}
    (hB : b ∈ Reduction.adelicBorel) {M0 : ℝ}
    (hb : ∀ i j : Fin N,
      ‖((Reduction.infAt w b : GL (Fin N) w.Completion) : Matrix (Fin N) (Fin N) w.Completion) i j‖ ≤ M0 ∧
        ‖((Reduction.infAt w b⁻¹ : GL (Fin N) w.Completion) : Matrix (Fin N) (Fin N) w.Completion) i j‖ ≤ M0) :
    (ph hw ((Reduction.infAt w b : GL (Fin N) w.Completion) : Matrix (Fin N) (Fin N) w.Completion)).BlockTriangular id ∧
      (∀ i j, ‖ph hw ((Reduction.infAt w b : GL (Fin N) w.Completion) : Matrix (Fin N) (Fin N) w.Completion) i j‖ ≤
        M0 + 1) ∧
      ∀ i, (M0 + 1)⁻¹ ≤ ‖ph hw ((Reduction.infAt w b : GL (Fin N) w.Completion) :
        Matrix (Fin N) (Fin N) w.Completion) i i‖ := by
  have hU := infAt_blockTriangular_of_mem_adelicBorel w hB
  have hC := infAt_blockTriangular_of_mem_adelicBorel w (inv_mem hB)
  refine ⟨?_, ?_, ?_⟩
  · intro i j hij
    rw [ph_apply, hU hij, map_zero]
  · intro i j
    rw [ph_apply, norm_ringEquivComplexOfIsComplex]
    linarith [(hb i j).1]
  · intro i
    rw [ph_apply, norm_ringEquivComplexOfIsComplex]
    have hmul : ((Reduction.infAt w b : GL (Fin N) w.Completion) : Matrix (Fin N) (Fin N) w.Completion) *
        ((Reduction.infAt w b⁻¹ : GL (Fin N) w.Completion) : Matrix (Fin N) (Fin N) w.Completion) = 1 := by
      rw [infAt_inv']
      exact Units.mul_inv _
    have hd := diag_mul_diag_eq_one_of_blockTriangular_mul_eq_one _ _ hU hC hmul i
    have hn : ‖((Reduction.infAt w b : GL (Fin N) w.Completion) : Matrix (Fin N) (Fin N) w.Completion) i i‖ *
        ‖((Reduction.infAt w b⁻¹ : GL (Fin N) w.Completion) : Matrix (Fin N) (Fin N) w.Completion) i i‖ = 1 := by
      rw [← norm_mul, hd, norm_one]
    have hpos : 0 < ‖((Reduction.infAt w b⁻¹ : GL (Fin N) w.Completion) : Matrix (Fin N) (Fin N) w.Completion) i i‖ := by
      by_contra hle
      rw [not_lt] at hle
      rw [le_antisymm hle (norm_nonneg _), mul_zero] at hn
      exact zero_ne_one hn
    rw [eq_inv_of_mul_eq_one_left hn]
    exact inv_anti₀ hpos (by linarith [(hb i i).2])
end PositivityTheory.KB.MomentRationality.Cz.Arch
