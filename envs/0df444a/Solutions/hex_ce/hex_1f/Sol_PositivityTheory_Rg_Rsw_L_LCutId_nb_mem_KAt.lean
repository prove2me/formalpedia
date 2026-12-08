-- Prove2me | solution 1 for PositivityTheory.Rg.Rsw.L.LCutId.nb_mem_KAt
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-12-08T05:42:47.52685+00:00
-- url     : https://prove2.me/submissions/0aa0fe7b-124a-40e5-850f-2ddd831ee133

import Definitions.hex_cf.hex_a4.Def_Development_WeilBound_RepresentationTheoryGL_RegularisedSiegelWeil_SingularNullSets_WeakApproximationFinitePlace
import Definitions.hex_4b.hex_50.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_FourierBesselBasePointIsUnfoldingBasePointSpec
import Definitions.hex_53.hex_a0.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_FourierZeroHolds
import Definitions.hex_ce.hex_19.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_SiegelParabolicUnnMatrixBlockUpperTriangular
import Definitions.hex_1e.hex_b7.Def_Formalism_LocalToGlobal_BesselHermitianTheta_LemmasChr
import Definitions.hex_70.hex_28.Def_Development_WeilBound_RepresentationTheoryGL_RegularisedSiegelWeil_SingularNullSets_LCutIdA
import Theorems.hex_fc.hex_78.Thm_PositivityTheory_Rg_Rsw_L_LCutId_fst_zero
import Theorems.hex_de.hex_bf.Thm_PositivityTheory_Rg_Rsw_L_LCutId_unipotent_block_mem_subring
import Theorems.hex_8c.hex_0c.Thm_PositivityTheory_Rg_Rsw_L_LCutId_mat_nb_map
import Theorems.hex_00.hex_7f.Thm_PositivityTheory_Rg_Rsw_L_LCutId_mat_nb_map_one
import Theorems.hex_2e.hex_ea.Thm_PositivityTheory_Rg_Rsw_L_LCutId_stab_of_int
import Theorems.hex_c3.hex_74.Thm_Formalism_L2_DIV_IsAbsIrrChar_map_inv
import Theorems.hex_08.hex_d0.Thm_Formalism_L2_Pj_OverLa_bc
import Theorems.hex_19.hex_0e.Thm_GlobalTheory_AdelicU_mem_levelOpen
import Theorems.hex_f6.hex_83.Thm_GlobalTheory_AutMult_IsTensorMap_apply
import Theorems.hex_29.hex_f6.Thm_GlobalTheory_CompanionTheory_FourierN_nb_add
import Theorems.hex_2d.hex_98.Thm_GlobalTheory_CompanionTheory_FourierN_nb_zero
import Theorems.hex_5b.hex_cf.Thm_GlobalTheory_IsGradedMap_id
import Theorems.hex_e0.hex_2e.Thm_GlobalTheory_LFun_IsSatVecU_map
import Theorems.hex_c0.hex_3a.Thm_GlobalTheory_LFun_val_one
import Theorems.hex_49.hex_4a.Thm_GlobalTheory_Published_HasseNorm_cm
import Theorems.hex_fc.hex_7d.Thm_GlobalTheory_RestrMeas_IsHaarProd_map
import Theorems.hex_f2.hex_c4.Thm_GlobalTheory_SW_TensVac_Good_proj
import Theorems.hex_37.hex_64.Thm_GlobalTheory_SegreCoord_RankOne_map
import Theorems.hex_dd.hex_f8.Thm_GlobalTheory_SplitChart_comp_apply
import Theorems.hex_ab.hex_eb.Thm_GlobalTheory_ThFr_Gauss_one_mem
import Theorems.hex_68.hex_eb.Thm_ReciprocityTheory_ChartRestriction_G_FD_MajorantOperators_zero_mem
import Theorems.hex_41.hex_df.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_val_one
import Theorems.hex_d6.hex_dd.Thm_ReciprocityTheory_L2DbarEstimates_C_ext
import Theorems.hex_38.hex_f6.Thm_ReciprocityTheory_L2DbarEstimates_Y_b
import Theorems.hex_10.hex_a4.Thm_ReciprocityTheory_L2DbarEstimates_Y_hy
import Theorems.hex_ff.hex_1c.Thm_ReciprocityTheory_L2DbarEstimates_ext
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GlobalTheory.LFun.val_one



set_option autoImplicit false
noncomputable section
open scoped Matrix NNReal ENNReal ComplexConjugate TensorProduct Topology
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.L2.Theta Formalism.L2.Pj Formalism.IndefR.Datum MeasureTheory Filter
open GlobalTheory.AutomorphicL2Unitary GlobalTheory.AdelicU GlobalTheory.Doubling GlobalTheory.Cont GlobalTheory.MixModel
open GlobalTheory.IndefiniteRowSideFullHecke.ModerateGrowthSchwartz (schwartzA)
open GlobalTheory.StdUnn PositivityTheory.GramSchwartzFunctions PositivityTheory.GramSchwartzFunctions.BC PositivityTheory.PfSWUS
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open IsDedekindDomain NumberField
open GlobalTheory.RegSch (ikS projS Lvl)
open PositivityTheory PositivityTheory.Rg PositivityTheory.Rg.Rsw PositivityTheory.Rg.Rsw.L PositivityTheory.Rg.Rsw.L.LCutId
open GlobalTheory.StdUnn.Model
variable {D : D7} {n : ℕ}
set_option maxHeartbeats 800000
namespace PositivityTheory.Rg.Rsw.L.LCutId
theorem _root_.solution {nb : hermA D n → G D n} (hnb : IsNMap nb) {v : Pl D} {y : hermA D n} (hy : IntAt v y) :
    nb y ∈ KAt D n v := by
  obtain ⟨hi, ho, hint⟩ := hy
  have hcv : ∀ (v' : Pl D) i j, cv D v' (y.1 i j) ∈ intLoc D.host.F D.host.E v' := by
    intro v' i j
    by_cases hv : v' = v
    · subst hv; exact hint i j
    · rw [ho v' hv i j]; exact zero_mem _
  have hinv : (nb y)⁻¹ = nb (-y) := by
    rw [inv_eq_iff_mul_eq_one, ← GlobalTheory.CompanionTheory.FourierN.nb_add hnb, add_neg_cancel, GlobalTheory.CompanionTheory.FourierN.nb_zero hnb]
  have hstab : ∀ v' : Pl D, proj D.sp.cm.sig (Jst D n) v' (nb y) ∈
      stabLoc D.sp.cm.sig (Jst D n) (stdLattice D.host.E (n + n)) v' := by
    intro v'
    refine stab_of_int v' _ (fun i j => ?_) (fun i j => ?_)
    · change ((mat (nb y)).map (cv D v')) i j ∈ _
      rw [mat_nb_map hnb]
      exact unipotent_block_mem_subring _ _ (fun a b => hcv v' a b) i j
    · rw [← map_inv, ← map_inv, hinv]
      change ((mat (nb (-y))).map (cv D v')) i j ∈ _
      rw [mat_nb_map hnb]
      refine unipotent_block_mem_subring _ _ (fun a b => ?_) i j
      show cv D v' ((-y).1 a b) ∈ _
      rw [show (-y).1 a b = -(y.1 a b) from rfl, RingHom.map_neg]
      exact neg_mem (hcv v' a b)
  have harch : ∀ w, projArch D.sp.cm.sig (Jst D n) w (nb y) = 1 := fun w =>
    Subtype.ext (Units.ext (mat_nb_map_one hnb _ y fun a b => hi w a b))
  have hoff : ∀ v' ≠ v, proj D.sp.cm.sig (Jst D n) v' (nb y) = 1 := fun v' hv =>
    Subtype.ext (Units.ext (mat_nb_map_one hnb _ y fun a b => ho v' hv a b))
  refine Subgroup.mem_inf.2 ⟨?_, ?_⟩
  · show nb y ∈ levelAll D.sp.cm.sig (Jst D n) (stdLattice D.host.E (n + n)) 1
    refine Subgroup.mem_inf.2 ⟨mem_levelOpen.2 hstab, Subgroup.mem_iInf.2 fun w => ?_⟩
    rw [Subgroup.mem_comap, harch w]
    exact one_mem _
  · refine Subgroup.mem_inf.2 ⟨?_, ?_⟩
    · show nb y ∈ MonoidHom.ker _
      rw [MonoidHom.mem_ker]
      have e := mat_nb_map_one hnb (Algebra.TensorProduct.map (fstA D.host.F) (AlgHom.id D.host.F D.host.E)).toRingHom y
        fun a b => fst_zero _ fun w => hi w a b
      apply Units.ext
      rw [MonoidHom.comp_apply, Formalism.UG.bc, Units.coe_map, Units.val_one]
      exact e
    · refine Subgroup.mem_iInf.2 fun v' => Subgroup.mem_iInf.2 fun hv' => ?_
      rw [MonoidHom.mem_ker]
      exact hoff v' fun h => hv' (Finset.mem_singleton.2 h)
end PositivityTheory.Rg.Rsw.L.LCutId
