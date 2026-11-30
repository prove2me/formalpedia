-- Prove2me | solution 1 for P2M_GroundTheory_Heights__Heights_HilbertSamuel_tendsto_fam_zcomb_bc72187b69b1
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-29T12:20:13.734247+00:00
-- url     : https://prove2.me/submissions/4b7fb5b9-b870-4b2f-84eb-1b23f29b7d78

import Mathlib
import Definitions.hex_07.hex_91.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_StatementsArith
import Definitions.hex_d7.hex_0c.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_StatementsMonomialShift
import Definitions.hex_51.hex_c1.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_StatementsPerturbMonomial
import Definitions.hex_ef.hex_b1.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_StatementsUpperNormalisation
import Definitions.hex_b5.hex_a2.Def_GroundTheory_HeightsAndTheta_Heights_Intersections_PThmAExpand
import Definitions.hex_44.hex_5d.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_IsConjInvariantHZcomb
import Theorems.hex_6b.hex_24.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_fam_eq_famExt_zcomb_4b12d77dd6f6
import Theorems.hex_31.hex_a8.Thm_GroundTheory_Arith_SchemeCoh_ProjTwist_val_add
import Theorems.hex_44.hex_64.Thm_GroundTheory_Arith_SchemeCoh_ProjTwist_val_mkSection
import Theorems.hex_91.hex_33.Thm_GroundTheory_Arith_SchemeCoh_ProjTwist_val_neg
import Theorems.hex_13.hex_f9.Thm_GroundTheory_Arith_SchemeCoh_ProjTwist_val_sub
import Theorems.hex_69.hex_95.Thm_GroundTheory_Arith_SchemeCoh_ProjTwist_val_zero
import Theorems.hex_b1.hex_db.Thm_P2M_GroundTheory_Heights__Heights_CP_liftCLM_apply_9967eb0e0ab3
import Theorems.hex_c8.hex_1a.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_ProjLine_y_one_661faae583ac
import Theorems.hex_51.hex_30.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_ProjLine_y_zero_4f3b615e7508
import Theorems.hex_fd.hex_ac.Thm_P2M_GroundTheory_Heights__Heights_Inter_famExt_apply_175dede7bc86
import Theorems.hex_15.hex_86.Thm_P2M_GroundTheory_Heights__Heights_Inter_famExt_basis_49b303483717
import Theorems.hex_7d.hex_f3.Thm_P2M_GroundTheory_Heights__Heights_Inter_fam_snoc_zpow_be457e2d980a
import Theorems.hex_16.hex_47.Thm_P2M_GroundTheory_Heights__Heights_Inter_fam_update_eq_snoc_8276b4e1bae1
import Theorems.hex_7f.hex_47.Thm_P2M_GroundTheory_Heights__Heights_Inter_hermLine_eq_of_9e6d78ade988
import Theorems.hex_06.hex_8a.Thm_P2M_GroundTheory_Heights__Heights_Inter_isSmoothHerm_hermZpow_47ad9a4aea08
import Theorems.hex_98.hex_f9.Thm_P2M_GroundTheory_Heights__Heights_Inter_isSmoothHerm_ofMetrics_fs_afa86c0133a5
import Theorems.hex_af.hex_de.Thm_P2M_GroundTheory_Heights__Heights_Inter_isSmoothHerm_tensor_ef70dcc84f59
import Theorems.hex_46.hex_2d.Thm_ReciprocityTheory_AnForm_M_ima_apply
import Theorems.hex_6b.hex_e7.Thm_ReciprocityTheory_AnForm_M_rea_apply
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GroundTheory.Arith.SchemeCoh.ProjTwist.val_add
attribute [local simp] GroundTheory.Arith.SchemeCoh.ProjTwist.val_mkSection
attribute [local simp] GroundTheory.Arith.SchemeCoh.ProjTwist.val_neg
attribute [local simp] GroundTheory.Arith.SchemeCoh.ProjTwist.val_sub
attribute [local simp] GroundTheory.Arith.SchemeCoh.ProjTwist.val_zero
attribute [local simp] P2M_GroundTheory_Heights__Heights_CP_liftCLM_apply_9967eb0e0ab3
attribute [local simp] P2M_GroundTheory_Heights__Heights_HilbertSamuel_ProjLine_y_one_661faae583ac
attribute [local simp] P2M_GroundTheory_Heights__Heights_HilbertSamuel_ProjLine_y_zero_4f3b615e7508
attribute [local simp] ReciprocityTheory.AnForm.M.ima_apply
attribute [local simp] ReciprocityTheory.AnForm.M.rea_apply



set_option autoImplicit false
set_option maxSynthPendingDepth 1
open GroundTheory GroundTheory.Heights₂ GroundTheory.Heights₂.Heights GroundTheory.Heights₂.Heights.HilbertSamuel
open MvPolynomial ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.ArakelovGeometry ReciprocityTheory.GeometryOfNumbersTheory Filter Topology
open GroundTheory.Heights₂.Heights.Inter (famExt famExt_apply famExt_basis hermZpow hermLine_eq_of isSmoothHerm_tensor
  isSmoothHerm_hermZpow fam_update_eq_snoc fam_snoc_zpow isSmoothHerm_ofMetrics_fs)
noncomputable section
set_option linter.unusedSectionVars false
variable {K : Type} [Fintype K] {ι : K → Type} [∀ k, Fintype (ι k)]
variable {I : Ideal (MRing ι) → (n : ℕ) → (Fin n → HermLine ι) → ℝ} {P : Ideal (MRing ι)} {n : ℕ}
namespace GroundTheory.Heights₂.Heights.HilbertSamuel
theorem _root_.solution (hI : IsIntersectionFamily I) (hP : IsArithVar P (n + 1)) {A X : HermLine ι}
    (hA : IsSmoothHerm A) (hX : IsSmoothHerm X) :
    Tendsto (fun q : ℕ => I P (n + 1) (fun _ => HermLine.zcomb A X q 1) / (q : ℝ) ^ (n + 1)) atTop
      (𝓝 (I P (n + 1) (fun _ => A))) := by
  have hfull : ∀ q : ℕ, I P (n + 1) (fun _ => HermLine.zcomb A X q 1) =
      famExt I P (n + 1) ![X, A] (fun _ => ![1, (q : ℝ)]) := by
    intro q
    simpa using fam_eq_famExt_zcomb hI hP hA hX q Finset.univ (fun _ => 0)
  have hscale : ∀ q : ℕ, q ≠ 0 → famExt I P (n + 1) ![X, A] (fun _ => ![1, (q : ℝ)]) / (q : ℝ) ^ (n + 1) =
      famExt I P (n + 1) ![X, A] (fun _ => ![1 / (q : ℝ), 1]) := by
    intro q hq
    have hq' : (q : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hq
    have e : (fun _ : Fin (n + 1) => (![1, (q : ℝ)] : Fin 2 → ℝ)) =
        fun i => (fun _ : Fin (n + 1) => (q : ℝ)) i • (![1 / (q : ℝ), 1] : Fin 2 → ℝ) := by
      funext i j
      fin_cases j <;> simp [hq']
    rw [e, MultilinearMap.map_smul_univ, smul_eq_mul, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
    field_simp
  have hlim : Tendsto (fun q : ℕ => famExt I P (n + 1) ![X, A] (fun _ => ![1 / (q : ℝ), 1])) atTop
      (𝓝 (famExt I P (n + 1) ![X, A] (fun _ => ![0, 1]))) := by
    simp only [famExt_apply]
    refine tendsto_finsetSum _ fun s _ => Tendsto.const_mul _ (tendsto_finsetProd _ fun j _ => ?_)
    generalize s j = i
    fin_cases i
    · simpa using (tendsto_one_div_atTop_nhds_zero_nat : Tendsto (fun q : ℕ => 1 / (q : ℝ)) atTop (𝓝 0))
    · simp
  have hval : famExt I P (n + 1) ![X, A] (fun _ => ![0, 1]) = I P (n + 1) (fun _ => A) := by
    have e : (fun _ : Fin (n + 1) => (![0, 1] : Fin 2 → ℝ)) = fun j => Pi.single ((fun _ => (1 : Fin 2)) j) 1 := by
      funext j i
      fin_cases i <;> simp
    rw [e, famExt_basis]
    rfl
  rw [hval] at hlim
  refine hlim.congr' ((eventually_ge_atTop 1).mono fun q hq => ?_)
  dsimp only
  rw [hfull, hscale q (by omega)]
end GroundTheory.Heights₂.Heights.HilbertSamuel
