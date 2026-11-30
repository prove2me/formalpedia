-- Prove2me | solution 1 for P2M_GroundTheory_Heights__Heights_HilbertSamuel_PowerBlockTop_const_tensorPowH_496235f69de2
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-29T12:26:30.85313+00:00
-- url     : https://prove2.me/submissions/ec41074b-b080-474d-ac75-c582767f858e

import Mathlib
import Definitions.hex_3b.hex_84.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ArithmeticIntersection_MixedFieldContraction_ContractMixedFieldStatement
import Definitions.hex_ed.hex_7a.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_InterRedF
import Definitions.hex_eb.hex_61.Def_GroundTheory_HeightsAndTheta_Heights_Intersections_TableDegreeThreeBase
import Definitions.hex_53.hex_d1.Def_GroundTheory_HeightsAndTheta_Heights_OrbitLimits_ImageCoord
import Definitions.hex_0c.hex_8c.Def_GroundTheory_HeightsAndTheta_Heights_OrbitLimits_ArithSystem
import Definitions.hex_40.hex_85.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_PCoordArithOfFnField
import Definitions.hex_f3.hex_bc.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_StatementsPowerBlock
import Definitions.hex_3d.hex_11.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_StatementsChangeOfModel
import Definitions.hex_ad.hex_94.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_StatementsAddBlockIsometric
import Definitions.hex_fd.hex_e4.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_PPowerBlockTop
import Theorems.hex_bf.hex_ab.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_PowerBlockTop_isSmoothHerm_tensorPowH_77315a08f083
import Theorems.hex_e8.hex_b3.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_PowerBlockTop_update_tensorPowH_9d9664c93a5d
import Theorems.hex_18.hex_12.Thm_GroundTheory_Arith_SchemeCoh_ProjTwist_ext
import Theorems.hex_31.hex_a8.Thm_GroundTheory_Arith_SchemeCoh_ProjTwist_val_add
import Theorems.hex_44.hex_64.Thm_GroundTheory_Arith_SchemeCoh_ProjTwist_val_mkSection
import Theorems.hex_91.hex_33.Thm_GroundTheory_Arith_SchemeCoh_ProjTwist_val_neg
import Theorems.hex_13.hex_f9.Thm_GroundTheory_Arith_SchemeCoh_ProjTwist_val_sub
import Theorems.hex_69.hex_95.Thm_GroundTheory_Arith_SchemeCoh_ProjTwist_val_zero
import Theorems.hex_b1.hex_db.Thm_P2M_GroundTheory_Heights__Heights_CP_liftCLM_apply_9967eb0e0ab3
import Theorems.hex_c8.hex_1a.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_ProjLine_y_one_661faae583ac
import Theorems.hex_51.hex_30.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_ProjLine_y_zero_4f3b615e7508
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
open MvPolynomial ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.ArakelovGeometry ReciprocityTheory.ChartRestriction.G.AI.I1 ReciprocityTheory.ChartRestriction.G.AI.I4
noncomputable section
open GroundTheory.Heights₂.Heights.HilbertSamuel.PowerBlockTop
variable {K : Type} [Fintype K] {ι : K → Type} [∀ k, Fintype (ι k)]
namespace GroundTheory.Heights₂.Heights.HilbertSamuel.PowerBlockTop
theorem _root_.solution {I : AllFam} (hI : I.IsFamily) {P : Ideal (MRing ι)} {n : ℕ} (hP : IsArithVar P n)
    {A : ReciprocityTheory.ChartRestriction.G.Geo.HermLine ι} (hA : IsSmoothHerm A) (t : ℕ) :
    I K ι P n (fun _ => tensorPowH A t) = ((t + 1 : ℕ) : ℝ) ^ n * I K ι P n (fun _ => A) := by
  classical
  let Lr : ℕ → Fin n → ReciprocityTheory.ChartRestriction.G.Geo.HermLine ι := fun r i => if (i : ℕ) < r then tensorPowH A t else A
  have hLr : ∀ r j, IsSmoothHerm (Lr r j) := fun r j => by
    simp only [Lr]
    split_ifs
    · exact isSmoothHerm_tensorPowH hA t
    · exact hA
  have step : ∀ r, r ≤ n → I K ι P n (Lr r) = ((t + 1 : ℕ) : ℝ) ^ r * I K ι P n (Lr 0) := by
    intro r
    induction r with
    | zero => intro _; simp
    | succ r ih =>
      intro hr
      let j : Fin n := ⟨r, hr⟩
      have e1 : Lr (r + 1) = Function.update (Lr r) j (tensorPowH A t) := by
        funext i
        by_cases hi : i = j
        · subst hi; simp [Lr, j]
        · have : (i : ℕ) ≠ r := fun h => hi (Fin.ext h)
          rw [Function.update_of_ne hi]
          simp only [Lr]
          congr 1
          exact propext ⟨fun h => by omega, fun h => by omega⟩
      have e2 : Lr r = Function.update (Lr r) j A := by
        funext i
        by_cases hi : i = j
        · subst hi; simp [Lr, j]
        · rw [Function.update_of_ne hi]
      rw [e1, update_tensorPowH hI hP (hLr r) j hA t, ← e2, ih (by omega), pow_succ]
      ring
  have hn := step n le_rfl
  have e3 : Lr n = fun _ => tensorPowH A t := by funext i; simp [Lr, i.2]
  have e4 : Lr 0 = fun _ => A := by funext i; simp [Lr]
  rw [e3, e4] at hn
  exact hn
end GroundTheory.Heights₂.Heights.HilbertSamuel.PowerBlockTop
