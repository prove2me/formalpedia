-- Prove2me | solution 1 for P2M_GroundTheory_Heights__Heights_HilbertSamuel_PowerBlockTop_proof_98a9a3da580e
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-02T18:16:54.683149+00:00
-- url     : https://prove2.me/submissions/86fc421f-6f99-405b-ad8b-8f8bf900151f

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
import Theorems.hex_e1.hex_0e.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_PowerBlockTop_tensorPowH_a_285442be51fe
import Theorems.hex_c2.hex_6a.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_PowerBlockTop_tensorPowH_h_70b56a02178b
import Theorems.hex_bf.hex_ab.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_PowerBlockTop_isSmoothHerm_tensorPowH_77315a08f083
import Theorems.hex_d1.hex_0f.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_PowerBlockTop_const_tensorPowH_496235f69de2
import Theorems.hex_5f.hex_b7.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_PowerBlockTop_blockFnField_addBlock_503d091f1d6e
import Theorems.hex_31.hex_a8.Thm_GroundTheory_Arith_SchemeCoh_ProjTwist_val_add
import Theorems.hex_44.hex_64.Thm_GroundTheory_Arith_SchemeCoh_ProjTwist_val_mkSection
import Theorems.hex_91.hex_33.Thm_GroundTheory_Arith_SchemeCoh_ProjTwist_val_neg
import Theorems.hex_13.hex_f9.Thm_GroundTheory_Arith_SchemeCoh_ProjTwist_val_sub
import Theorems.hex_69.hex_95.Thm_GroundTheory_Arith_SchemeCoh_ProjTwist_val_zero
import Theorems.hex_b1.hex_db.Thm_P2M_GroundTheory_Heights__Heights_CP_liftCLM_apply_9967eb0e0ab3
import Theorems.hex_dd.hex_36.Thm_P2M_GroundTheory_Heights__Heights_ConeTrdeg_proof_69ca55d428ae
import Theorems.hex_82.hex_08.Thm_P2M_GroundTheory_Heights__Heights_CoordConeArithVar_proof_c88814975c4f
import Theorems.hex_8e.hex_c1.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_CoordArithOfFnField_proof_0b345c655c4f
import Theorems.hex_c8.hex_1a.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_ProjLine_y_one_661faae583ac
import Theorems.hex_51.hex_30.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_ProjLine_y_zero_4f3b615e7508
import Theorems.hex_ff.hex_39.Thm_P2M_GroundTheory_Heights__Heights_IndefiniteRowSideFullHecke_Inter_isPullHerm_pullHerm_924295e2684a
import Theorems.hex_61.hex_40.Thm_P2M_GroundTheory_Heights__Heights_IntDomainDim_proof_5fd7126bc8a9
import Theorems.hex_38.hex_e8.Thm_P2M_GroundTheory_Heights__Heights_Inter_IsPullHerm_isSmoothHerm_6e095cc736f9
import Theorems.hex_f3.hex_96.Thm_P2M_GroundTheory_Heights__Heights_Inter_PushforwardProjectivePoint_proof_8635eeb8fcd1
import Theorems.hex_75.hex_82.Thm_P2M_GroundTheory_Heights__Heights_Inter_ThmIMultilin_proof_fab781e67397
import Theorems.hex_0c.hex_08.Thm_P2M_GroundTheory_Heights__Heights_Targets_ImageCoord_proof_ddd24dd5c8df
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
open PowerBlockTop
namespace GroundTheory.Heights₂.Heights.HilbertSamuel
namespace PowerBlockTop
theorem _root_.solution (hPF : PFCoordStatement) (hIso : IsomInvariance.Statement)
    (hAB : AddBlockIsometric.Statement) : PowerBlockTop.Statement := by
  classical
  intro K _ _ ι _ Ω _ _ y D A m N v B I hI hy hA hm hv hgen hBa hBs hmet

  have hnz : ∀ k, ∃ i, y ⟨k, i⟩ ≠ 0 := fun k => by
    obtain ⟨i, hi⟩ := hy.2.1.2.2 k
    refine ⟨i, fun h0 => hi ?_⟩
    show mConeMap _ (X _) = 0
    simp [mConeMap, h0]
  choose c hc using hnz

  obtain ⟨j₀, hj₀⟩ : ∃ j, v j ≠ 0 := by
    obtain ⟨u, -, hu⟩ := hgen c hc
    by_contra h
    simp only [not_exists, not_not] at h
    simp [h] at hu
  have hFn := blockFnField_addBlock c hc hv
  have hbm := isBlockMap_oldV (ι := ι) N
  have hyv : IsArithVar (mCoordIdeal (addBlock y v)) (D + 1) :=
    CoordArithOfFnField.proof K ι (Option K) (addIdx ι N) Ω y (addBlock y v) (D + 1) ⟨none⟩
      (fun k => by
        cases k with
        | none => exact ⟨j₀, hj₀⟩
        | some k => exact ⟨c k, hc k⟩) hFn.symm hy
  have hcomp : addBlock y v ∘ oldV N = y := rfl
  have himg : imageZ (oldV N) (mCoordIdeal (addBlock y v)) = mCoordIdeal y := by
    rw [GroundTheory.Heights₂.Heights.Targets.ImageCoord.proof K ι (Option K) (addIdx ι N) some (oldV N) Ω (addBlock y v) hbm,
      hcomp]
  have hAm : IsSmoothHerm (tensorPowH A (m - 1)) := isSmoothHerm_tensorPowH hA _
  have hm' : m - 1 + 1 = m := Nat.sub_add_cancel hm
  have hpull := GroundTheory.Heights₂.Heights.IndefiniteRowSideFullHecke.Inter.isPullHerm_pullHerm hbm (tensorPowH A (m - 1))

  have hPFe := hPF I hI K ι (Option K) (addIdx ι N) some (oldV N) Ω (addBlock y v) (D + 1)
    (fun _ => tensorPowH A (m - 1)) (fun _ => GroundTheory.Heights₂.Heights.IndefiniteRowSideFullHecke.Inter.pullHerm hbm (tensorPowH A (m - 1)))
    hbm hyv (by rw [himg]; exact hy) (fun _ => hAm) (fun _ => hpull)
  rw [IntermediateField.relfinrank_eq_one_iff.mpr (by rw [hcomp, hFn]), Nat.cast_one, one_mul, himg] at hPFe

  have hiso : ∀ _ : Fin (D + 1), IsIsometricOn (mCoordIdeal (addBlock y v)) B
      (GroundTheory.Heights₂.Heights.IndefiniteRowSideFullHecke.Inter.pullHerm hbm (tensorPowH A (m - 1))) := fun _ =>
    hAB K ι Ω y D A m N v B _ hy hm hv hgen hBa
      (by
        show pullDeg some (tensorPowH A (m - 1)).a = _
        rw [tensorPowH_a, hm'])
      (fun z => by
        show (tensorPowH A (m - 1)).h (fun p => z (oldV N p)) = _
        rw [tensorPowH_h, hm']
        rfl) hmet
  have e1 := hIso (Option K) (addIdx ι N) (I (Option K) (addIdx ι N)) (hI _ _) (mCoordIdeal (addBlock y v)) (D + 1)
    (fun _ => B) (fun _ => GroundTheory.Heights₂.Heights.IndefiniteRowSideFullHecke.Inter.pullHerm hbm (tensorPowH A (m - 1))) hyv (fun _ => hBs)
    (fun _ => GroundTheory.Heights₂.Heights.Inter.IsPullHerm.isSmoothHerm hbm hpull hAm) hiso
  rw [e1, hPFe, const_tensorPowH hI hy hA, hm']
end PowerBlockTop
end GroundTheory.Heights₂.Heights.HilbertSamuel
