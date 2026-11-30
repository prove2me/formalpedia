-- Prove2me | solution 1 for P2M_GroundTheory_Heights__Heights_LowerBoundFree_MuMeasureLimit_proof_c1421adbcccc
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-29T15:13:03.29652+00:00
-- url     : https://prove2.me/submissions/79ace533-b176-4d8b-a84f-2f1d2b496a03

import Mathlib
import Definitions.hex_29.hex_7c.Def_GroundTheory_HeightsAndTheta_Heights_HodgeLowerBound_StatementsMuMeasureLimit
import Definitions.hex_06.hex_6a.Def_GroundTheory_HeightsAndTheta_Heights_HodgeLowerBound_StatementsMuRegMass
import Definitions.hex_8b.hex_c3.Def_GroundTheory_HeightsAndTheta_Heights_HodgeLowerBound_StatementsMuRegTruncLimit
import Definitions.hex_6c.hex_06.Def_GroundTheory_HeightsAndTheta_Heights_HodgeLowerBound_StatementsMuRegTail
import Definitions.hex_07.hex_17.Def_GroundTheory_HeightsAndTheta_Heights_HodgeLowerBound_StatementsMuHomTail
import Definitions.hex_fd.hex_71.Def_GroundTheory_HeightsAndTheta_Heights_HodgeLowerBound_StatementsMuHomMeanMass
import Definitions.hex_99.hex_b5.Def_GroundTheory_HeightsAndTheta_Heights_HodgeLowerBound_PMuMeasureLimit
import Theorems.hex_5d.hex_5e.Thm_P2M_GroundTheory_Heights__Heights_LowerBoundFree_ptsIntegral_div_two_b0ddb4bb1fda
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
open GroundTheory GroundTheory.Heights₂ GroundTheory.Heights₂.Heights GroundTheory.Heights₂.Heights.LowerBoundFree
open MvPolynomial ReciprocityTheory.ChartRestriction.G.Geo Filter Topology
namespace GroundTheory.Heights₂.Heights.LowerBoundFree
namespace MuMeasureLimit
theorem _root_.solution (hM : MuRegMass.Statement) (hT : MuRegTruncLimit.Statement)
    (hR : MuRegTail.Statement) (hH : MuHomTail.Statement) (hN : MuHomMeanMass.Statement) :
    MuMeasureLimit.Statement := by
  intro II Ψ _ _ K _ ι _ Ω _ _ E _ _ D O Lt _ _ _ X B _ _
  refine ⟨?_, ?_⟩
  · have hU : Tendsto (fun t => ptsIntegral (e := D.n) (mCoordIdeal D.y)
        (fun _ z => Real.log ((muReg X.H X.S B t).h z)) X.Cd.cuspWeight) (𝓝[>] 0)
        (𝓝 (ptsIntegral (e := D.n) (mCoordIdeal D.y) (fun _ => phMu X.H) X.Cd.cuspWeight)) := by
      rw [Metric.tendsto_nhds]
      intro ε hε
      have hδ : 0 < ε / 4 := by positivity
      obtain ⟨R, hR1, hR2⟩ := ((hR II Ψ K ι Ω E D O Lt X B (ε / 4) hδ).and
        (Metric.tendsto_nhds.1 (hH II Ψ K ι Ω E D O Lt X) (ε / 4) hδ)).exists
      filter_upwards [hR1, Metric.tendsto_nhds.1 (hT II Ψ K ι Ω E D O Lt X B R) (ε / 4) hδ] with t h1 h2
      rw [Real.dist_eq] at h2 hR2 ⊢
      rw [abs_le] at h1
      rw [abs_lt] at h2 hR2 ⊢
      constructor <;> linarith [h1.1, h1.2, h2.1, h2.2, hR2.1, hR2.2]
    simp only [ptsIntegral_div_two]
    rw [← hN II Ψ K ι Ω E D O Lt X]
    exact hU.div_const 2
  · exact tendsto_const_nhds.congr' ((hM II Ψ K ι Ω E D O Lt X B).mono fun t ht => ht.symm)
end MuMeasureLimit
end GroundTheory.Heights₂.Heights.LowerBoundFree
