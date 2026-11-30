-- Prove2me | solution 1 for ReciprocityTheory.ChartRestriction.DS.Lap.CurveContinuity.aesm_int
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-30T15:26:19.002831+00:00
-- url     : https://prove2.me/submissions/05cc1f62-5798-4591-ae3d-30d4c80662fe

import Definitions.hex_02.hex_a3.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_LaplaceOperators_LaplaceEstimates_PsiDatumStatement
import Definitions.hex_a9.hex_cf.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_LaplaceOperators_SpectralGap_ContinuousBlkWConj
import Definitions.hex_57.hex_ed.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_LaplaceOperators_ReproducingKernels_IntSOfSIntFin
import Definitions.hex_91.hex_a3.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_MultiplicityOne_InHolds
import Definitions.hex_b2.hex_89.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_MultiplicityOne_HermitianMeasures_JSIntFin
import Definitions.hex_5b.hex_a9.Def_Formalism_RealPlaceAnalysis_FinalF
import Definitions.hex_93.hex_a1.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_LaplaceOperators_LaplaceEstimates_SmoothMatrixMaps_ContinuousSecondMatrix
import Theorems.hex_8e.hex_e6.Thm_P2M_ReciprocityTheory_ChartRestriction_DS_Lap_CurveContinuity_uh_mul__9048a051b264
import Theorems.hex_fe.hex_12.Thm_ReciprocityTheory_ChartRestriction_DS_Lap_CurveContinuity_inUJ_conj
import Theorems.hex_87.hex_b3.Thm_ReciprocityTheory_ChartRestriction_DS_Lap_CurveContinuity_ae_supp
import Theorems.hex_3b.hex_54.Thm_ReciprocityTheory_ChartRestriction_DS_Lap_CurveContinuity_continuous_first_matrix
import Theorems.hex_7d.hex_cc.Thm_ReciprocityTheory_ChartRestriction_DS_Lap_CurveContinuity_continuous_second_matrix
import Theorems.hex_50.hex_31.Thm_ReciprocityTheory_ChartRestriction_DS_Lap_CurveContinuity_suppA_closed
import Theorems.hex_34.hex_8e.Thm_ReciprocityTheory_ChartRestriction_DS_Lap_CurveContinuity_cont_gp
import Theorems.hex_a5.hex_4d.Thm_ReciprocityTheory_ChartRestriction_DS_Lap_CurveContinuity_psiGen_cont
import Theorems.hex_db.hex_b0.Thm_Formalism_FourierDecayAlt_P_weyl_subgroup_closed
import Theorems.hex_ac.hex_68.Thm_Formalism_GradedWeylDivisibility_CoeffHom_prod
import Theorems.hex_e2.hex_dc.Thm_Formalism_REAL_indefinite_unitary_mul_mem
import Theorems.hex_2b.hex_57.Thm_ReciprocityTheory_ChartRestriction_DS_IsSmoothVecU_smul
import Theorems.hex_82.hex_1f.Thm_ReciprocityTheory_ChartRestriction_DS_Lap_hcTypeW_uRep


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MeasureTheory Matrix Filter Topology
open scoped InnerProductSpace
open ReciprocityTheory ReciprocityTheory.ChartRestriction ReciprocityTheory.ChartRestriction.DS ReciprocityTheory.ChartRestriction.DS.Lap
open ReciprocityTheory.ChartRestriction.DS.Lap.CurveContinuity
open Formalism.QuantumDeterminants
attribute [local instance] Matrix.normedAddCommGroup Matrix.normedSpace
variable {k r : ℕ} {z : Fin (2 * r + k + 1) → ℂ} {μW μN : Measure (Mt k r)}
variable {u : Fin k → ℝ} {Vp : Type} [NormedAddCommGroup Vp] [InnerProductSpace ℂ Vp] [CompleteSpace Vp]
  {c : Fin r → ℂ} {π : Mat k r → (Vp →L[ℂ] Vp)}
namespace ReciprocityTheory.ChartRestriction.DS.Lap.CurveContinuity
theorem _root_.solution {ε : Fin (2 * r + k + 1) → Bool} {P : Mat k r} (hP : Formalism.MainNotions.S.IsCayley k r ε P)
    (hB : IsBData z c u π μW μN) {x : Mat k r} (hx : x ∈ UH (Hpk k r)) (ξ : Vp)
    (G : Mat k r → ℂ) (hG : ContinuousOn G (UJset ε)) (e : Mat k r) (he : Formalism.REAL.inUJ ε e) :
    AEStronglyMeasurable (fun p : Mt k r × Mt k r => G (P * (Matrix.of p.1 * Matrix.of p.2 * x) * P⁻¹ * e) •
      chiInv (Formalism.MainNotions.S.psiGen k r z c) π (Matrix.of p.1) (Matrix.of p.2) ξ) (μW.prod μN) := by
  obtain ⟨hz, hT, hc, hπ, hW, hN⟩ := hB
  have hU := hcTypeW_uRep k r z u Vp π hz hT hπ
  have hWc := Formalism.FourierDecayAlt.P.weyl_subgroup_closed k r z
  rw [← Measure.restrict_eq_self_of_ae_mem (ae_supp hW hN)]
  refine ContinuousOn.aestronglyMeasurable ?_ suppA_closed.measurableSet
  refine ContinuousOn.smul ?_ ?_
  · refine hG.comp ((cont_gp P x).matrix_mul continuous_const).continuousOn ?_
    intro p hp
    exact Formalism.REAL.indefinite_unitary_mul_mem ε (inUJ_conj hP (uh_mul' (uh_mul' hp.1.1 hp.2.1) hx)) he
  · unfold chiInv
    refine ContinuousOn.smul ((continuous_star.comp ((psiGen_cont z c).comp continuous_second_matrix)).continuousOn) ?_
    have hinv : ContinuousOn (fun p : Mt k r × Mt k r => (Matrix.of p.1 : Mat k r)⁻¹) (suppA k r z) := by
      intro p hp
      have hdet : IsUnit (Matrix.of p.1 : Mat k r).det := hWc.unit _ hp.1
      refine ContinuousAt.continuousWithinAt ?_
      refine (continuousAt_matrix_inv _ ?_).comp continuous_first_matrix.continuousAt
      rw [← hdet.unit_spec]
      exact NormedRing.inverse_continuousAt hdet.unit
    exact (hU.2.2 ξ).comp hinv (fun p hp => hWc.inv_mem _ hp.1)
end ReciprocityTheory.ChartRestriction.DS.Lap.CurveContinuity
