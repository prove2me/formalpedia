-- Prove2me | solution 1 for PI.WBL.Cv.BeC.beConv_of
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-29T13:31:06.675134+00:00
-- url     : https://prove2.me/submissions/cd79f04b-6246-42ec-bd9f-ef67f801512a

import Definitions.hex_6d.hex_9c.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_BesselDecayBounds_NonnegNormSums_SumNonnegNorms
import Definitions.hex_7c.hex_a0.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_BesselDecayBounds_BesselUnitNorm_BesselNormSteps_BesselLine_ConvMeas
import Definitions.hex_76.hex_5c.Def_Formalism_SharpRestriction_CuspSpanNormBounds_KfinOfMemLowKSub
import Definitions.hex_b4.hex_1c.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_BesselDecayBounds_NonnegNormSums_IntegrandCont
import Theorems.hex_b9.hex_f0.Thm_PI_WBL_Cv_BeC_cont_trans
import Theorems.hex_ac.hex_68.Thm_Formalism_GradedWeylDivisibility_CoeffHom_prod
import Theorems.hex_eb.hex_1f.Thm_Formalism_MainNotions_LeviCoordinates_smooth_vectors_translate_unitary
import Theorems.hex_36.hex_9a.Thm_PI_WBL_Cv_BeC_cont_on
import Theorems.hex_87.hex_ea.Thm_PI_WBL_Cv_BeC_decayOn_of_pt
import Theorems.hex_17.hex_d3.Thm_PI_WBL_Cv_BeC_equiv_on
import Theorems.hex_13.hex_f2.Thm_PI_WBL_Cv_BeC_herm_on
import Theorems.hex_a3.hex_57.Thm_PI_WBL_Cv_BeC_int_on
import Theorems.hex_cb.hex_4e.Thm_PI_WBL_Cv_BeC_ptDec_DD


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory Matrix Finset Filter Topology
open scoped InnerProductSpace
noncomputable section
open PI PI.WBL PI.WBL.Cv PI.WBL.Cv.BeC
open Formalism.QuantumDeterminants Formalism.MainNotions.S Formalism.MainNotions.S.ThB Formalism.BasicNotions PI.BesselLine PI.WBL PI.WBL.Cv
variable {k r : ℕ} {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  {Wp : Type} [NormedAddCommGroup Wp] [InnerProductSpace ℂ Wp] [CompleteSpace Wp]
namespace PI.WBL.Cv.BeC
theorem _root_.solution (z : Fin (2 * r + k + 1) → ℂ) (c : ℂ) (π : Mx k r → (Wp →L[ℂ] Wp))
    (μW μN : Measure (Mt k r)) [SFinite μN] (σ : Mx k r → (H →L[ℂ] H)) (a : ℝ) {w0 : H}
    (hG : GrpF k r z) (hσ : SigU σ) (hπ : PiU z π) (hψ : PsiF k r z c) (hM : MeasF z π μW μN)
    (hcont : ∀ w : H, ContinuousOn (fun g => σ g w) (UH (Hpk k r))) (ha : 1 ≤ a)
    (hgr : Integrable (fun p : Mt k r × Mt k r => Formalism.FourierDecayAlt.B.gN (Matrix.of p.1 * Matrix.of p.2) ^ (1 - a))
      (μW.prod μN))
    (hI3 : DecInf σ a) (hw0 : IsKFinHpk (k := k) (r := r) σ w0) : BeConvAt z c π μW μN σ w0 := by
  have hP : PtDec σ a (VDK σ w0) := by
    intro v hv
    rcases hv with hv | hv
    · exact ptDec_DD hG hσ ha (hI3 w0 hw0) v hv
    · exact hI3 v hv
  have hD : DecayOn μW μN σ (VDK σ w0) := decayOn_of_pt z π μW μN σ a hG hM hcont hgr hP
  have hst : ∀ g ∈ UH (Hpk k r), ∀ v ∈ smoothVecs (k := k) (r := r) σ, σ g v ∈ smoothVecs (k := k) (r := r) σ :=
    fun g hg v hv => Formalism.MainNotions.LeviCoordinates.smooth_vectors_translate_unitary hσ.2.1 hv hg
  refine ⟨int_on z c π μW μN σ hG hπ hM hD, cont_on z c π μW μN σ hG hπ hM hD,
    equiv_on z c π μW μN σ hG hσ hπ hψ hM hD, ?_, herm_on z c π μW μN σ hG hσ hπ hψ hM hD,
    fun u hu v hv => cont_trans z c π μW μN σ a hG hσ hπ hM hcont hgr ha hu (hP v hv)⟩
  intro h hh m hm u hu v hv
  have hhm : h * m ∈ UH (Hpk k r) := hG.1 _ hh.1 _ hm.1
  have e1 := herm_on z c π μW μN σ hG hσ hπ hψ hM hD u hu (σ (h * m) v) (hst _ hhm v hv)
  have e2 := equiv_on z c π μW μN σ hG hσ hπ hψ hM hD h hh m hm v hv u hu
  have e3 := herm_on z c π μW μN σ hG hσ hπ hψ hM hD u hu v hv
  rw [e2, ← e3] at e1
  have e4 := congrArg ContinuousLinearMap.adjoint e1
  rw [ContinuousLinearMap.adjoint_adjoint, ContinuousLinearMap.adjoint_comp,
    ContinuousLinearMap.adjoint_adjoint] at e4
  exact e4
end PI.WBL.Cv.BeC
