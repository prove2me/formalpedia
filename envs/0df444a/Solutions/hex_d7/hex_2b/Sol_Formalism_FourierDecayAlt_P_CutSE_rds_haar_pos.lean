-- Prove2me | solution 1 for Formalism.FourierDecayAlt.P.CutSE.rds_haar_pos
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-04T14:30:30.679668+00:00
-- url     : https://prove2.me/submissions/02fbc234-a03c-409a-ac21-e2f3ff85cd7d

import Definitions.hex_b7.hex_2e.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutSERDSIpInt
import Definitions.hex_2f.hex_9a.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutGCoreGTRadAdj
import Definitions.hex_43.hex_cc.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutJASAPairLACHaarPos
import Definitions.hex_0d.hex_20.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutSERDSFund
import Theorems.hex_da.hex_16.Thm_Formalism_FourierDecayAlt_P_B2x1_lmulM_cont
import Theorems.hex_14.hex_56.Thm_Formalism_FourierDecayAlt_P_B2x2_lmulM_cont
import Theorems.hex_ec.hex_11.Thm_Formalism_FourierDecayAlt_P_B2x9_lmulM_cont
import Theorems.hex_c7.hex_aa.Thm_Formalism_FourierDecayAlt_P_BetaSesquilinearity_Pr_left
import Theorems.hex_b0.hex_29.Thm_Formalism_FourierDecayAlt_P_CutMP_JA_SA_haar_pos_nhds_one
import Theorems.hex_4b.hex_eb.Thm_Formalism_FourierDecayAlt_P_FrameEntries_glev_inv
import Theorems.hex_4a.hex_af.Thm_Formalism_FourierDecayAlt_P_FrameEntries_inv_mul_uh
import Theorems.hex_c5.hex_97.Thm_Formalism_FourierDecayAlt_P_LongWeylElement_lmulM_cont
import Theorems.hex_c2.hex_37.Thm_Formalism_FourierDecayAlt_P_NormBallVolumes_lmulM_cont
import Theorems.hex_08.hex_46.Thm_Formalism_FourierDecayAlt_P_Qx2_PolyFam_at
import Theorems.hex_ce.hex_f5.Thm_Formalism_FourierDecayAlt_P_Qx4_glev_inv
import Theorems.hex_36.hex_d0.Thm_Formalism_FourierDecayAlt_P_Qx8_glev_inv
import Theorems.hex_37.hex_9f.Thm_Formalism_FourierDecayAlt_P_Qx8_inv_mul_uh
import Theorems.hex_b1.hex_2a.Thm_Formalism_FourierDecayAlt_P_RankOneEmbeddings_R1_lmulM_cont
import Theorems.hex_76.hex_28.Thm_Formalism_FourierDecayAlt_P_RankOneEmbeddings_Wb_lmulM_cont
import Theorems.hex_ec.hex_32.Thm_Formalism_FourierDecayAlt_Q_EabGlW_hinv
import Theorems.hex_4b.hex_03.Thm_Formalism_FourierDecayAlt_Q_LeftMultiplicationRule_glev_inv
import Theorems.hex_fa.hex_cf.Thm_Formalism_FourierDecayAlt_Q_LeftMultiplicationRule_hinv
import Theorems.hex_10.hex_cc.Thm_Formalism_FourierDecayAlt_Q_TInvW_glev_inv


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory Filter Topology
open scoped ContDiff
noncomputable section
open Formalism Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P Formalism.FourierDecayAlt.P.CutSE
open Formalism.REAL Formalism.QuantumDeterminants Formalism.FourierDecayAlt.Q Formalism.FourierDecayAlt.Wd Formalism.FourierDecayAlt.P5
attribute [local instance] Matrix.normedAddCommGroup Matrix.normedSpace
variable {k r : ℕ} {Wp Wq : Type} [NormedAddCommGroup Wp] [InnerProductSpace ℂ Wp]
  [NormedAddCommGroup Wq] [InnerProductSpace ℂ Wq] [FiniteDimensional ℂ Wq] [FiniteDimensional ℂ Wp]
namespace Formalism.FourierDecayAlt.P.CutSE
theorem _root_.solution {μ : Measure (Mt k r)} (hμ : B.IsHaarOn (Glev k r (Fin.last r)) μ) {g₀ : Mx k r}
    (hg₀ : g₀ ∈ Glev k r (Fin.last r)) {V : Set (Mt k r)} (hV : IsOpen V) (hgV : (g₀ : Mt k r) ∈ V) : 0 < μ V := by
  have hinv : ∀ u ∈ Glev k r (Fin.last r), u⁻¹ ∈ Glev k r (Fin.last r) := fun u hu => Formalism.FourierDecayAlt.P.Qx8.glev_inv hu
  have hunit : ∀ u ∈ Glev k r (Fin.last r), IsUnit (u : B.Mat k r).det := fun u hu =>
    Matrix.isUnit_det_of_left_inverse (Formalism.FourierDecayAlt.P.Qx8.inv_mul_uh hu.1)
  have hV1 : IsOpen (lmulM g₀ ⁻¹' V) := hV.preimage (Formalism.FourierDecayAlt.P.B2x1.lmulM_cont _)
  have h1 : ((1 : B.Mat k r) : Mt k r) ∈ lmulM g₀ ⁻¹' V := by
    show g₀ * 1 ∈ V
    rw [mul_one]; exact hgV
  have hpos := Formalism.FourierDecayAlt.P.CutMP.JA.SA.haar_pos_nhds_one hμ hinv hunit hV1 h1
  have e := hμ.left g₀ hg₀
  have hm := Measure.map_apply (μ := μ) (Formalism.FourierDecayAlt.P.B2x1.lmulM_cont (k := k) (r := r) g₀).measurable hV.measurableSet
  rw [e] at hm
  rw [hm]; exact hpos
end Formalism.FourierDecayAlt.P.CutSE
