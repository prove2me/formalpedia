-- Prove2me | solution 1 for GlobalTheory.CovTop.VolUp.OneMeasure.norm_det_mat
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-12-10T20:57:31.136295+00:00
-- url     : https://prove2.me/submissions/770ff412-5af7-42c1-b2e1-74abca01e405

import Mathlib
import Definitions.hex_cd.hex_08.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PermMMulTranspose
import Definitions.hex_ac.hex_e3.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ExpLogNearOne
import Definitions.hex_eb.hex_d1.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_LamBallULe
import Definitions.hex_73.hex_ff.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_UpqLocallyCompactGroup
import Definitions.hex_97.hex_27.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MeasureDetOneFactorNearIdentityLe
import Theorems.hex_be.hex_f8.Thm_Formalism_FourierDecayAlt_P_CapelliAbstractCharacter_star
import Theorems.hex_5b.hex_88.Thm_Formalism_FourierDecayAlt_P_DeterminantVectorSums_star
import Theorems.hex_99.hex_d3.Thm_Formalism_FourierDecayAlt_P_LEx1_L2
import Theorems.hex_45.hex_b3.Thm_Formalism_FourierDecayAlt_P_LEx2_L2
import Theorems.hex_08.hex_46.Thm_Formalism_FourierDecayAlt_P_Qx2_PolyFam_at
import Theorems.hex_4b.hex_6a.Thm_Formalism_IndefR_Cx_CxCore_h2
import Theorems.hex_13.hex_10.Thm_Formalism_NormUnitaryCountingLemmas_Final_h2
import Theorems.hex_85.hex_1c.Thm_GlobalTheory_IndefiniteRowSideFullHecke_UnusedSlot36_NoCommonZero_at
import Theorems.hex_97.hex_de.Thm_GlobalTheory_IsLogBounded_det
import Theorems.hex_fe.hex_fb.Thm_GlobalTheory_LocalQuad_HermClass_Congr_det
import Theorems.hex_f9.hex_06.Thm_GlobalTheory_NormSum_Pair_norm_nonneg
import Theorems.hex_1d.hex_54.Thm_GlobalTheory_UpqExpChart_mat_unitary
import Theorems.hex_1e.hex_18.Thm_GlobalTheory_UpqTopology_jpq_sq
import Theorems.hex_cb.hex_31.Thm_GlobalTheory_UpqTopology_mat_unitary
import Theorems.hex_dc.hex_39.Thm_GlobalTheory_VolPairExists_mat_unitary
import Theorems.hex_b5.hex_f6.Thm_ReciprocityTheory_PGsh_L2_h2
import Theorems.hex_18.hex_1d.Thm_ReciprocityTheory_PGsh_L2_h3


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain MeasureTheory Matrix GlobalTheory.AdLat GlobalTheory.UCls GlobalTheory.SUVol ReciprocityTheory.ChartRestriction.G.FD ReciprocityTheory.ChartRestriction.G.AR.Up GlobalTheory.CovTop.VolUp
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.L2.Theta Formalism.MainNotions.StandardLattice Formalism.IndefR.Lev Formalism.IndefR.Datum GlobalTheory.AdelicScalar
open scoped ENNReal
attribute [local instance] Formalism.BasicNotions.Host.cmStar
noncomputable section
open GlobalTheory GlobalTheory.CovTop GlobalTheory.CovTop.VolUp GlobalTheory.CovTop.VolUp.OneMeasure
open Filter Topology
namespace GlobalTheory.CovTop.VolUp.OneMeasure
theorem _root_.solution {p q : ℕ} (u : UpqT p q) : ‖(UpqT.mat u).det‖ = 1 := by
  have h := congrArg Matrix.det (GlobalTheory.UpqTopology.mat_unitary u)
  rw [Matrix.det_mul, Matrix.det_mul, Matrix.det_conjTranspose] at h
  have hJ : (Formalism.UG.Jpq p q).det ≠ 0 := by
    intro h0
    have := congrArg Matrix.det (GlobalTheory.UpqTopology.jpq_sq (P := p) (Q := q))
    rw [Matrix.det_mul, h0, zero_mul, Matrix.det_one] at this
    exact zero_ne_one this
  have h2 : star (UpqT.mat u).det * (UpqT.mat u).det = 1 := by
    have : (star (UpqT.mat u).det * (UpqT.mat u).det) * (Formalism.UG.Jpq p q).det =
        1 * (Formalism.UG.Jpq p q).det := by
      rw [one_mul]; nth_rewrite 2 [← h]; ring
    exact mul_right_cancel₀ hJ this
  rw [Complex.star_def, Complex.conj_mul'] at h2
  have h3 : ‖(UpqT.mat u).det‖ ^ 2 = 1 := by exact_mod_cast h2
  exact (pow_eq_one_iff_of_nonneg (norm_nonneg _) two_ne_zero).1 h3
end GlobalTheory.CovTop.VolUp.OneMeasure
