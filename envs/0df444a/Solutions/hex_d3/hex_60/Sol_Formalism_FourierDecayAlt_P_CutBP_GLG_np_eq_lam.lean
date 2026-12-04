-- Prove2me | solution 1 for Formalism.FourierDecayAlt.P.CutBP.GLG.np_eq_lam
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-12-04T15:04:54.003487+00:00
-- url     : https://prove2.me/submissions/97ca6a6f-357c-4778-9c60-0e7b15e9bdbf

import Definitions.hex_86.hex_74.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutGermLow
import Definitions.hex_c3.hex_2a.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_GermRateLowerBound
import Definitions.hex_6f.hex_1c.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_NormSumLeOfForm
import Definitions.hex_11.hex_93.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_PBGInt
import Definitions.hex_bd.hex_5d.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_PBGCongr
import Definitions.hex_80.hex_77.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_PBGSlice
import Definitions.hex_dc.hex_31.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutEX_UwTop
import Definitions.hex_61.hex_7c.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutLimE
import Definitions.hex_91.hex_f2.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutGermLowGermW
import Definitions.hex_f4.hex_c8.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutGermLowGerm
import Theorems.hex_d0.hex_8f.Thm_Formalism_FourierDecayAlt_P_CutBP_GLG_normC_pos
import Theorems.hex_28.hex_7e.Thm_Formalism_FourierDecayAlt_P_EtaleIntegralityFacts_DB_congr
import Theorems.hex_06.hex_28.Thm_Formalism_FourierDecayAlt_P_MAx1_D7_IsPoly_congr
import Theorems.hex_28.hex_d5.Thm_Formalism_FourierDecayAlt_P_Mx5_Lead_congr
import Theorems.hex_74.hex_d0.Thm_Formalism_FourierDecayAlt_P_Mx7_IsPoly_congr
import Theorems.hex_60.hex_0d.Thm_Formalism_FourierDecayAlt_P_Qx2_PolyAt_congr
import Theorems.hex_e6.hex_05.Thm_Formalism_FourierDecayAlt_P_Qx2_PolyFam_congr
import Theorems.hex_d9.hex_23.Thm_Formalism_FourierDecayAlt_P_Qx7_WD_congr
import Theorems.hex_f1.hex_ee.Thm_Formalism_FourierDecayAlt_P_TBBx5_normC_pos
import Theorems.hex_0b.hex_f6.Thm_Formalism_FourierDecayAlt_Q_QRR_lam


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P Formalism.FourierDecayAlt.P.CutBP
open Formalism.FourierDecayAlt Formalism.QuantumDeterminants Filter Topology MeasureTheory
open scoped ComplexConjugate InnerProductSpace
noncomputable section
open Classical
open Formalism.FourierDecayAlt.P.CutBP.GLG
variable {P : M.Par} {Wp Wq : Type} [NormedAddCommGroup Wp] [InnerProductSpace ℂ Wp] [NormedAddCommGroup Wq]
  [InnerProductSpace ℂ Wq] [FiniteDimensional ℂ Wp] [FiniteDimensional ℂ Wq]
namespace Formalism.FourierDecayAlt.P.CutBP.GLG
theorem _root_.solution (p : KB.Pl P Wp Wq) (nn : ℝ → ℝ) (hnn : ∀ y, 0 < nn y) (F : B.Mat P.k P.r → (Wq →L[ℂ] Wp))
    (i : ℕ) (w : List C.Letter) (a b : C.LPt) :
    TBB.NP p nn F i w a b = ((lam p nn w a * lam p nn w b : ℝ) : ℂ) * p.RR F i w a b := by
  unfold TBB.NP lam
  congr 2
  have hc := normC_pos nn hnn w
  rw [div_mul_div_comm, Real.mul_self_sqrt hc.le]
end Formalism.FourierDecayAlt.P.CutBP.GLG
