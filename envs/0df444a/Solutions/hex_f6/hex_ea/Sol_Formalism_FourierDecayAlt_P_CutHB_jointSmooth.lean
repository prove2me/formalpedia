-- Prove2me | solution 1 for Formalism.FourierDecayAlt.P.CutHB.jointSmooth
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-12-04T01:05:18.057205+00:00
-- url     : https://prove2.me/submissions/cc35ec78-0482-4485-b64a-f6bacd122aa3

import Definitions.hex_bf.hex_3d.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_IsOpenDomP
import Definitions.hex_ce.hex_8c.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_UpperMinorOfLevelPoint
import Definitions.hex_1e.hex_4f.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_OrbitalIntegralIdentities
import Definitions.hex_e3.hex_c9.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutHB2
import Theorems.hex_14.hex_fc.Thm_Formalism_FourierDecayAlt_P_BetaSesquilinearity_Pr_mono
import Theorems.hex_fa.hex_fd.Thm_Formalism_FourierDecayAlt_P_EtaleIntegralityFacts_DB_comp
import Theorems.hex_28.hex_7e.Thm_Formalism_FourierDecayAlt_P_EtaleIntegralityFacts_DB_congr
import Theorems.hex_24.hex_93.Thm_Formalism_FourierDecayAlt_P_EtaleIntegralityFacts_DB_mono
import Theorems.hex_a2.hex_f2.Thm_Formalism_FourierDecayAlt_P_JFxE_Rep_mono
import Theorems.hex_07.hex_d2.Thm_Formalism_FourierDecayAlt_P_LevelPointCoordinates_x0_GV
import Theorems.hex_06.hex_28.Thm_Formalism_FourierDecayAlt_P_MAx1_D7_IsPoly_congr
import Theorems.hex_4c.hex_b4.Thm_Formalism_FourierDecayAlt_P_MAx2_R2_Bd_mono
import Theorems.hex_ae.hex_fc.Thm_Formalism_FourierDecayAlt_P_MAx2_R2_Cl_mono
import Theorems.hex_a2.hex_8f.Thm_Formalism_FourierDecayAlt_P_Mx3_mono
import Theorems.hex_c1.hex_4c.Thm_Formalism_FourierDecayAlt_P_Mx4_mono
import Theorems.hex_28.hex_d5.Thm_Formalism_FourierDecayAlt_P_Mx5_Lead_congr
import Theorems.hex_74.hex_d0.Thm_Formalism_FourierDecayAlt_P_Mx7_IsPoly_congr
import Theorems.hex_9e.hex_93.Thm_Formalism_FourierDecayAlt_P_NFx1_TC_CD_comp
import Theorems.hex_e4.hex_16.Thm_Formalism_FourierDecayAlt_P_OrbitalIntegralReduction_Bd_mono
import Theorems.hex_2f.hex_dc.Thm_Formalism_FourierDecayAlt_P_OrbitalIntegralReduction_Sm_mono
import Theorems.hex_93.hex_38.Thm_Formalism_FourierDecayAlt_P_Qx2_Good_comp
import Theorems.hex_60.hex_0d.Thm_Formalism_FourierDecayAlt_P_Qx2_PolyAt_congr
import Theorems.hex_08.hex_46.Thm_Formalism_FourierDecayAlt_P_Qx2_PolyFam_at
import Theorems.hex_e6.hex_05.Thm_Formalism_FourierDecayAlt_P_Qx2_PolyFam_congr
import Theorems.hex_58.hex_ec.Thm_Formalism_FourierDecayAlt_P_Qx6_HatData_Good_comp
import Theorems.hex_8c.hex_3d.Thm_Formalism_FourierDecayAlt_P_Qx7_AllP_mono
import Theorems.hex_d9.hex_23.Thm_Formalism_FourierDecayAlt_P_Qx7_WD_congr
import Theorems.hex_85.hex_8b.Thm_Formalism_FourierDecayAlt_P_StationaryPhaseModel_Sym_mono
import Theorems.hex_e7.hex_66.Thm_Formalism_FourierDecayAlt_P_Ux5_EB_mono
import Theorems.hex_83.hex_9e.Thm_Formalism_FourierDecayAlt_P_WeakDominationMajorants_NInt_base
import Theorems.hex_69.hex_02.Thm_PI_UnitaryGroupMassFormula_UsCompose_Bd_mono


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix MeasureTheory
open scoped ContDiff
noncomputable section
open Formalism Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P Formalism.FourierDecayAlt.P.CutHB
open Formalism.REAL Formalism.QuantumDeterminants Formalism.FourierDecayAlt Formalism.FourierDecayAlt.Q Formalism.FourierDecayAlt.P.LevelPointCoordinates Formalism.FourierDecayAlt.P.PBQ
attribute [local instance] Matrix.normedAddCommGroup Matrix.normedSpace
variable {Wp Wq : Type} [NormedAddCommGroup Wp] [InnerProductSpace ℂ Wp] [NormedAddCommGroup Wq]
  [InnerProductSpace ℂ Wq] [FiniteDimensional ℂ Wp] [FiniteDimensional ℂ Wq]
namespace Formalism.FourierDecayAlt.P.CutHB
theorem _root_.solution (hW : WordSmooth) (hP : Pts) (hC : CurveSmooth) {P : M.Par} (p : KB.Pl P Wp Wq) (F)
    (j : ℕ) (hj : j + 1 ≤ P.r) (w : List C.Letter) (h : C.LPt) (hh : D.IsLocPt h j)
    (γ : B.Mat P.k (P.r - (j + 1))) (hF : KB.CptCoef p.T.base F) (hw : KB.CutWord P p.l0 w)
    (hγ : γ ∈ B.GV P.k (P.r - (j + 1)))
    (hΩ : γ ∈ Q.OmPlus P.k (P.r - (j + 1)) (p.T.bs (j + 1)).z (p.T.bs (j + 1)).z') (e : Wd.Ix (Fin w.length)) :
    ContDiffOn ℝ ∞ (fun q : XH h × ℂ => phf p F j hj w h hh.2 γ q.1 e q.2) (Set.univ ×ˢ {τ | τ ≠ 0}) := by
  have hcur := hC P.k P.r j hj h hh γ
  have hsm := hW Wp Wq P p F j hj w hF hw e
  have hGl : ∀ y : XH h × ℂ, y.2 ≠ 0 →
      x0 P.k P.r j hj (zxH h j hh.2 y.1) y.2 γ ∈ Q.Glev P.k P.r 0 ∩ domP P.k P.r j p.T.base.z p.T.base.z' := by
    intro y hy
    obtain ⟨hdet, hdom⟩ := hP Wp Wq P p j hj h hh γ hγ hΩ y.1
    exact ⟨⟨LevelPointCoordinates.x0_GV hj hdet hy hγ, fun a ha => absurd ha (Nat.not_lt_zero _)⟩, hdom y.2 hy⟩
  refine contDiffOn_of_locally_contDiffOn fun q hq => ?_
  obtain ⟨U, G, hU, hqU, hGs, hGe⟩ := hsm _ (hGl q hq.2)
  obtain ⟨V, hV, hVeq⟩ := (continuousOn_iff'.1 hcur.continuousOn) U hU
  have hqV : q ∈ V ∩ (Set.univ ×ˢ {τ : ℂ | τ ≠ 0}) := by
    rw [← hVeq]
    exact ⟨hqU, hq⟩
  have hmap : Set.MapsTo (fun y : XH h × ℂ => x0 P.k P.r j hj (zxH h j hh.2 y.1) y.2 γ)
      ((Set.univ ×ˢ {τ : ℂ | τ ≠ 0}) ∩ V) U := by
    intro y hy
    have hy' : y ∈ V ∩ (Set.univ ×ˢ {τ : ℂ | τ ≠ 0}) := ⟨hy.2, hy.1⟩
    rw [← hVeq] at hy'
    exact hy'.1
  refine ⟨V, hV, hqV.1, ?_⟩
  refine (hGs.comp (hcur.mono Set.inter_subset_left) hmap).congr fun y hy => ?_
  exact hGe _ (hmap hy) (hGl y hy.1.2).1
end Formalism.FourierDecayAlt.P.CutHB
