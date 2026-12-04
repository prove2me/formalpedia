-- Prove2me | solution 1 for Formalism.FourierDecayAlt.P.VandermondePolynomialIntegral.fub
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-04T01:05:57.269197+00:00
-- url     : https://prove2.me/submissions/7c91fb22-b936-4922-af06-8d21f2d616c9

import Definitions.hex_76.hex_cf.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_TopFirstOfParts
import Definitions.hex_d8.hex_5b.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_Imports
import Definitions.hex_94.hex_fe.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_OrbSplitPt
import Theorems.hex_ae.hex_63.Thm_Formalism_FourierDecayAlt_P_VandermondePolynomialIntegral_orb_split_pt
import Theorems.hex_d7.hex_3a.Thm_Formalism_FourierDecayAlt_P_AdicNeighbourhood_Near_prod
import Theorems.hex_2f.hex_c3.Thm_Formalism_FourierDecayAlt_P_B2x3_haarW
import Theorems.hex_ae.hex_c5.Thm_Formalism_FourierDecayAlt_P_B5_haar_sigmaFinite
import Theorems.hex_ea.hex_ee.Thm_Formalism_FourierDecayAlt_P_B6_haar_sigmaFinite
import Theorems.hex_fa.hex_fd.Thm_Formalism_FourierDecayAlt_P_EtaleIntegralityFacts_DB_comp
import Theorems.hex_28.hex_7e.Thm_Formalism_FourierDecayAlt_P_EtaleIntegralityFacts_DB_congr
import Theorems.hex_89.hex_4b.Thm_Formalism_FourierDecayAlt_P_InverseBoundedFixedPoint_LW_prod
import Theorems.hex_06.hex_28.Thm_Formalism_FourierDecayAlt_P_MAx1_D7_IsPoly_congr
import Theorems.hex_29.hex_cc.Thm_Formalism_FourierDecayAlt_P_MAx1_WeylSymmetry_Ent_prod
import Theorems.hex_28.hex_d5.Thm_Formalism_FourierDecayAlt_P_Mx5_Lead_congr
import Theorems.hex_a2.hex_3d.Thm_Formalism_FourierDecayAlt_P_Mx6_PC_IsPolyS_prod
import Theorems.hex_74.hex_d0.Thm_Formalism_FourierDecayAlt_P_Mx7_IsPoly_congr
import Theorems.hex_9a.hex_b7.Thm_Formalism_FourierDecayAlt_P_Mx8_Ent_prod
import Theorems.hex_9e.hex_93.Thm_Formalism_FourierDecayAlt_P_NFx1_TC_CD_comp
import Theorems.hex_67.hex_9e.Thm_Formalism_FourierDecayAlt_P_NFx4_NO_B6
import Theorems.hex_9a.hex_ff.Thm_Formalism_FourierDecayAlt_P_OrbitalIntegralReduction_Bd_prod
import Theorems.hex_93.hex_38.Thm_Formalism_FourierDecayAlt_P_Qx2_Good_comp
import Theorems.hex_60.hex_0d.Thm_Formalism_FourierDecayAlt_P_Qx2_PolyAt_congr
import Theorems.hex_e6.hex_05.Thm_Formalism_FourierDecayAlt_P_Qx2_PolyFam_congr
import Theorems.hex_58.hex_ec.Thm_Formalism_FourierDecayAlt_P_Qx6_HatData_Good_comp
import Theorems.hex_d9.hex_23.Thm_Formalism_FourierDecayAlt_P_Qx7_WD_congr
import Theorems.hex_b3.hex_dc.Thm_Formalism_FourierDecayAlt_P_RankOneEmbeddings_R1_haar_sigmaFinite


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix MeasureTheory Filter Topology
open scoped ContDiff ComplexConjugate ENNReal
noncomputable section
open Formalism Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P Formalism.FourierDecayAlt.P.VandermondePolynomialIntegral
open Formalism.FourierDecayAlt Formalism.REAL Formalism.QuantumDeterminants
variable {k r : ℕ} {Wp Wq : Type} [NormedAddCommGroup Wp] [InnerProductSpace ℂ Wp] [NormedAddCommGroup Wq]
  [InnerProductSpace ℂ Wq]
namespace Formalism.FourierDecayAlt.P.VandermondePolynomialIntegral
theorem _root_.solution [FiniteDimensional ℂ Wp] [FiniteDimensional ℂ Wq] (Bs : B.RealPlaceData k r Wp Wq) (γ : B.Mat k r)
    (θ : B.SS k r → ℝ) (hθ : ∀ p : B.SS k r, θ p = θ (p.1, 0)) (F : B.Mat k r → (Wq →L[ℂ] Wp))
    (hI : Integrable (fun p => θ p • D.orbIntegrand Bs γ F p) Bs.μSS)
    (hR : ∀ᵐ x ∂(Bs.μW.prod Bs.μN),
      Integrable (rint Bs F ((Matrix.of x.1)⁻¹ * (Matrix.of x.2)⁻¹ * γ)) (Bs.μW'.prod Bs.μN)) :
    Integrable (lint Bs γ (fun x => θ (x, 0)) F) (Bs.μW.prod Bs.μN) ∧
      ∫ p, θ p • D.orbIntegrand Bs γ F p ∂Bs.μSS = ∫ x, lint Bs γ (fun x => θ (x, 0)) F x ∂(Bs.μW.prod Bs.μN) := by
  haveI := Formalism.FourierDecayAlt.P.B6.haar_sigmaFinite Bs.haarW
  haveI := Formalism.FourierDecayAlt.P.B6.haar_sigmaFinite Bs.haarN
  haveI := Formalism.FourierDecayAlt.P.B6.haar_sigmaFinite Bs.haarW'
  have hI' : Integrable (fun p => θ p • D.orbIntegrand Bs γ F p) ((Bs.μW.prod Bs.μN).prod (Bs.μW'.prod Bs.μN)) := hI
  have hinner : ∀ᵐ x ∂(Bs.μW.prod Bs.μN),
      ∫ y, θ (x, y) • D.orbIntegrand Bs γ F (x, y) ∂(Bs.μW'.prod Bs.μN) = lint Bs γ (fun x => θ (x, 0)) F x := by
    filter_upwards [hR] with x hx
    simp_rw [orb_split_pt Bs γ θ F x]
    rw [show (fun y => (((θ (x, y) : ℝ) : ℂ) * psi k r Bs.z cStd (Matrix.of x.2)) •
        (Bs.π (Matrix.of x.1)).comp (rint Bs F ((Matrix.of x.1)⁻¹ * (Matrix.of x.2)⁻¹ * γ) y)) =
        fun y => (((θ (x, 0) : ℝ) : ℂ) * psi k r Bs.z cStd (Matrix.of x.2)) •
          (ContinuousLinearMap.compL ℂ Wq Wp Wp (Bs.π (Matrix.of x.1)))
            (rint Bs F ((Matrix.of x.1)⁻¹ * (Matrix.of x.2)⁻¹ * γ) y) by
      funext y; rw [hθ (x, y)]; rfl]
    rw [integral_smul, ContinuousLinearMap.integral_comp_comm _ hx]
    rfl
  have hint := hI'.integral_prod_left
  refine ⟨hint.congr hinner, ?_⟩
  rw [show Bs.μSS = (Bs.μW.prod Bs.μN).prod (Bs.μW'.prod Bs.μN) from rfl, integral_prod _ hI']
  exact integral_congr_ae hinner
end Formalism.FourierDecayAlt.P.VandermondePolynomialIntegral
