-- Prove2me | solution 1 for Formalism.FourierDecayAlt.P.VandermondePolynomialIntegral.ae_left
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-04T01:01:11.786668+00:00
-- url     : https://prove2.me/submissions/343845ec-0daf-45b0-a8ac-c23fd05b6d64

import Definitions.hex_03.hex_3a.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_SmoothOnHOfLoc
import Definitions.hex_fe.hex_5c.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_PolyTopOf
import Theorems.hex_d7.hex_3a.Thm_Formalism_FourierDecayAlt_P_AdicNeighbourhood_Near_prod
import Theorems.hex_2f.hex_c3.Thm_Formalism_FourierDecayAlt_P_B2x3_haarW
import Theorems.hex_82.hex_cb.Thm_Formalism_FourierDecayAlt_P_B5_haar_ae
import Theorems.hex_ae.hex_c5.Thm_Formalism_FourierDecayAlt_P_B5_haar_sigmaFinite
import Theorems.hex_de.hex_9e.Thm_Formalism_FourierDecayAlt_P_B6_haar_ae
import Theorems.hex_ea.hex_ee.Thm_Formalism_FourierDecayAlt_P_B6_haar_sigmaFinite
import Theorems.hex_89.hex_4b.Thm_Formalism_FourierDecayAlt_P_InverseBoundedFixedPoint_LW_prod
import Theorems.hex_03.hex_0b.Thm_Formalism_FourierDecayAlt_P_LongWeylElement_haar_ae
import Theorems.hex_29.hex_cc.Thm_Formalism_FourierDecayAlt_P_MAx1_WeylSymmetry_Ent_prod
import Theorems.hex_a2.hex_3d.Thm_Formalism_FourierDecayAlt_P_Mx6_PC_IsPolyS_prod
import Theorems.hex_9a.hex_b7.Thm_Formalism_FourierDecayAlt_P_Mx8_Ent_prod
import Theorems.hex_67.hex_9e.Thm_Formalism_FourierDecayAlt_P_NFx4_NO_B6
import Theorems.hex_9a.hex_ff.Thm_Formalism_FourierDecayAlt_P_OrbitalIntegralReduction_Bd_prod
import Theorems.hex_b3.hex_dc.Thm_Formalism_FourierDecayAlt_P_RankOneEmbeddings_R1_haar_sigmaFinite


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix MeasureTheory
noncomputable section
open Formalism Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P Formalism.FourierDecayAlt.P.VandermondePolynomialIntegral
open Formalism.FourierDecayAlt Formalism.REAL Formalism.QuantumDeterminants
attribute [local instance] Matrix.normedAddCommGroup Matrix.normedSpace
namespace Formalism.FourierDecayAlt.P.VandermondePolynomialIntegral
theorem _root_.solution {k r : ℕ} {Wp Wq : Type} [NormedAddCommGroup Wp] [InnerProductSpace ℂ Wp] [NormedAddCommGroup Wq]
    [InnerProductSpace ℂ Wq] (Bs : B.RealPlaceData k r Wp Wq) :
    ∀ᵐ x ∂(Bs.μW.prod Bs.μN), (Matrix.of x.1 : B.Mat k r) ∈ UWset k r Bs.z ∧
      (Matrix.of x.2 : B.Mat k r) ∈ Formalism.QuantumDeterminants.Nset k r := by
  have := Formalism.FourierDecayAlt.P.B6.haar_sigmaFinite Bs.haarN
  have a1 : ∀ᵐ x ∂(Bs.μW.prod Bs.μN), (Matrix.of x.1 : B.Mat k r) ∈ UWset k r Bs.z :=
    Measure.quasiMeasurePreserving_fst.ae (Formalism.FourierDecayAlt.P.B6.haar_ae Bs.haarW)
  have a2 : ∀ᵐ x ∂(Bs.μW.prod Bs.μN), (Matrix.of x.2 : B.Mat k r) ∈ Formalism.QuantumDeterminants.Nset k r :=
    Measure.quasiMeasurePreserving_snd.ae (Formalism.FourierDecayAlt.P.B6.haar_ae Bs.haarN)
  filter_upwards [a1, a2] with x h1 h2 using ⟨h1, h2⟩
end Formalism.FourierDecayAlt.P.VandermondePolynomialIntegral
