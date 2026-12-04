-- Prove2me | solution 1 for Formalism.L2.SG.Pf.Carrier.JointPinNorm.orbIntegrand_eq
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-04T06:52:22.923096+00:00
-- url     : https://prove2.me/submissions/a65ca4b0-b55e-4f53-8e38-24894ae95235

import Mathlib
import Definitions.hex_a4.hex_31.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_FlagStabilizerTensors_RootLatticeThresholds_CarrierJointPin
import Definitions.hex_6a.hex_91.Def_Formalism_HermitianCurvature_HeisenbergConjugationMeasurePreserving
import Definitions.hex_1e.hex_4f.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_OrbitalIntegralIdentities
import Definitions.hex_e8.hex_82.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_FlagStabilizerTensors_RootLatticeThresholds_CarrierJointPinNorm
import Theorems.hex_6c.hex_b8.Thm_Formalism_L2_SG_Pf_Carrier_JointPinNorm_star_psi
import Theorems.hex_be.hex_f8.Thm_Formalism_FourierDecayAlt_P_CapelliAbstractCharacter_star
import Theorems.hex_5b.hex_88.Thm_Formalism_FourierDecayAlt_P_DeterminantVectorSums_star
import Theorems.hex_fa.hex_fd.Thm_Formalism_FourierDecayAlt_P_EtaleIntegralityFacts_DB_comp
import Theorems.hex_99.hex_d3.Thm_Formalism_FourierDecayAlt_P_LEx1_L2
import Theorems.hex_45.hex_b3.Thm_Formalism_FourierDecayAlt_P_LEx2_L2
import Theorems.hex_9e.hex_93.Thm_Formalism_FourierDecayAlt_P_NFx1_TC_CD_comp
import Theorems.hex_f0.hex_27.Thm_Formalism_FourierDecayAlt_P_OrbitalIntegralIdentities_xiTau_eq
import Theorems.hex_93.hex_38.Thm_Formalism_FourierDecayAlt_P_Qx2_Good_comp
import Theorems.hex_58.hex_ec.Thm_Formalism_FourierDecayAlt_P_Qx6_HatData_Good_comp


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MeasureTheory NumberField Formalism.BasicNotions Formalism.MainNotions.S
open scoped ENNReal
open Formalism Formalism.L2 Formalism.L2.SG Formalism.L2.SG.Pf Formalism.L2.SG.Pf.Carrier Formalism.L2.SG.Pf.Carrier.JointPinNorm
open Formalism.L2.SG.RealObj Formalism.L2.SG.RealObj.EnergyCut Formalism.L2.SG.Pf.Carrier Formalism.L2.SG.Pf.Carrier.JointPf
  Formalism.L2.SG.Pf.Carrier.JointQuot Formalism.L2.SG.Pf.Carrier.EnergyFinal Formalism.L2.SG.Pf.Carrier.EnergyPlace
  Formalism.L2.SG.Pf.Carrier.JointPin
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open Formalism.REAL Formalism.QuantumDeterminants Formalism.FourierDecayAlt.B
variable {k r : ℕ} {Wp Wq : Type} [NormedAddCommGroup Wp] [InnerProductSpace ℂ Wp]
  [NormedAddCommGroup Wq] [InnerProductSpace ℂ Wq]
namespace Formalism.L2.SG.Pf.Carrier.JointPinNorm
theorem _root_.solution [FiniteDimensional ℂ Wq] (D : RealPlaceData k r Wp Wq) (γ : Mat k r) (F : Mat k r → (Wq →L[ℂ] Wp)) (p : SS k r) :
    Formalism.FourierDecayAlt.D.orbIntegrand D γ F p =
      (psi k r D.z cStd (Matrix.of p.1.2) * star (psi k r D.z' cStd (Matrix.of p.2.2))) •
        ((D.π (Matrix.of p.1.1)).comp
          ((F ((Matrix.of p.1.1)⁻¹ * (Matrix.of p.1.2)⁻¹ * γ * Matrix.of p.2.2 * Matrix.of p.2.1)).comp
            (D.π' (Matrix.of p.2.1)⁻¹))) := by
  unfold Formalism.FourierDecayAlt.D.orbIntegrand
  rw [Formalism.FourierDecayAlt.P.OrbitalIntegralIdentities.xiTau_eq, star_psi]
  rfl
end Formalism.L2.SG.Pf.Carrier.JointPinNorm
