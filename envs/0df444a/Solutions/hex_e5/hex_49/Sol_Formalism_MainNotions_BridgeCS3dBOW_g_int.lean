-- Prove2me | solution 1 for Formalism.MainNotions.BridgeCS3dBOW.g_int
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-03T20:06:38.574412+00:00
-- url     : https://prove2.me/submissions/1a2f7c6e-45a4-4eb8-95c2-5dc5118b0d37

import Definitions.hex_cc.hex_64.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_FlagStabilizerTensors_LocWSOf
import Definitions.hex_04.hex_c4.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_FlagStabilizerTensors_RootLatticeThresholds_DoubleCosetBesselBoundOfBesselUniq
import Definitions.hex_3c.hex_52.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_BesselNonvanishingFromL2
import Definitions.hex_6f.hex_a7.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_FlagStabilizerTensors_RootLatticeThresholds_BesselOfWPf
import Theorems.hex_ac.hex_68.Thm_Formalism_GradedWeylDivisibility_CoeffHom_prod
import Theorems.hex_7b.hex_29.Thm_Formalism_MainNotions_InterlacingSignCuts_PSDK_prod
import Theorems.hex_20.hex_5b.Thm_Formalism_MainNotions_LevelRaisingOperators_LogD_prod
import Theorems.hex_61.hex_46.Thm_Formalism_NormUnitaryCountingLemmas_ShearCoefficients_CoeffHom_prod


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory Matrix
open scoped InnerProductSpace ENNReal ComplexConjugate
noncomputable section
set_option maxHeartbeats 1600000
open Formalism Formalism.MainNotions Formalism.MainNotions.BridgeCS3dBOW
open Formalism.FourierDecayAlt.ThreeDimData Formalism.FourierDecayAlt.P Formalism.FourierDecayAlt.P.MatrixMultiplicationContinuity
variable {k r : ℕ} {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  {Wp : Type} [NormedAddCommGroup Wp] [InnerProductSpace ℂ Wp] [CompleteSpace Wp]
namespace Formalism.MainNotions.BridgeCS3dBOW
theorem _root_.solution {σ : Mx k r → (H →L[ℂ] H)} {z : Fin (2 * r + k + 1) → ℂ} {c : ℂ} {π : Mx k r → (Wp →L[ℂ] Wp)}
    {μW μN : Measure (Formalism.QuantumDeterminants.Mt k r)} {l : H → Wp} {u' v' : H}
    (hI : Integrable (beInt z c π σ u' v') (μW.prod μN))
    (hE : ∫ p, beInt z c π σ u' v' p ∂(μW.prod μN) = (innerSL ℂ (l v')).smulRight (l u')) (η w : Wp) :
    Integrable (fun p => ⟪w, beInt z c π σ u' v' p η⟫_ℂ) (μW.prod μN) ∧
      ∫ p, ⟪w, beInt z c π σ u' v' p η⟫_ℂ ∂(μW.prod μN) = ⟪l v', η⟫_ℂ * ⟪w, l u'⟫_ℂ := by
  have hf : Integrable (fun p => beInt z c π σ u' v' p η) (μW.prod μN) :=
    (ContinuousLinearMap.apply ℂ Wp η).integrable_comp hI
  refine ⟨(innerSL ℂ w).integrable_comp hf, ?_⟩
  rw [integral_inner hf w, ← ContinuousLinearMap.integral_apply hI η, hE, ContinuousLinearMap.smulRight_apply,
    inner_smul_right]
  rfl
end Formalism.MainNotions.BridgeCS3dBOW
