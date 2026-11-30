-- Prove2me | solution 1 for Formalism.FourierDecayAlt.P.S3dx6.adjoint_pi
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-29T13:37:29.092769+00:00
-- url     : https://prove2.me/submissions/55bc169d-4dca-4ef3-824c-70e0ac40aabf

import Definitions.hex_50.hex_cf.Def_Formalism_HermitianCurvature_BesselNonvanishingReduction
import Definitions.hex_88.hex_2e.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_OrbitalIntegralAeConvergenceContinuity
import Definitions.hex_21.hex_b3.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_ConjugationContinuousOnInvertible
import Definitions.hex_03.hex_28.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CompactGroupHaarExists
import Definitions.hex_d0.hex_47.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_OppositeWeylSubgroupClosed
import Definitions.hex_23.hex_8d.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_BesselDecayBounds_BesselUnitNorm_BesselNormSteps_BesselLine_ConvSig
import Definitions.hex_91.hex_b9.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_BesselDecayBounds_BesselUnitNorm_BesselNormSteps_BesselLine_ConvPsi
import Definitions.hex_2c.hex_ee.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_AdjointOfIso
import Theorems.hex_86.hex_f4.Thm_Formalism_FourierDecayAlt_P_S3dx6_unit_of_uh
import Theorems.hex_0d.hex_82.Thm_Formalism_FourierDecayAlt_P_S3dx6_adjoint_of_iso
import Theorems.hex_17.hex_d2.Thm_Formalism_QuantumDeterminants_WeylGroupFacts_uw_inv
import Theorems.hex_68.hex_1a.Thm_PI_WBL_Cv_uw_inv


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MeasureTheory Matrix
open scoped InnerProductSpace ENNReal
open Formalism Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P Formalism.FourierDecayAlt.P.S3dx6
open Formalism.QuantumDeterminants Formalism.FourierDecayAlt Formalism.FourierDecayAlt.ThreeDimData
variable {k r : ℕ}
namespace Formalism.FourierDecayAlt.P.S3dx6
theorem _root_.solution {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
    {z : Fin (2 * r + k + 1) → ℂ} {π : Mx k r → (E →L[ℂ] E)} (hrep : IsCRepOn (UWset k r z) π)
    (hun : ∀ h ∈ UWset k r z, ∀ v, ‖π h v‖ = ‖v‖) {h : Mx k r} (hh : h ∈ UWset k r z) :
    ContinuousLinearMap.adjoint (π h) = π h⁻¹ := by
  refine adjoint_of_iso _ _ ?_ (hun h hh)
  rw [← hrep.2 h hh _ (WeylGroupFacts.uw_inv hh), (unit_of_uh hh.1).1, hrep.1]
end Formalism.FourierDecayAlt.P.S3dx6
