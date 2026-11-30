-- Prove2me | solution 1 for UpperTheory.V.Pr.T.completeDVRExt
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-28T00:29:04.755838+00:00
-- url     : https://prove2.me/submissions/452ec815-b3ac-4bdf-b902-04197c0a95d8

import Mathlib
import Definitions.hex_77.hex_a7.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_IsDiscreteValuationRingIntegralClosure
import Definitions.hex_68.hex_e7.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_CurveDVRSpecialization_SelfTwistEigenvalues_CompleteDVRExt
import Theorems.hex_5c.hex_05.Thm_GlobalTheory_FormalIsogeny_finite_integralClosure
import Theorems.hex_ac.hex_28.Thm_GlobalTheory_FormalIsogeny_isDiscreteValuationRing_integralClosure


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Polynomial Matrix
namespace UpperTheory.V.Pr.T
theorem _root_.solution :
    ∀ {A K L : Type} [CommRing A] [IsDomain A] [IsDiscreteValuationRing A]
      [IsAdicComplete (IsLocalRing.maximalIdeal A) A] [Field K] [Algebra A K] [IsFractionRing A K] [Field L]
      [Algebra K L] [Algebra A L] [IsScalarTower A K L] [FiniteDimensional K L],
      Module.Finite A (integralClosure A L) ∧ IsDiscreteValuationRing (integralClosure A L) := by
  intro A K L _ _ _ _ _ _ _ _ _ _ _ _
  exact ⟨GlobalTheory.FormalIsogeny.finite_integralClosure A K L,
    GlobalTheory.FormalIsogeny.isDiscreteValuationRing_integralClosure A K L⟩
end UpperTheory.V.Pr.T
