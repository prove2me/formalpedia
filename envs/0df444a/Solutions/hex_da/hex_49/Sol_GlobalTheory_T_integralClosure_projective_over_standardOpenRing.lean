-- Prove2me | solution 1 for GlobalTheory.T.integralClosure_projective_over_standardOpenRing
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-29T22:03:37.174739+00:00
-- url     : https://prove2.me/submissions/465bb728-1201-4f9b-8e7d-ca90cb29c74f

import Mathlib
import Definitions.hex_b1.hex_b4.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IntegralClosureProjectiveOverStandardOpenRing
import Mathlib
import Definitions.hex_81.hex_bc.Def_Development_AbelianVarietyTheory_Definitions_Divisors_DlogRatioVolumeFormNeZero
import Definitions.hex_f6.hex_fa.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IntegralClosureProjectiveOverStandardOpenRingStatement
import Theorems.hex_98.hex_67.Thm_GlobalTheory_integralClosure_projective_rA


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory.PD GlobalTheory.CechDR KaehlerDifferential
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : ∀ (k : Type) [Field k] [CharZero k] (F K : Type) [Field F] [Field K] [Algebra k F] [Algebra k K] [Algebra F K] [IsScalarTower k F K] (d : ℕ) (x : Fin (d + 1) → F), IsFinCover k K x → ∀ i, Module.Projective (rA k x {i}) (integralClosure (rA k x {i}) K) := by
  first | (exact @GlobalTheory.integralClosure_projective_rA) | (exact GlobalTheory.integralClosure_projective_rA) | (intros; apply GlobalTheory.integralClosure_projective_rA  <;> assumption)
end _root_.GlobalTheory.T
