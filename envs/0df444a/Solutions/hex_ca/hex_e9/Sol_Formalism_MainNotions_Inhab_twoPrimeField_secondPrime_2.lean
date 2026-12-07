-- Prove2me | solution 2 for Formalism.MainNotions.Inhab.twoPrimeField_secondPrime
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T10:38:40.462922+00:00
-- url     : https://prove2.me/submissions/b30f6ee5-ee20-4c7e-8b45-494bdb0249ed

import Definitions.hex_8a.hex_95.Def_Formalism_SharpRestriction_InertJacobiLevels_TwoPrimeFieldMemLevelOfCoprime
import Definitions.hex_4a.hex_7e.Def_Formalism_SharpRestriction_InertJacobiLevels_TwoPrimeFieldSatisfiesConditions
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.Inhab
open Formalism.BasicNotions Formalism.BasicNotions.Examples₂ Formalism.FrobeniusOrbits Formalism.TwoAdicCyclotomicDecomposition NumberField IsDedekindDomain
open scoped Pointwise
variable {R : Ranks} {x eps Cp CT : ℝ} (B : Base R x eps Cp CT)
variable (u0 u0' : R.A) (ex ex' : Finset ℕ)
theorem solution : (host2 B u0 ex).pde' = B.pde' := by 
  first | rfl | exact Iff.rfl | (ext; rfl) | simp
