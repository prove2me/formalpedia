-- Prove2me | solution 2 for Formalism.GradedWeylDivisibility.lgraded_rowGen_C
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T17:09:16.967789+00:00
-- url     : https://prove2.me/submissions/90617d78-108b-451a-a7fb-cd1ef00c2d77

import Definitions.hex_af.hex_81.Def_Formalism_GradedWeylDivisibility_StatementB
import Definitions.hex_67.hex_1a.Def_Formalism_GradedWeylDivisibility_FockSpaceTableaux_LRowdivLemmas
import Definitions.hex_b1.hex_61.Def_Formalism_GradedWeylDivisibility_FockSpaceTableaux_LGradedLemmas
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MvPolynomial
noncomputable section
open Formalism Formalism.GradedWeylDivisibility
theorem solution {r n : ℕ} (a : Fin r) (c : ℚ) :
    rowGen ℚ a a (C c : MvPolynomial (Fin r × Fin n) ℚ) = Polynomial.C (C c) := by 
  first | rfl | exact Iff.rfl | (ext; rfl) | simp
