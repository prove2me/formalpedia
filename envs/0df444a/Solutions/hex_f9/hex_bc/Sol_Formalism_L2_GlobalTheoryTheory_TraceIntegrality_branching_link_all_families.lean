-- Prove2me | solution 1 for Formalism.L2.GlobalTheoryTheory.TraceIntegrality.branching_link_all_families
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-05T15:33:35.926255+00:00
-- url     : https://prove2.me/submissions/8cb5e913-e3dc-439d-ad7f-95b3a7310703

import Definitions.hex_d7.hex_0e.Def_Formalism_LocalToGlobal_GlobalTheory_GL4_MapIntRatComplex
import Definitions.hex_c8.hex_d0.Def_Formalism_LocalToGlobal_GlobalTheory_GL4_BranchingIntegralNormalised
import Theorems.hex_42.hex_9f.Thm_Formalism_L2_GlobalTheoryTheory_TraceIntegrality_adjoint_integrality
import Theorems.hex_ef.hex_b3.Thm_Formalism_L2_GlobalTheoryTheory_TraceIntegrality_branching_integral_shift
import Theorems.hex_18.hex_18.Thm_Formalism_L2_GlobalTheoryTheory_TraceIntegrality_branching_link_family
import Theorems.hex_d8.hex_c0.Thm_Formalism_L2_GlobalTheoryTheory_TraceIntegrality_branching_normalised_of_adjoint
import Theorems.hex_26.hex_9a.Thm_Formalism_L2_GlobalTheoryTheory_TraceIntegrality_interlace_shift
import Theorems.hex_a7.hex_70.Thm_Formalism_L2_GlobalTheoryTheory_TraceIntegrality_shiftW_w
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
set_option autoImplicit false

section
noncomputable section
namespace Formalism.L2.GlobalTheoryTheory.TraceIntegrality
open Formalism.BasicNotions Formalism.MainNotions.flipTwoThree
theorem shiftW_shiftW_neg {N : ℕ} (lam : DomWeight N) (c : ℤ) : shiftW (shiftW lam (-c)) c = lam := by
  cases lam with
  | mk w anti =>
    simp only [shiftW, DomWeight.mk.injEq]
    funext i
    ring
end Formalism.L2.GlobalTheoryTheory.TraceIntegrality
end
end
section
noncomputable section
namespace Formalism.L2.GlobalTheoryTheory.TraceIntegrality
open Formalism.BasicNotions Formalism.MainNotions.flipTwoThree
theorem branching_integral_of_normalised (h : BranchingIntegralNormalised) : BranchingIntegral := by
  intro n lt sg hI T hT G hG
  have e1 := shiftW_shiftW_neg lt (lt.w (Fin.last n))
  have e2 := shiftW_shiftW_neg sg (lt.w (Fin.last n))
  have h0 := h n (shiftW lt (-lt.w (Fin.last n))) (shiftW sg (-lt.w (Fin.last n)))
    (by simp only [shiftW_w]; ring) (interlace_shift lt sg _ hI) T hT G hG
  have h1 := branching_integral_shift _ _ (lt.w (Fin.last n)) T hT G hG h0
  rwa [e1, e2] at h1
end Formalism.L2.GlobalTheoryTheory.TraceIntegrality
end
end
section
noncomputable section
namespace Formalism.L2.GlobalTheoryTheory.TraceIntegrality
open Formalism.BasicNotions Formalism.MainNotions.flipTwoThree
theorem branching_link_family_normalised (h : BranchingIntegralNormalised) : Link3F := branching_link_family (branching_integral_of_normalised h)
end Formalism.L2.GlobalTheoryTheory.TraceIntegrality
end
end
section
noncomputable section
namespace Formalism.L2.GlobalTheoryTheory.TraceIntegrality
open MvPolynomial Formalism.BasicNotions Formalism.GradedWeylDivisibility Formalism.MainNotions.flipTwoThree
open Formalism.REAL (fockF)
theorem branching_family_of_adjoint (h : AdjointIntegrality) : Link3F := branching_link_family_normalised (branching_normalised_of_adjoint h)
end Formalism.L2.GlobalTheoryTheory.TraceIntegrality
end
end
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.L2 Formalism.L2.GlobalTheoryTheory Formalism.L2.GlobalTheoryTheory.TraceIntegrality
open MvPolynomial Formalism.BasicNotions Formalism.GradedWeylDivisibility Formalism.MainNotions.flipTwoThree
open Formalism.REAL (fockF)
theorem solution : Link3F := by
  exact branching_family_of_adjoint adjoint_integrality
