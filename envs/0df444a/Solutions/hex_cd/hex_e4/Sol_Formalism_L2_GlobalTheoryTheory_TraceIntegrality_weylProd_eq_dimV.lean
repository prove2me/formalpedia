-- Prove2me | solution 1 for Formalism.L2.GlobalTheoryTheory.TraceIntegrality.weylProd_eq_dimV
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-28T19:42:06.275168+00:00
-- url     : https://prove2.me/submissions/d98759d0-2d26-4ec4-8a43-cdd05507b3be

import Definitions.hex_d0.hex_cc.Def_Formalism_LocalToGlobal_GlobalTheory_GL4_FockSelfImEqZero
import Definitions.hex_e0.hex_49.Def_Formalism_LocalToGlobal_GlobalTheory_GL4_BranchingNormalisedOfAdjoint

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
namespace Formalism.L2.GlobalTheoryTheory.TraceIntegrality
theorem _root_.solution {N : ℕ} (nu : Fin (N + 1) → ℤ) : Formalism.BranchingDeterminantCap.weylProd nu = dimV nu := by
  unfold Formalism.BranchingDeterminantCap.weylProd dimV
  rw [Finset.prod_filter, ← Finset.univ_product_univ, Finset.prod_product]
  refine Finset.prod_congr rfl fun i _ => ?_
  rw [Finset.prod_filter]
  refine Finset.prod_congr rfl fun j _ => ?_
  split_ifs
  · push_cast
    ring
  · rfl
end Formalism.L2.GlobalTheoryTheory.TraceIntegrality
