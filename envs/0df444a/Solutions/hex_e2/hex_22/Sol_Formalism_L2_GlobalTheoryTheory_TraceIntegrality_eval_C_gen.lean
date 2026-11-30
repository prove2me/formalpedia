-- Prove2me | solution 1 for Formalism.L2.GlobalTheoryTheory.TraceIntegrality.eval_C_gen
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-28T20:10:56.726145+00:00
-- url     : https://prove2.me/submissions/203012a4-dbac-42e9-a95e-bf1a89b6aabe

import Definitions.hex_f8.hex_f3.Def_Formalism_LocalToGlobal_GlobalTheory_GL4_ApplyWordMemDual
import Definitions.hex_2f.hex_74.Def_Formalism_LocalToGlobal_GlobalTheory_GL4_PNabla
import Definitions.hex_7d.hex_72.Def_Formalism_LocalToGlobal_GlobalTheory_GL4_ApplyWordMemDualGen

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
theorem _root_.solution (R : Type) [CommRing R] {σ : Type} (P : Polynomial (MvPolynomial σ R)) (N : ℕ)
    (hN : P.natDegree < N) (t : R) :
    Polynomial.eval (C t) P = ∑ i ∈ Finset.range N, C (t ^ i) * P.coeff i := by
  rw [Polynomial.eval_eq_sum_range' hN]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [map_pow, mul_comm]
end Formalism.L2.GlobalTheoryTheory.TraceIntegrality
