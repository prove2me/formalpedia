-- Prove2me | solution 1 for P2M_GlobalTheory_HypersurfaceApprox_continuous_eval__mvAeval_914c49ba34bb
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-27T17:14:47.764961+00:00
-- url     : https://prove2.me/submissions/d2ccf04a-059c-47a4-9c91-bc9b2d9af102

import Mathlib
import Definitions.hex_e7.hex_3c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PAdicAlgebraicApproximation
import Theorems.hex_25.hex_cf.Thm_GlobalTheory_HypersurfaceApprox_continuous_mvAeval

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Polynomial Topology
open GlobalTheory GlobalTheory.HypersurfaceApprox
namespace GlobalTheory.HypersurfaceApprox
theorem _root_.solution {K : Type*} [CommRing K] {R : Type*} [CommRing R]
    [TopologicalSpace R] [IsTopologicalRing R] [Algebra K R] {d : ℕ}
    (Q : Polynomial (MvPolynomial (Fin d) K)) :
    Continuous (fun yz : (Fin d → R) × R =>
      Polynomial.eval₂ (MvPolynomial.aeval yz.1).toRingHom yz.2 Q) := by
  simp only [Polynomial.eval₂_eq_sum_range]
  refine continuous_finset_sum _ fun i _ => ?_
  exact ((continuous_mvAeval (Q.coeff i)).comp continuous_fst).mul (continuous_snd.pow i)
end GlobalTheory.HypersurfaceApprox
