-- Prove2me | solution 1 for LateralTheory.E.LZIdemSumApproxYDDUPf.int_adj
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-29T20:27:49.996513+00:00
-- url     : https://prove2.me/submissions/864841d2-f574-4aeb-9ebe-772fcddf819d

import Definitions.hex_23.hex_5b.Def_Development_EtaleCohomology_EtaleSheaves_LZIdemSumApprox
import Definitions.hex_27.hex_39.Def_Development_EtaleCohomology_EtaleSheaves_LZIdemSumApproxYDDUPf

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open LateralTheory.E.StandardEtaleChartsIdempotentGluing Polynomial
open LateralTheory LateralTheory.E LateralTheory.E.LZIdemSumApproxYDDUPf
namespace LateralTheory.E.LZIdemSumApproxYDDUPf
theorem _root_.solution {A' K : Type} [CommRing A'] [Field K] [Algebra A' K] (R : Subalgebra A' K) (s : Set K)
    (hs : ∀ x ∈ s, IsIntegral R x) : ∀ x ∈ Algebra.adjoin A' s, IsIntegral R x := by
  intro x hx
  have : Algebra.adjoin A' s ≤ (integralClosure R K).restrictScalars A' :=
    Algebra.adjoin_le (fun y hy => (mem_integralClosure_iff _ _).mpr (hs y hy))
  exact (mem_integralClosure_iff _ _).mp (this hx)
end LateralTheory.E.LZIdemSumApproxYDDUPf
