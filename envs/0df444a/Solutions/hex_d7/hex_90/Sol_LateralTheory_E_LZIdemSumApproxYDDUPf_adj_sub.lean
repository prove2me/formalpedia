-- Prove2me | solution 1 for LateralTheory.E.LZIdemSumApproxYDDUPf.adj_sub
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-29T20:28:24.021851+00:00
-- url     : https://prove2.me/submissions/0f57add9-3612-4ab6-bb22-a8f399e2b8c0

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
variable {A K : Type} [CommRing A] [IsLocalRing A] [Field K] [Algebra A K]
variable {A' : Type} [CommRing A'] [Algebra A' K] (φ : A' →+* A) (h : algebraMap A' K = (algebraMap A K).comp φ)
include h
namespace LateralTheory.E.LZIdemSumApproxYDDUPf
theorem _root_.solution (S : Subalgebra A K) (s : Set K) (hs : s ⊆ S) : ∀ x ∈ Algebra.adjoin A' s, x ∈ S := by
  intro x hx
  induction hx using Algebra.adjoin_induction with
  | mem x hx => exact hs hx
  | algebraMap r => rw [h, RingHom.comp_apply]; exact S.algebraMap_mem _
  | add x y _ _ h1 h2 => exact S.add_mem h1 h2
  | mul x y _ _ h1 h2 => exact S.mul_mem h1 h2
end LateralTheory.E.LZIdemSumApproxYDDUPf
