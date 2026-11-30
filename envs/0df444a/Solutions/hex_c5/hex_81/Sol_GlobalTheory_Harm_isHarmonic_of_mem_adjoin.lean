-- Prove2me | solution 1 for GlobalTheory.Harm.isHarmonic_of_mem_adjoin
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-27T22:51:04.448801+00:00
-- url     : https://prove2.me/submissions/f031e0fe-6fe9-460c-bac8-2d69c841e4ba

import Mathlib
import Definitions.hex_8e.hex_e5.Def_Development_AbelianVarietyTheory_Definitions_ThetaMetrics_IsWeightedHomogeneousOfMemOrbitSpan
import Definitions.hex_a1.hex_67.Def_Development_AbelianVarietyTheory_Proofs_CovolumeBounds_IsHarmonicProdOfDisjointColumns
import Theorems.hex_11.hex_2c.Thm_GlobalTheory_Harm_IsHarmonic_mul_of_cross
import Theorems.hex_b3.hex_67.Thm_GlobalTheory_Harm_cross_eq_zero_of_mem_adjoin
import Theorems.hex_8c.hex_67.Thm_GlobalTheory_Harm_isHarmonic_C


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MvPolynomial Matrix
open GlobalTheory GlobalTheory.Harm
variable {R : Type*} [CommRing R] {T : Type*} {p q n : ℕ} {κ κ' : Type*}
variable [Fintype κ]
namespace GlobalTheory.Harm
theorem _root_.solution {s : Set (Poly R T p q κ)} (hs : ∀ u ∈ s, IsHarmonic u)
    (h : ∀ t a b, ∀ u ∈ s, ∀ v ∈ s, cross t a b u v = 0) {P : Poly R T p q κ}
    (hP : P ∈ Algebra.adjoin R s) : IsHarmonic P := by
  induction hP using Algebra.adjoin_induction with
  | mem u hu => exact hs u hu
  | algebraMap r => exact isHarmonic_C r
  | add x y _ _ hx hy => exact (harmonicSubmodule R T p q κ).add_mem hx hy
  | mul x y hx' hy' hx hy =>
    exact hx.mul_of_cross hy (fun t a b => cross_eq_zero_of_mem_adjoin t a b (h t a b) hx' hy')
      fun t a b => cross_eq_zero_of_mem_adjoin t a b (h t a b) hy' hx'
end GlobalTheory.Harm
