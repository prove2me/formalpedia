-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.NormOnto.prod_range_stride
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-27T11:21:20.156856+00:00
-- url     : https://prove2.me/submissions/8da8470e-c012-4e50-b85d-b90c6b5f6eae

import Mathlib
import Definitions.hex_ca.hex_05.Def_Development_WeilBound_RepresentationTheoryGL_TwistedFactors_IntegralUnitBaseChange_Development
import Definitions.hex_0a.hex_c6.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_NormMapFirstProperty

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped TensorProduct
open Finset
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.NormOnto
namespace GlobalTheory.CompanionTheory.NormOnto
theorem _root_.solution {M : Type*} [CommMonoid M] (f : ℕ → M) (d e : ℕ) (hd : 0 < d)
    (h : ∀ i, ¬ d ∣ i → f i = 1) :
    ∏ i ∈ range (d * e), f i = ∏ j ∈ range e, f (d * j) := by
  induction e with
  | zero => simp
  | succ e ih =>
    rw [Nat.mul_succ, prod_range_add, ih, prod_range_succ]
    congr 1
    rw [prod_eq_single 0]
    · simp
    · intro b hb hb0
      apply h
      have hlt := mem_range.1 hb
      intro hdvd
      have : d ∣ b := (Nat.dvd_add_right (Dvd.intro _ rfl)).1 hdvd
      exact hb0 (Nat.eq_zero_of_dvd_of_lt this hlt)
    · intro h0
      exact absurd (mem_range.2 hd) h0
end GlobalTheory.CompanionTheory.NormOnto
