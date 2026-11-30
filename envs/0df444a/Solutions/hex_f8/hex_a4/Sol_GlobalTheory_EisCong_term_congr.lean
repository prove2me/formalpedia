-- Prove2me | solution 1 for GlobalTheory.EisCong.term_congr
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-27T12:01:50.951515+00:00
-- url     : https://prove2.me/submissions/9bf9e794-3a13-4485-b843-d3ffbb3e205a

import Mathlib
import Definitions.hex_23.hex_64.Def_Development_AbelianVarietyTheory_Definitions_Foundations_Integral
import Definitions.hex_c4.hex_01.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_PrimeMulBernoulliMem
import Theorems.hex_3a.hex_2f.Thm_GlobalTheory_EisCong_binom_first

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Finset GlobalTheory.KummerEisensteinGalois
open GlobalTheory GlobalTheory.EisCong
variable {K : Type} [Field K] [CharZero K]
variable {p : ℕ} [Fact p.Prime]
omit [Fact p.Prime]
namespace GlobalTheory.EisCong
theorem _root_.solution (hp0 : (p : K) ≠ 0) {N : ℕ} (hN : 0 < N) (n k : ℕ) {A a : ℤ}
    (h : A ≡ N * a [ZMOD ((N * p ^ n : ℕ) : ℤ)]) :
    ∃ y : ℤ, (p : K) ^ (n * k) * ((A : K) / ((N * p ^ n : ℕ) : K)) ^ k = (a : K) ^ k + (p : K) ^ n * y := by
  obtain ⟨t, ht⟩ := h.symm.dvd
  obtain ⟨y, hy⟩ := binom_first (K := K) ((p : ℤ) ^ n) k a t
  refine ⟨y, ?_⟩
  have hN' : (N : K) ≠ 0 := by exact_mod_cast hN.ne'
  have hA : (A : K) = N * a + N * (p : K) ^ n * t := by
    have := congrArg (Int.cast : ℤ → K) ht
    push_cast at this
    linear_combination this
  push_cast at hy ⊢
  rw [← hy, pow_mul, ← mul_pow, hA]
  congr 1
  field_simp
end GlobalTheory.EisCong
