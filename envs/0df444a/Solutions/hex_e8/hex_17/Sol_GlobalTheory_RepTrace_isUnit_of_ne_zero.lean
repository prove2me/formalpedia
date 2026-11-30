-- Prove2me | solution 1 for GlobalTheory.RepTrace.isUnit_of_ne_zero
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-24T19:56:01.542574+00:00
-- url     : https://prove2.me/submissions/060d96f4-c2d6-49e4-8aff-5c09e8c77170

import Mathlib
import Definitions.hex_f0.hex_d0.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_RepTraceEqMulTrace

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField
open GlobalTheory
open GlobalTheory.RepTrace
namespace GlobalTheory.RepTrace
theorem _root_.solution {E : Type} [Field E] [NumberField E] {P : Type} [CommRing P] [Algebra ℚ P]
    (g : 𝓞 E →+* P) (b : 𝓞 E) (hb : b ≠ 0) : IsUnit (g b) := by
  have hI : Ideal.span {b} ≠ ⊥ := by simpa using hb
  have hn : Ideal.absNorm (Ideal.span {b}) ≠ 0 := by
    rwa [Ne, Ideal.absNorm_eq_zero_iff]
  obtain ⟨c, hc⟩ := Ideal.mem_span_singleton.1 (Ideal.absNorm_mem (Ideal.span {b}))
  set n := Ideal.absNorm (Ideal.span {b})
  have hu : IsUnit (g b * g c) := by
    rw [← map_mul, ← hc, map_natCast]
    have h1 : (n : P) = algebraMap ℚ P (n : ℚ) := by simp
    rw [h1]
    exact (isUnit_iff_ne_zero.2 (by exact_mod_cast hn : (n : ℚ) ≠ 0)).map _
  exact isUnit_of_mul_isUnit_left hu
end GlobalTheory.RepTrace
