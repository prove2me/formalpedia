-- Prove2me | solution 1 for Formalism.L2.Col.ciIntAt_div
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-12-03T23:38:23.225985+00:00
-- url     : https://prove2.me/submissions/987b235f-71c2-4343-80b5-e1b0cf8b9c38

import Mathlib
import Definitions.hex_29.hex_90.Def_Formalism_LocalToGlobal_Columns_FiniteSumNonzeroLargeDepth
import Definitions.hex_f8.hex_ab.Def_Formalism_LocalToGlobal_Columns_NonDeg
import Definitions.hex_f1.hex_20.Def_Formalism_LocalToGlobal_Columns_CyclotomicIsCyclotomicExtension
import Definitions.hex_18.hex_a3.Def_Formalism_LocalToGlobal_Columns_AtTOwedC
import Definitions.hex_18.hex_90.Def_Formalism_LocalToGlobal_Columns_ChainInst
import Theorems.hex_d9.hex_6a.Thm_Formalism_L2_Col_ciQ_ne_zero
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_ac.hex_e8.Thm_Formalism_L2_Col_SameAt_symm


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Module
noncomputable section
open Formalism Formalism.L2 Formalism.L2.Col
open Formalism.BasicNotions Formalism.HermitianLatticesTheory Formalism.L2.DIV
variable {E : Type} [Field E] [NumberField E] {P : HeightOneSpectrum (𝓞 E)} {q : ℕ}
namespace Formalism.L2.Col
theorem _root_.solution (hq : ((q : ℕ) : 𝓞 E) ∈ P.asIdeal) (hu : ((q : ℕ) : 𝓞 E) ∉ P.asIdeal ^ 2) {a : E}
    (ha : IntAt P a) (h0 : redP P a = 0) : IntAt P (a / (q : E)) := by
  obtain ⟨r, s, hs, h⟩ := ha
  have hr : r ∈ P.asIdeal := by
    have h1 := reduction_spec P hs h
    rw [h0, mul_zero] at h1
    exact Ideal.Quotient.eq_zero_iff_mem.1 h1.symm
  have hle : Ideal.span {((q : ℕ) : 𝓞 E)} ≤ P.asIdeal := (Ideal.span_singleton_le_iff_mem _).2 hq
  obtain ⟨J, hJ⟩ := Ideal.dvd_iff_le.2 hle
  have hJP : ¬ J ≤ P.asIdeal := by
    intro hJ'
    apply hu
    have h2 : Ideal.span {((q : ℕ) : 𝓞 E)} ≤ P.asIdeal ^ 2 := by
      rw [hJ, sq]
      exact Ideal.mul_mono_right hJ'
    exact h2 (Ideal.mem_span_singleton_self _)
  obtain ⟨s', hs'J, hs'P⟩ := Set.not_subset.1 hJP
  have hmem : r * s' ∈ Ideal.span {((q : ℕ) : 𝓞 E)} := by
    rw [hJ]
    exact Ideal.mul_mem_mul hr hs'J
  obtain ⟨t, ht⟩ := Ideal.mem_span_singleton'.1 hmem
  have hq0 := ciQ_ne_zero hu
  have ht' : algebraMap (𝓞 E) E t * (q : E) = algebraMap (𝓞 E) E r * algebraMap (𝓞 E) E s' := by
    have := congrArg (algebraMap (𝓞 E) E) ht
    rw [map_mul, map_mul, map_natCast] at this
    exact this
  refine ⟨t, s * s', fun hm => (P.isPrime.mem_or_mem hm).elim hs hs'P, ?_⟩
  rw [map_mul, show algebraMap (𝓞 E) E s * algebraMap (𝓞 E) E s' * (a / (q : E)) =
    (algebraMap (𝓞 E) E s * a) * algebraMap (𝓞 E) E s' / (q : E) by ring, h, ← ht', mul_div_assoc, div_self hq0, mul_one]
end Formalism.L2.Col
