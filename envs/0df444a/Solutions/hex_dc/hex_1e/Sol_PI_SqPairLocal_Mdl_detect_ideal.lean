-- Prove2me | solution 1 for PI.SqPairLocal.Mdl.detect_ideal
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-28T00:05:29.586977+00:00
-- url     : https://prove2.me/submissions/e8617937-115a-41d7-96b9-6fddfca717d0

import Definitions.hex_d7.hex_04.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_SquarePairLocal_PowerSeriesExpansionImageDenseWithDenominator
import Definitions.hex_b6.hex_42.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_SquarePairLocal_DetectIdeal

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain HeightOneSpectrum WithZero IsLocalRing Topology Filter
open PI PI.SqPairLocal PI.SqPairLocal.Mdl
open PI.SqPairLocal Formalism.BasicNotions.Examples₂
variable {E : Type} [Field E] [NumberField E] [StarRing E] (v : HeightOneSpectrum (𝓞 E))
namespace PI.SqPairLocal.Mdl
theorem _root_.solution {Q : Ideal (𝓞 E)} [Q.IsPrime] {ϖ : 𝓞 E} (h1 : ϖ ∈ Q) (h2 : ϖ ∉ Q ^ 2)
    (x : 𝓞 E) (K : ℕ) (hx : x ∈ Q ^ K) : ∃ s : 𝓞 E, s ∉ Q ∧ ∃ w : 𝓞 E, s * x = ϖ ^ K * w := by
  obtain ⟨I, hI⟩ := Ideal.dvd_span_singleton.2 h1
  have hIQ : ¬ I ≤ Q := by
    intro h
    apply h2
    have : Ideal.span {ϖ} ≤ Q ^ 2 := by rw [hI, pow_two]; exact Ideal.mul_mono_right h
    exact this (Ideal.mem_span_singleton_self ϖ)
  have hIK : ¬ I ^ K ≤ Q := fun h => hIQ (Ideal.IsPrime.le_of_pow_le h)
  obtain ⟨s, hsI, hsQ⟩ := Set.not_subset.1 hIK
  have hm : s * x ∈ Ideal.span {ϖ ^ K} := by
    rw [← Ideal.span_singleton_pow, hI, mul_pow, mul_comm]
    exact Ideal.mul_mem_mul hsI hx
  obtain ⟨w, hw⟩ := Ideal.mem_span_singleton'.1 hm
  exact ⟨s, hsQ, w, by rw [← hw, mul_comm]⟩
end PI.SqPairLocal.Mdl
