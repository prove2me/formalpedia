-- Prove2me | solution 1 for Formalism.NOK.gaussEis_true
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-27T19:02:17.76087+00:00
-- url     : https://prove2.me/submissions/d08c0c50-081a-4cdd-a522-62d25f506fc9

import Definitions.hex_2e.hex_6e.Def_Formalism_GaussValuationBounds_GaussUnit
import Definitions.hex_13.hex_18.Def_Formalism_GaussValuationBounds_GaussValueContraction_GaussBasic

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.NOK
open scoped ENNReal
open IsDiscreteValuationRing
namespace Formalism.NOK
theorem _root_.solution : GaussEis := by
  intro O _ _ _ ϖ hϖ x hx E N hN hE hdeg
  have hc : ∀ n, PowerSeries.coeff n (E : PowerSeries O) = E.coeff n := fun n => Polynomial.coeff_coe _ _
  have hv1 : addVal O ϖ = 1 := addVal_uniformizer hϖ
  have hlow : ∀ n, n < N → 1 ≤ addVal O (E.coeff n) := by
    intro n hn
    have hm : E.coeff n ∈ Ideal.span {ϖ} := hE.2 (by rw [hdeg]; exact hn)
    rw [Ideal.mem_span_singleton] at hm
    rw [← hv1]
    exact addVal_le_iff_dvd.mpr hm
  have h0 : addVal O (E.coeff 0) ≤ 1 := by
    by_contra h
    push_neg at h
    have h2 : 2 ≤ addVal O (E.coeff 0) := by
      have h6 := Order.add_one_le_of_lt h
      rwa [one_add_one_eq_two] at h6
    have h3 : addVal O (ϖ ^ 2) ≤ addVal O (E.coeff 0) := by
      rw [addVal_pow, hv1]
      simpa using h2
    apply hE.3
    rw [Ideal.span_singleton_pow, Ideal.mem_span_singleton]
    exact addVal_le_iff_dvd.mp h3
  have hN0 : addVal O (E.coeff N) = 0 := by
    have hl := hE.1
    rw [Polynomial.leadingCoeff, hdeg, Ideal.mem_span_singleton] at hl
    have h4 : addVal O (E.coeff N) < 1 := by
      rw [← hv1]
      exact lt_of_not_ge (fun h => hl (addVal_le_iff_dvd.mp h))
    exact ENat.lt_one_iff_eq_zero.mp h4
  have hmin : ENNReal.ofReal (min 1 (x * N)) = min 1 (ENNReal.ofReal (x * N)) := by
    rw [ENNReal.ofReal_mono.map_min, ENNReal.ofReal_one]
  unfold gaussV
  rw [hmin]
  refine le_antisymm (le_min ?_ ?_) (le_iInf fun n => ?_)
  · refine (iInf_le _ 0).trans ?_
    rw [hc]
    simp only [Nat.cast_zero, mul_zero, ENNReal.ofReal_zero, add_zero]
    have h5 := ENat.toENNReal_le.mpr h0
    simpa using h5
  · refine (iInf_le _ N).trans ?_
    rw [hc, hN0]
    simp
  · rw [hc]
    rcases lt_trichotomy n N with h | rfl | h
    · refine (min_le_left _ _).trans ?_
      refine le_trans ?_ le_self_add
      have h5 := ENat.toENNReal_le.mpr (hlow n h)
      simpa using h5
    · rw [hN0]
      simp
    · rw [Polynomial.coeff_eq_zero_of_natDegree_lt (by rw [hdeg]; exact h), addVal_zero]
      simp
end Formalism.NOK
