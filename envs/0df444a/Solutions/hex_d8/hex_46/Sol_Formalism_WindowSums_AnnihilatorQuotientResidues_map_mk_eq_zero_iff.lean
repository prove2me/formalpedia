-- Prove2me | solution 1 for Formalism.WindowSums.AnnihilatorQuotientResidues.map_mk_eq_zero_iff
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-27T12:58:20.713125+00:00
-- url     : https://prove2.me/submissions/d81f24f0-5b26-4000-a90a-8e156a3bb745

import Definitions.hex_a9.hex_fc.Def_Formalism_WindowSums_Statement
import Definitions.hex_8c.hex_16.Def_Formalism_WindowSums_AnnihilatorPolynomials_FirstCoefficientBoundHolds

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.WindowSums
open PowerSeries
open Formalism.WindowSums.AnnihilatorQuotientResidues
variable {O : Type} [CommRing O]
namespace Formalism.WindowSums.AnnihilatorQuotientResidues
theorem _root_.solution (ϖ : O) (f : PowerSeries O) :
    PowerSeries.map (Ideal.Quotient.mk (Ideal.span {ϖ})) f = 0 ↔ PowerSeries.C ϖ ∣ f := by
  constructor
  · intro h
    have hc : ∀ n, ∃ z, z * ϖ = PowerSeries.coeff n f := by
      intro n
      have h1 := congrArg (PowerSeries.coeff n) h
      rw [PowerSeries.coeff_map, map_zero, Ideal.Quotient.eq_zero_iff_mem] at h1
      exact Ideal.mem_span_singleton'.mp h1
    refine ⟨PowerSeries.mk fun n => Classical.choose (hc n), ?_⟩
    ext n
    rw [PowerSeries.coeff_C_mul, PowerSeries.coeff_mk, mul_comm]
    exact (Classical.choose_spec (hc n)).symm
  · rintro ⟨g, rfl⟩
    rw [map_mul, PowerSeries.map_C,
      (Ideal.Quotient.eq_zero_iff_mem).mpr (Ideal.mem_span_singleton_self ϖ), map_zero, zero_mul]
end Formalism.WindowSums.AnnihilatorQuotientResidues
