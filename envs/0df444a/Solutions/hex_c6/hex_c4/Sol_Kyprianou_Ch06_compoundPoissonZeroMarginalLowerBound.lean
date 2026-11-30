-- Prove2me | solution 1 for Kyprianou.Ch06.compoundPoissonZeroMarginalLowerBound
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-11-29T15:06:22.511061+00:00
-- url     : https://prove2.me/submissions/0bdbc811-ee1f-4870-be30-14c70fa03f6e

import Definitions.hex_e1.hex_30.Def_Kyprianou_Ch06_RealLevyLawAndRegularityIntegrals
open MeasureTheory Set Filter Kyprianou.Ch06 ProbabilityTheory
open scoped ENNReal NNReal
set_option autoImplicit false

/-- The compound Poisson class has uniformly high zero mass near the origin. -/
theorem solution {Omega : Type} [MeasurableSpace Omega]
    (P : Measure Omega) [IsProbabilityMeasure P]
    (X : NNReal → Omega → Real) (hCP : IsCompoundPoissonProcess P X) :
    ∃ r : NNReal, ∀ t : NNReal,
      ENNReal.ofReal (Real.exp (-(r:Real)*(t:Real))) ≤ P {w | X t w=0} := by
  rcases hCP with h|⟨r,N,Y,hr,hN,hY,hmass,hpath,_⟩
  · refine ⟨0,fun t => ?_⟩
    have h' : ∀ᵐ w ∂P, X t w=0 := h.mono fun w hw => hw t
    have he : P {w | X t w=0}=1 := by
      have hle : P univ ≤ P {w | X t w=0} := measure_mono_ae (by filter_upwards [h'] with w hw; intro _; exact hw)
      simpa using le_antisymm prob_le_one (by simpa using hle)
    simp [he]
  · refine ⟨r,fun t => ?_⟩
    have he : P {w | N t w=0} ≤ P {w | X t w=0} := by
      apply measure_mono_ae
      filter_upwards [hpath] with w hw
      intro hn
      change N t w=0 at hn
      change X t w=0
      rw [hw t,hn]
      simp
    rw [hmass t 0] at he
    simpa [poissonMeasure_singleton,poissonPMF,NNReal.coe_mul,neg_mul] using he
