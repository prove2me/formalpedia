-- Prove2me | solution 1 for RefractedLevy2010.Bridges.jumpTailLIntegralToReal
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-13T16:05:36.903143+00:00
-- url     : https://prove2.me/submissions/168318c4-c62a-4ed0-8aeb-ab2d4f2aaad0

import Mathlib
import Definitions.hex_3a.hex_2b.Def_LeanLevy_Levy_LevyMeasure

open MeasureTheory ProbabilityTheory Set Filter
open scoped ENNReal
noncomputable section

theorem solution (ν : Measure ℝ) (hν : IsLevyMeasure ν) (D : ℝ → ℝ)
    (hD0 : ∀ y<0,D y=0)
    (hD : ∀ᵐ y ∂(volume : Measure ℝ),0≤D y)
    (hI : IntegrableOn (fun y => D y*(ν (Iio (-y))).toReal) (Ioi 0)) :
    (∫⁻ y,ENNReal.ofReal (D y)*ν (Iio 0 ∩ {z | y+z<0})).toReal =
      (∫ y in Ioi (0:ℝ),D y*(ν (Iio (-y))).toReal) := by
  let A (y : ℝ) := (ν (Iio (-y))).toReal
  let F (y : ℝ) := D y*A y
  have hi (y : ℝ) (hy : 0<y) : ν (Iio (-y))<⊤ := by
    apply lt_of_le_of_lt (measure_mono (show Iio (-y) ⊆ {z : ℝ | y≤|z|} from fun z hz => ?_))
      (hν.measure_setOf_abs_ge_lt_top hy)
    have hz' : z< -y := hz
    rw [mem_setOf_eq,abs_of_neg (hz'.trans (neg_neg_of_pos hy))]
    linarith
  have he (y : ℝ) (hy : 0<y) :
      Iio (0:ℝ) ∩ {z | y+z<0} = Iio (-y) := by
    ext z
    simp only [mem_inter_iff,mem_Iio,mem_setOf_eq]
    constructor
    · rintro ⟨_,H⟩; linarith
    · intro H; exact ⟨by linarith,by linarith⟩
  have hF : ∀ᵐ y ∂(volume : Measure ℝ).restrict (Ioi 0),0≤F y :=
    (ae_restrict_of_ae hD).mono fun y h => mul_nonneg h ENNReal.toReal_nonneg
  have hE : (fun y => ENNReal.ofReal (D y)*ν (Iio (0:ℝ) ∩ {z | y+z<0})) =ᵐ[(volume : Measure ℝ)]
      (Ioi (0:ℝ)).indicator (fun y=>ENNReal.ofReal (F y)) := by
    filter_upwards [hD,(volume : Measure ℝ).ae_ne (0:ℝ)] with y hd hy
    rcases lt_or_gt_of_ne hy with hn|hp
    · have hz : y∉Ioi (0:ℝ) := fun hy => hn.not_ge (mem_Ioi.mp hy).le
      rw [hD0 y hn,ENNReal.ofReal_zero,zero_mul,indicator_of_notMem hz]
    · rw [indicator_of_mem (mem_Ioi.mpr hp),he y hp]
      simp only [F,A,ENNReal.ofReal_mul hd,ENNReal.ofReal_toReal (hi y hp).ne]
  rw [lintegral_congr_ae hE,lintegral_indicator measurableSet_Ioi,
    ← ofReal_integral_eq_lintegral_ofReal hI hF,ENNReal.toReal_ofReal (integral_nonneg_of_ae hF)]
