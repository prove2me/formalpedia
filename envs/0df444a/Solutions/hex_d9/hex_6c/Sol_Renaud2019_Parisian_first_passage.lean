-- Prove2me | solution 1 for Renaud2019.Parisian.first_passage
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-08T23:58:12.020548+00:00
-- url     : https://prove2.me/submissions/1777f8a2-581b-434b-b614-8d22df209e34

import Theorems.hex_bf.hex_83.Thm_Renaud2019_Parisian_Bridges_firstPassagePositive
import Theorems.hex_14.hex_70.Thm_Renaud2019_Parisian_Bridges_firstPassageZeroDistance
import Theorems.hex_70.hex_bd.Thm_Renaud2019_Parisian_Bridges_firstPassageDiscountLimit
import Theorems.hex_dd.hex_56.Thm_Renaud2019_Parisian_Bridges_firstPassageRootLimit

open MeasureTheory ProbabilityTheory Filter Set AvramDividend.Classical Renaud2019.Parisian
open scoped NNReal ENNReal Topology
noncomputable section

theorem solution {Ω : Type*} [mΩ : MeasurableSpace Ω]
    {P : Measure Ω} {𝓕 : Filtration ℝ≥0 mΩ}
    (L : SpectrallyNegativeLevy P 𝓕) (hL : UsualRiskModel L)
    (r : ℝ) (hr : 0 ≤ r) :
    IsGreatest {a : ℝ | 0 ≤ a ∧ L.ψ a = r} (phi L r) ∧
    ∀ x b : ℝ, x ≤ b →
      (∫⁻ ω, finiteDiscount r (firstUp L x b ω) ∂P) =
        ENNReal.ofReal (Real.exp (-phi L r*(b-x))) := by
  obtain ⟨hroot, hlim⟩ := Bridges.firstPassageRootLimit L hL
  refine ⟨hroot r hr, ?_⟩
  intro x b hxb
  have hpos (d : ℝ) (hd : 0 < d) :
      (∫⁻ ω, finiteDiscount d (firstUp L x b ω) ∂P) =
        ENNReal.ofReal (Real.exp (-phi L d*(b-x))) := by
    rcases lt_or_eq_of_le hxb with hlt | he
    · exact (Bridges.firstPassagePositive L hL d hd).2 x b hlt
    · subst b
      have hh := Bridges.firstPassageZeroDistance L d (phi L d) hd.le
        (fun a ha => by
          simpa using (Bridges.firstPassagePositive L hL d hd).2 0 a ha) x
      simpa using hh
  rcases lt_or_eq_of_le hr with h | h
  · exact hpos r h
  · subst r
    have hc : Continuous (fun t : ℝ => ENNReal.ofReal (Real.exp (-t*(b-x)))) :=
      ENNReal.continuous_ofReal.comp (by fun_prop)
    have hR : Tendsto (fun r : ℝ => ENNReal.ofReal (Real.exp (-phi L r*(b-x))))
        (𝓝[>] 0) (𝓝 (ENNReal.ofReal (Real.exp (-phi L 0*(b-x))))) :=
      hc.continuousAt.tendsto.comp hlim
    have hR' : Tendsto (fun r : ℝ => ∫⁻ ω, finiteDiscount r (firstUp L x b ω) ∂P)
        (𝓝[>] 0) (𝓝 (ENNReal.ofReal (Real.exp (-phi L 0*(b-x))))) := by
      apply hR.congr'
      filter_upwards [self_mem_nhdsWithin] with r hr'
      exact (hpos r hr').symm
    exact tendsto_nhds_unique (Bridges.firstPassageDiscountLimit L x b hxb) hR'
