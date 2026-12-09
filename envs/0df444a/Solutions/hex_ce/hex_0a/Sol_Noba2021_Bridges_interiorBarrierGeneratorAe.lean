-- Prove2me | solution 1 for Noba2021.Bridges.interiorBarrierGeneratorAe
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-09T18:40:44.74741+00:00
-- url     : https://prove2.me/submissions/1795c350-f9d9-4944-bf10-6863917e9ca2

import Definitions.hex_6c.hex_32.Def_Noba2021_DoubleBarrier_Model
import Theorems.hex_30.hex_50.Thm_Noba2021_Bridges_tripleBarrierHarmonicGenerator
import Theorems.hex_ae.hex_49.Thm_Noba2021_Bridges_tripleAverageZeroOnOpenInterval
import Theorems.hex_9d.hex_89.Thm_Noba2021_Bridges_generatorDefectLocallyIntegrable
import Theorems.hex_ef.hex_24.Thm_Noba2021_Bridges_controlSlopeConsequences
import Mathlib
open MeasureTheory ProbabilityTheory Set Filter Noba2021
open scoped ENNReal NNReal Topology
set_option autoImplicit false

theorem solution {Ω : Type} [mΩ : MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {F : Filtration ℝ≥0 mΩ} (M : Model P F) (hM : Base M)
    (hBig : IntegrableOn (fun z : ℝ => |z|) {z : ℝ | 1≤|z|} M.ν)
    (a q β : ℝ) (ha : 0 < a) (hq : 0 < q) (hβ : 0 < β) (d e : ℝ → ℝ)
    (h₁ : Cline1 (v M q β a) d) (h₂ : ¬ BV M → Cline2 (v M q β a) d e)
    (hs : Slopes (v M q β a) β) :
    ∀ᵐ x ∂volume.restrict (Ioo (0:ℝ) a), generator M (v M q β a) d e x-q*v M q β a x=0 := by
  let w := v M q β a
  let L : ℝ≥0 := ⟨β,hβ.le⟩
  let G (x : ℝ) := generator M w d e x-q*w x
  have hw : LipschitzWith L w := by
    refine LipschitzWith.of_dist_le_mul fun x y => ?_
    rw [Real.dist_eq,Real.dist_eq]
    change |w x-w y|≤β*|x-y|
    exact (Noba2021.Bridges.controlSlopeConsequences w β hβ.le hs).1 x y
  have hL := Noba2021.Bridges.generatorDefectLocallyIntegrable M hBig w d e h₁ h₂ L hw q
  exact Noba2021.Bridges.tripleAverageZeroOnOpenInterval G a hL (by
    intro x hx
    let δ := min x (a-x)/4
    have hδ : 0<δ := div_pos (lt_min hx.1 (sub_pos.mpr hx.2)) (by norm_num)
    have hδx : δ≤x := by
      have H := min_le_left x (a-x)
      unfold δ; linarith [hx.1]
    have hδa : x<a-δ := by
      have H := min_le_right x (a-x)
      unfold δ; linarith [hx.2]
    have he : ∀ᶠ ε : ℝ in 𝓝[>] (0:ℝ), ε<(a-δ-x)/6 :=
      mem_nhdsWithin_of_mem_nhds (gt_mem_nhds (by linarith))
    filter_upwards [self_mem_nhdsWithin,he] with ε hε he'
    exact Noba2021.Bridges.tripleBarrierHarmonicGenerator M hM hBig a q β δ ε
      ha hq hβ hδ hε d e h₁ h₂ hs x hδx (by linarith))
