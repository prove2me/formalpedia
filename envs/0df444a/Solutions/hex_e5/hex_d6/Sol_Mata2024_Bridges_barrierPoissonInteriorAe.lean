-- Prove2me | solution 1 for Mata2024.Bridges.barrierPoissonInteriorAe
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-10T20:44:35.495583+00:00
-- url     : https://prove2.me/submissions/94a9eb12-acd7-4a53-a0b2-4aaa5478e56a

import Definitions.hex_56.hex_ce.Def_Mata2024_RegimeSwitching_Model
import Definitions.hex_6c.hex_32.Def_Noba2021_DoubleBarrier_Model
import Theorems.hex_e1.hex_cb.Thm_Mata2024_Bridges_tripleBarrierPoissonGenerator
import Theorems.hex_e8.hex_22.Thm_Mata2024_Bridges_tripleAveragePoissonAe
import Theorems.hex_9d.hex_89.Thm_Noba2021_Bridges_generatorDefectLocallyIntegrable
import Theorems.hex_ef.hex_24.Thm_Noba2021_Bridges_controlSlopeConsequences
import Mathlib
open MeasureTheory ProbabilityTheory Set Filter Mata2024
open scoped ENNReal NNReal Topology
noncomputable section
set_option autoImplicit false

theorem solution {Ω : Type} [mΩ : MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {F : Filtration ℝ≥0 mΩ} (M : Model P F) (hM : Base M)
    (b q r β C : ℝ) (hb : 0 < b) (hα : 0<q+r) (hβ : 0<β) (hC : 0≤C)
    (g d e : ℝ→ℝ) (Lg : ℝ≥0) (hg : LipschitzWith Lg g) (hgB : ∀ y, ‖g y‖≤C)
    (hBig : IntegrableOn (fun z : ℝ => |z|) {z : ℝ | 1≤|z|} M.ν)
    (h₁ : Noba2021.Cline1 (fun y => barrierValue M q r β b y g) d)
    (h₂ : ¬ BV M → Noba2021.Cline2 (fun y => barrierValue M q r β b y g) d e)
    (hs : Slopes (fun y => barrierValue M q r β b y g) β) :
    let V (y : ℝ) := barrierValue M q r β b y g
    ∀ᵐ x ∂volume.restrict (Ioo (0:ℝ) b), generator M V d e x-(q+r)*V x+r*g x=0 := by
  dsimp only
  let N : Noba2021.Model P F :=
    ⟨M.X,M.γ,M.σ2,M.ν,M.levy,M.adapted,M.triplet,M.natural,M.rightContinuous⟩
  let α := q+r
  let V (y : ℝ) := barrierValue M q r β b y g
  let H (y : ℝ) := generator M V d e y-α*V y
  let L : ℝ≥0 := ⟨β,hβ.le⟩
  have hL : LipschitzWith L V := by
    refine LipschitzWith.of_dist_le_mul fun x y => ?_
    rw [Real.dist_eq,Real.dist_eq]
    exact (Noba2021.Bridges.controlSlopeConsequences V β hβ.le hs).1 x y
  have hH : LocallyIntegrableOn H (Ioi 0) volume :=
    Noba2021.Bridges.generatorDefectLocallyIntegrable N hBig V d e h₁ h₂ L hL α
  have hg' : LocallyIntegrableOn g (Ioi 0) volume := hg.continuous.continuousOn.locallyIntegrableOn
    (by simpa using measure_lt_top volume)
  apply Mata2024.Bridges.tripleAveragePoissonAe H g b r hH hg'
  intro x hx
  let δ := min x (b-x)/4
  have hδ : 0<δ := div_pos (lt_min hx.1 (sub_pos.mpr hx.2)) (by norm_num)
  have hδx : δ≤x := by
    have H := min_le_left x (b-x)
    unfold δ; linarith [hx.1]
  have hδb : x<b-δ := by
    have H := min_le_right x (b-x)
    unfold δ; linarith [hx.2]
  have hε : ∀ᶠ ε : ℝ in 𝓝[>]0, ε<(b-δ-x)/6 :=
    nhdsWithin_le_nhds (Iio_mem_nhds (by linarith))
  filter_upwards [self_mem_nhdsWithin,hε] with ε he he'
  exact Mata2024.Bridges.tripleBarrierPoissonGenerator M hM b q r β δ ε C x hb hα hβ hC
    hδ he hδx (by linarith) g d e Lg hg hgB hBig h₁ h₂ hs
