-- Prove2me | solution 1 for RefractedLevy2010.Bridges.strictLowerJumpDensity
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-13T13:45:34.88393+00:00
-- url     : https://prove2.me/submissions/fa3a603d-90b8-4080-9ea7-1374bc48f999

import Mathlib
import Definitions.hex_13.hex_2a.Def_RefractedLevy2010_Model
import Theorems.hex_34.hex_72.Thm_RefractedLevy2010_Bridges_killedMarkedCompensation
import Theorems.hex_eb.hex_cd.Thm_RefractedLevy2010_Bridges_strictLowerJumpPayoff
import Theorems.hex_72.hex_54.Thm_RefractedLevy2010_Bridges_predictablePrestate
import Theorems.hex_27.hex_f3.Thm_RefractedLevy2010_Bridges_refractedStrictPassageStoppingTimes
import Theorems.hex_8a.hex_af.Thm_AvramDividend_Classical_rightContinuous_measurable_sections_joint_evaluation

open MeasureTheory Set Filter RefractedLevy2010 AvramDividend.Classical
open scoped NNReal ENNReal Topology Classical
noncomputable section
set_option maxHeartbeats 900000

theorem solution {Ω : Type*} [mΩ : MeasurableSpace Ω] {P : Measure Ω}
    {𝓕 : Filtration ℝ≥0 mΩ} (X : SpectrallyNegativeLevy P 𝓕) [𝓕.IsRightContinuous]
    [SFinite (X.ν.restrict (Iio (0 : ℝ)))]
    (U : ℝ≥0 → Ω → ℝ) (hU : Adapted 𝓕 U) (hR : Regular U)
    (h0 : ∀ᵐ ω ∂P, 0 ≤ U 0 ω)
    (hJ : ∀ᵐ ω ∂P, ∀ t > 0, U t ω-leftValue U t ω =
      X.X t ω-Function.leftLim (fun s => X.X s ω) t)
    (q : ℝ) (d : ℝ → ℝ) (hD : HasDensity P U q (lower U 0) d)
    (f g : ℝ → ℝ) (hf : Measurable f) (hg : Measurable g) :
    (∫⁻ ω, if lower U 0 ω < ⊤ ∧ U (lower U 0 ω).toNNReal ω < 0 then
      ENNReal.ofReal (Real.exp (-q*(lower U 0 ω).toReal)*f (U (lower U 0 ω).toNNReal ω)*
        g (leftValue U (lower U 0 ω).toNNReal ω)) else 0 ∂P) =
      ∫⁻ y, ENNReal.ofReal (d y) *
        (∫⁻ z in Iio (0 : ℝ), if y+z < 0 then ENNReal.ofReal (f (y+z)*g y) else 0 ∂X.ν) := by
  let τ := lower U 0
  let R (y z : ℝ) := if y+z < 0 then ENNReal.ofReal (f (y+z)*g y) else 0
  have hRm : Measurable (Function.uncurry R) :=
    (((hf.comp (measurable_fst.add measurable_snd)).mul (hg.comp measurable_fst)).ennreal_ofReal).ite
      (measurableSet_lt (measurable_fst.add measurable_snd) measurable_const) measurable_const
  have hTs : IsStoppingTime 𝓕 τ := (Bridges.refractedStrictPassageStoppingTimes 𝓕 U hU hR 0).2
  have H := Bridges.killedMarkedCompensation X U hU hR τ hTs q d hD R hRm
  rw [← H]
  apply lintegral_congr_ae
  have hXm := rightContinuous_measurable_sections_joint_evaluation X.X
    (fun t => (X.adapted t).mono (𝓕.le t) le_rfl) X.rightCont
  have hBase : baseProcess X 0 = X.X := by funext t ω; simp [baseProcess]
  have hXReg : Regular (baseProcess X 0) := by
    rw [hBase]
    exact ⟨hXm,X.rightCont,X.leftLim⟩
  have hXa : Adapted 𝓕 (baseProcess X 0) := by rw [hBase]; exact X.adapted
  have hUL := Bridges.predictablePrestate 𝓕 U hU hR
  have hXL := Bridges.predictablePrestate 𝓕 (baseProcess X 0) hXa hXReg
  have hLe : 𝓕.predictable ≤ (inferInstance : MeasurableSpace (ℝ≥0 × Ω)) := by
    apply MeasurableSpace.generateFrom_le
    rintro E (⟨A,hA,rfl⟩ | ⟨t,A,hA,rfl⟩)
    · exact (measurableSet_singleton (0 : ℝ≥0)).prod (𝓕.le 0 A hA)
    · exact (measurableSet_Ioi (a := t)).prod (𝓕.le t A hA)
  filter_upwards [h0,hJ] with ω hw hω
  let L (t : ℝ≥0) := leftValue U t ω
  let Δ (t : ℝ≥0) := X.X t ω-Function.leftLim (fun s => X.X s ω) t
  have hLm : Measurable L := (hUL.mono hLe le_rfl).comp (measurable_id.prodMk measurable_const)
  have hΔm : Measurable Δ := by
    have hm : Measurable (fun t => leftValue (baseProcess X 0) t ω) :=
      (hXL.mono hLe le_rfl).comp (measurable_id.prodMk measurable_const)
    have he (t : ℝ≥0) : leftValue (baseProcess X 0) t ω = Function.leftLim (fun s => X.X s ω) t := by
      by_cases ht : t = 0
      · subst t
        rw [leftLim_eq_of_isBot (fun _ : ℝ≥0 => zero_le : IsBot (0 : ℝ≥0))]
        simp [leftValue,baseProcess]
      · haveI : NeBot (𝓝[<] t) := nhdsLT_neBot_of_exists_lt ⟨0,pos_iff_ne_zero.mpr ht⟩
        obtain ⟨l,hl⟩ := X.leftLim ω t (pos_iff_ne_zero.mpr ht)
        simp only [leftValue,if_neg ht,baseProcess,zero_add,hl.liminf_eq,leftLim_eq_of_tendsto hl]
    exact (hXm.comp (measurable_id.prodMk measurable_const)).sub (by simpa only [he] using hm)
  have hP := Bridges.strictLowerJumpPayoff U ω hw (hR.2.1 ω) (hR.2.2 ω)
    L hLm Δ hΔm (fun _ _ => rfl) (fun t ht => by
      change leftValue U t ω+Δ t = U t ω
      have H' := hω t ht
      dsimp [Δ]
      linarith) ⊤ q f g hf hg
  dsimp only at hP
  simp only [le_top,true_and,L] at hP
  rw [← hP]
  apply lintegral_congr
  intro z
  by_cases hτ : (z.1 : ℝ≥0∞) ≤ τ ω <;>
    by_cases hNeg : leftValue U z.1 ω+z.2 < 0 <;>
    simp [τ,R,L,hτ,hNeg,mul_assoc]
  have hpos : 0 ≤ Real.exp (-(q*(z.1 : ℝ))) := (Real.exp_pos _).le
  rw [ENNReal.ofReal_mul hpos]
