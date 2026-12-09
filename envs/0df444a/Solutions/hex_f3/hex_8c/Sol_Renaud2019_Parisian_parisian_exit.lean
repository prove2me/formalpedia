-- Prove2me | solution 1 for Renaud2019.Parisian.parisian_exit
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-09T02:44:45.031238+00:00
-- url     : https://prove2.me/submissions/03c79c0d-6a96-4117-9efa-88f033bb6941

import Theorems.hex_04.hex_c5.Thm_Renaud2019_Parisian_Bridges_positiveDiscountScaleExists
import Theorems.hex_eb.hex_9d.Thm_Renaud2019_Parisian_Bridges_scaleMonotoneContinuous
import Theorems.hex_f9.hex_77.Thm_Renaud2019_Parisian_Bridges_parisianVolterraAtHigherRate
import Theorems.hex_2e.hex_3e.Thm_Renaud2019_Parisian_Bridges_causalWindowCandidate
import Theorems.hex_49.hex_86.Thm_Renaud2019_Parisian_Bridges_expectedUpperRenewal
import Theorems.hex_db.hex_34.Thm_Renaud2019_Parisian_Bridges_upperKernelMassBound
import Theorems.hex_4e.hex_b6.Thm_Renaud2019_Parisian_Bridges_upperKernelNonnegative
import Theorems.hex_b7.hex_8a.Thm_Renaud2019_Parisian_Bridges_boundedWindowKernelUnique
import Theorems.hex_e9.hex_1b.Thm_Noba2018_Periodic_Bridges_positive_root_and_scale_transform_domain

open MeasureTheory ProbabilityTheory Filter Set AvramDividend.Classical Renaud2019.Parisian
open scoped NNReal ENNReal Topology
noncomputable section

open scoped Classical in
theorem solution {Ω : Type*} [mΩ : MeasurableSpace Ω] {P : Measure Ω}
    {𝓕 : Filtration ℝ≥0 mΩ} (L : SpectrallyNegativeLevy P 𝓕) (hL : UsualRiskModel L)
    (p q : ℝ) (hp : 0 < p) (hq : 0 ≤ q) (W : ℝ → ℝ) (hW : IsScaleFunction L q W) :
    ∀ x a : ℝ, x ≤ a → 0 ≤ a →
      killedUpValue L p q x a =
        ENNReal.ofReal (parisianScale L p q W x / parisianScale L p q W a) := by
  classical
  intro x a hxa ha
  let r := p+q
  let θ := phi L r
  let Z := parisianScale L p q W
  let E (y : ℝ) := Real.exp (-θ*(a-y))
  have hr : 0 < r := add_pos_of_pos_of_nonneg hp hq
  obtain ⟨U,hU,hmU⟩ := Bridges.positiveDiscountScaleExists L hL r hr
  obtain ⟨V,hV,hmV⟩ := Bridges.positiveDiscountScaleExists L hL (r+1) (by linarith)
  obtain ⟨hθ,hroot,hZc,hZm,hZp,hZneg⟩ := Bridges.scaleMonotoneContinuous L hL p q hp hq W hW
  have hn : Noba2018.Periodic.RiskModel L := by
    refine ⟨hL.1, ⟨?_⟩, hL.2.2⟩
    intro t
    rw [Filtration.rightCont_eq_of_neBot_nhdsGT, hL.2.1 t, iInf_subtype]
    exact le_rfl
  have hD (s : ℝ) (hs : θ<s) : r < L.ψ s :=
    ((Noba2018.Periodic.Bridges.positive_root_and_scale_transform_domain L hn r hr).2.2 s
      (hθ.le.trans hs.le)).mp hs
  have hVolt := Bridges.parisianVolterraAtHigherRate L p q hp W U hW hU hθ.le hroot hD hZc.continuousOn
  have hUn (y : ℝ) : 0 ≤ U y := by
    by_cases h : 0 ≤ y
    · exact hU.2.1 y h
    · rw [hU.1 y (lt_of_not_ge h)]
  have hUm : Monotone U := by
    intro u v huv
    by_cases h : 0 ≤ u
    · exact hU.2.2.2.1 h (h.trans huv) huv
    · rw [hU.1 u (lt_of_not_ge h)]
      exact hUn v
  let μ := (volume : Measure ℝ).restrict (Icc 0 a)
  letI : IsFiniteMeasure μ := ⟨by
    rw [show μ = volume.restrict (Icc 0 a) from rfl, Measure.restrict_apply_univ]
    exact isCompact_Icc.measure_lt_top⟩
  have hi (y : ℝ) (hy : y ≤ a) : IntegrableOn (fun z => U (y-z)*Z z) (Icc 0 a) := by
    change Integrable (fun z => U (y-z)*Z z) μ
    apply Integrable.of_mem_Icc (0:ℝ) (U a*Z a)
      ((hmU.comp (measurable_const.sub measurable_id)).mul hZc.measurable).aemeasurable
    filter_upwards [ae_restrict_mem (μ := volume) measurableSet_Icc] with z hz
    change 0 ≤ U (y-z)*Z z ∧ U (y-z)*Z z ≤ U a*Z a
    exact ⟨mul_nonneg (hUn _) (hZp z).le,
      mul_le_mul (hUm (by linarith [hz.1])) (hZm hz.2) (hZp z).le (hUn a)⟩
  have hCa := Bridges.causalWindowCandidate Z U p θ a ha (hZp a).ne' hU.1 hVolt
    (fun z hz => hZneg z hz.le) hi
  obtain ⟨F,hF,hF1,hEq,hE⟩ :=
    Bridges.expectedUpperRenewal L hL p q a hp hq ha U V hU hV hmU
  let k (y z : ℝ) : ℝ := p*(E y*U (a-z)-U (y-z))
  let C := 1-Real.exp (-θ*a)
  let v (z : ℝ) := Z z/Z a
  have hk (y : ℝ) (hy : y ≤ a) (z : ℝ) (hz : z ∈ Icc 0 a) :
      0 ≤ E y*U (a-z)-U (y-z) :=
    Bridges.upperKernelNonnegative L hL r hr U V hU hV a y z hy hz.2
  have hkm (y : ℝ) (_ : y ≤ a) : Measurable (k y) :=
    measurable_const.mul ((measurable_const.mul (hmU.comp (measurable_const.sub measurable_id))).sub
      (hmU.comp (measurable_const.sub measurable_id)))
  have he (y : ℝ) (hy : y ≤ a) : E y ≤ 1 :=
    Real.exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hθ.le) (sub_nonneg.mpr hy))
  have hkCap (y : ℝ) (hy : y ≤ a) : (∫⁻ z in Icc (0:ℝ) a, ENNReal.ofReal (k y z)) < ⊤ := by
    have H : (∫⁻ z, ENNReal.ofReal (k y z) ∂μ) ≤ ∫⁻ _ : ℝ, ENNReal.ofReal (p*U a) ∂μ := by
      apply lintegral_mono_ae
      filter_upwards [ae_restrict_mem (μ := volume) measurableSet_Icc] with z hz
      apply ENNReal.ofReal_le_ofReal
      unfold k
      apply mul_le_mul_of_nonneg_left _ hp.le
      exact (sub_le_self _ (hUn _)).trans ((mul_le_mul_of_nonneg_right (he y hy) (hUn _)).trans
        (by simpa only [one_mul] using hUm (by linarith [hz.1] : a-z ≤ a)))
    exact H.trans_lt (by simp [lintegral_const, ENNReal.mul_lt_top ENNReal.ofReal_lt_top (measure_lt_top μ univ)])
  have hC0 : 0 ≤ C := sub_nonneg.mpr (by simpa [C,E] using he 0 ha)
  have hC1 : C < 1 := by unfold C; linarith [Real.exp_pos (-θ*a)]
  have hmK (y : ℝ) : Measurable (fun z : ℝ => ENNReal.ofReal (E y*U (a-z)-U (y-z))) :=
    ((measurable_const.mul (hmU.comp (measurable_const.sub measurable_id))).sub
      (hmU.comp (measurable_const.sub measurable_id))).ennreal_ofReal
  have hCm (y : ℝ) (hy : y ∈ Icc 0 a) :
      (∫⁻ z in Icc (0:ℝ) a, ENNReal.ofReal (k y z)) ≤ ENNReal.ofReal C := by
    have H := Bridges.upperKernelMassBound L hL r p hr hp.le
      (show p ≤ r by dsimp [r]; linarith) U V hU hV hmU a y ha hy.1 hy.2
    change ENNReal.ofReal p * (∫⁻ z, ENNReal.ofReal (E y*U (a-z)-U (y-z)) ∂μ) ≤
      ENNReal.ofReal C at H
    rw [← lintegral_const_mul _ (hmK y)] at H
    simpa only [k,ENNReal.ofReal_mul hp.le] using H
  have hEF (y : ℝ) (hy : y ≤ a) :
      F y = ENNReal.ofReal (E y)+(∫⁻ z in Icc (0:ℝ) a, ENNReal.ofReal (k y z)*F z) := by
    have H := hE y hy
    change F y = ENNReal.ofReal (E y)+ENNReal.ofReal p*
      (∫⁻ z, ENNReal.ofReal (E y*U (a-z)-U (y-z))*F z ∂μ) at H
    have HH : Measurable (fun z => ENNReal.ofReal (E y*U (a-z)-U (y-z))*F z) :=
      (hmK y).mul hF
    rw [← lintegral_const_mul _ HH] at H
    simpa only [k,ENNReal.ofReal_mul hp.le,mul_assoc] using H
  have hEV (y : ℝ) (hy : y ≤ a) : v y = E y+∫ z in Icc (0:ℝ) a,k y z*v z := by
    have H : (fun z => k y z*v z) = fun z => p*((E y*U (a-z)-U (y-z))*(Z z/Z a)) := by
      funext z; unfold k v; ring
    rw [H,integral_const_mul]
    exact hCa y hy
  rw [← hEq x hxa]
  exact Bridges.boundedWindowKernelUnique a ha k E hkm
    (fun y hy z hz => mul_nonneg hp.le (hk y hy z hz)) (fun _ _ => Real.exp_nonneg _)
    C hC0 hC1 hkCap hCm F v hF (hZc.measurable.div_const _) hF1
    (fun y _ => div_nonneg (hZp y).le (hZp a).le)
    (fun y hy => (div_le_one (hZp a)).2 (hZm hy)) hEF hEV x hxa
