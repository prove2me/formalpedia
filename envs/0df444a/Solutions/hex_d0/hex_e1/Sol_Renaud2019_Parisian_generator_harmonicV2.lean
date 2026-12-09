-- Prove2me | solution 1 for Renaud2019.Parisian.generator_harmonicV2
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-09T02:45:14.513757+00:00
-- url     : https://prove2.me/submissions/5b9ec813-6960-44b0-8dfd-8ae597dea744

import Theorems.hex_79.hex_9d.Thm_Renaud2019_Parisian_Bridges_profileRegularity
import Theorems.hex_f6.hex_d1.Thm_Renaud2019_Parisian_Bridges_gaussianRightScale
import Theorems.hex_94.hex_a7.Thm_Renaud2019_Parisian_Bridges_profileOriginHamiltonian
import Theorems.hex_eb.hex_0c.Thm_Renaud2019_Parisian_Bridges_originJumpResidualIntegrable
import Theorems.hex_2e.hex_30.Thm_Renaud2019_Parisian_Bridges_generatorResidualTransfer
import Theorems.hex_a9.hex_62.Thm_Renaud2019_Parisian_Bridges_barrierProfileNonnegative
import Theorems.hex_8a.hex_2d.Thm_Renaud2019_Parisian_Bridges_barrierProfileGradient
import Theorems.hex_ef.hex_d2.Thm_Renaud2019_Parisian_Bridges_barrierProfileSecondFit
import Theorems.hex_f0.hex_61.Thm_Renaud2019_Parisian_Bridges_generatorThroughBarrierOfScaleHarmonic
import Theorems.hex_91.hex_34.Thm_Renaud2019_Parisian_Bridges_positiveScaleHarmonic
import Theorems.hex_a5.hex_4a.Thm_Renaud2019_Parisian_Bridges_affineProfileGeneratorIntegrable
import Theorems.hex_a3.hex_4e.Thm_Renaud2019_Parisian_Bridges_killedGeneratorNegative
import Theorems.hex_f0.hex_6d.Thm_Renaud2019_Parisian_second_scale_identities
import Theorems.hex_c1.hex_d6.Thm_Renaud2019_Parisian_logconvex_derivatives
import Theorems.hex_c3.hex_b0.Thm_Renaud2019_Parisian_proposition2
import Theorems.hex_96.hex_eb.Thm_Noba2018_Periodic_Bridges_boundedActualOrigin
import Theorems.hex_73.hex_23.Thm_AvramDividend_Classical_unbounded_scale_zero_origin_nonnegative_discount
import Theorems.hex_10.hex_f6.Thm_AvramDividend_Classical_levyWeight_integrable
import Theorems.hex_4f.hex_44.Thm_AvramDividend_Classical_levy_exponential_generatorIntegrable_of_moment
import Theorems.hex_f4.hex_64.Thm_AvramDividend_Classical_levy_generatorIntegrable_const_mul
import Mathlib.Analysis.Calculus.LocalExtr.Basic

open MeasureTheory ProbabilityTheory Filter Set AvramDividend.Classical Renaud2019.Parisian
open scoped NNReal ENNReal Topology
noncomputable section

open scoped Classical in
theorem solution {Ω : Type*} [mΩ : MeasurableSpace Ω] {P : Measure Ω}
    {𝓕 : Filtration ℝ≥0 mΩ} (L : SpectrallyNegativeLevy P 𝓕) (hL : UsualRiskModel L)
    (p q : ℝ) (hp : 0 < p) (hq : 0 ≤ q)
    (W : ℝ → ℝ) (hW : IsScaleFunction L q W)
    (hpositiveRoot : 0 < phi L q) (hlc : LogConvexTail L) :
    let b := parisianBarrier L p q W
    let f := barrierProfile L p q W b
    (∀ x : ℝ, x < 0 ∨ (0 < x ∧ x ≤ b) → killedGenerator L p q f x = 0) ∧
    (∀ x > 0, 1 ≤ deriv f x) ∧
    VerificationRegular L f ∧ (∀ x : ℝ, 0 ≤ f x) ∧
    ((0 < L.σ ∨ L.BoundedVariation) → killedGenerator L p q f 0 ≤ 0) := by
  classical
  dsimp only
  let θ := phi L (p+q)
  let Z := parisianScale L p q W
  let g := parisianDeriv L p q W
  let b := parisianBarrier L p q W
  let f := barrierProfile L p q W b
  let k := (g b)⁻¹
  obtain ⟨hθ,hψ,_,hZn,_,hZD,hZ0,hZc,hZm,hZp,hgp⟩ :=
    second_scale_identities L hL p q hp hq W hW
  obtain ⟨hWC,_,_,_,_,_,_,_⟩ :=
    logconvex_derivatives L hL p q hp hq W hW hpositiveRoot hlc
  have H := proposition2 L hL p q hp hq W hW hpositiveRoot hlc
  have hb : 0 ≤ b := H.2.1
  have hmin : ∀ t ≥ 0, g b ≤ g t := H.1.1.2
  have hgb : 0 < g b := hgp b hb
  have hZd (x : ℝ) (hx : 0 < x) : HasDerivAt Z (g x) x := (hZD x hx).1
  have hW0 (h : ¬ L.BoundedVariation) : W 0 = 0 :=
    unbounded_scale_zero_origin_nonnegative_discount L h q hq W hW
  have hGau := Bridges.gaussianRightScale L hL q hq W hW hpositiveRoot hlc
  obtain ⟨hfC,hf1,hfNeg,huv,hfG,hneg,hRight,hSecond⟩ :=
    Bridges.profileRegularity L p q W hW b hb hgb hmin hWC hW0
      (fun h => (hGau h).2.2) hZc hZn hZd hZ0
  have hg0 : g 0 = θ-p*W 0 := by
    have hz : Z 0 = 1 := by simpa only [mul_zero,Real.exp_zero] using hZn 0 le_rfl
    change θ*Z 0-p*W 0 = _
    rw [hz,mul_one]
  let d (x : ℝ) := θ*g x-p*deriv W x
  have hd (x : ℝ) (hx : 0 < x) : HasDerivAt g (d x) x :=
    ((hZd x hx).const_mul θ).sub
      (((hWC.differentiableOn (by norm_num) x hx).differentiableAt (Ioi_mem_nhds hx)).hasDerivAt.const_mul p)
  have hdb (hb' : 0 < b) : HasDerivAt g 0 b := by
    have hh : ∀ᶠ y in 𝓝 b, y ∈ Ioi (0:ℝ) := Ioi_mem_nhds hb'
    have hLmin : IsLocalMin g b := hh.mono (fun y hy => hmin y (le_of_lt (mem_Ioi.mp hy)))
    have hd0 := hLmin.hasDerivAt_eq_zero (hd b hb')
    simpa only [hd0] using hd b hb'
  have hGen := Bridges.positiveScaleHarmonic L hL p q hp hq W hW hpositiveRoot hθ.le hψ hWC
  let j (y : ℝ) := Z y/g b
  let jneg (y : ℝ) := k*Real.exp (θ*y)
  have hfit (x : ℝ) (hx : 0 < x) (hxb : x ≤ b) : deriv f x = deriv j x := by
    by_cases h : x < b
    · have he : f =ᶠ[𝓝 x] j := by
        filter_upwards [Iio_mem_nhds h] with y hy
        exact if_pos (le_of_lt (mem_Iio.mp hy))
      exact he.deriv_eq
    · have eq : x=b := le_antisymm hxb (le_of_not_gt h)
      subst x
      obtain ⟨hfb,_,_⟩ := Bridges.barrierProfileSecondFit L p q W b hx hgb hZd (hdb hx)
      have hdj := ((hZd b hx).div_const (g b)).deriv
      rw [show deriv f b = 1 from hfb,show deriv j b = g b/g b from hdj,div_self hgb.ne']
  have hres (x : ℝ) : IntegrableOn (jumpResidual f x) (Iio (0:ℝ)) L.ν := by
    rcases lt_trichotomy x 0 with h|he|h
    · have he : f =ᶠ[𝓝 x] jneg := by
        filter_upwards [Iio_mem_nhds h] with y hy
        exact hneg y (le_of_lt (mem_Iio.mp hy))
      apply Bridges.generatorResidualTransfer L f jneg x (ne_of_lt h)
        (fun y hy => hneg y (hy.trans h.le)) he.deriv_eq
      exact levy_generatorIntegrable_const_mul L (fun y => Real.exp (θ*y)) k x
        (levy_exponential_generatorIntegrable_of_moment L θ x hθ.le (levyWeight_integrable L).integrableOn)
    · subst x
      apply Bridges.originJumpResidualIntegrable L f θ k (g 0/g b) hθ.le _ hneg hRight
      by_cases hBV : L.BoundedVariation
      · exact Or.inl hBV
      · right
        rw [hg0,hW0 hBV,mul_zero,sub_zero,div_eq_mul_inv]
    · by_cases hbX : x ≤ b
      · apply Bridges.generatorResidualTransfer L f j x h.ne'
          (fun y hy => if_pos (hy.trans hbX)) (hfit x h hbX)
        have hI := levy_generatorIntegrable_const_mul L Z k x (hGen x h).1
        have hJ : j = (fun y => k*Z y) := funext (fun y => by simp [j,k,div_eq_mul_inv,mul_comm])
        rwa [hJ]
      · change IntegrableOn (jumpResidual f x) (Iio (0:ℝ)) L.ν
        have hI := Bridges.affineProfileGeneratorIntegrable L p q W b x (lt_of_not_ge hbX) hZc hZm
          (fun y => (hZp y).le) hgb
        exact Integrable.congr hI (Eventually.of_forall (fun z => by
          simp only [jumpResidual,if_neg h.ne',f,b]
          <;> rfl))
  refine ⟨?_,fun x hx => Bridges.barrierProfileGradient L p q W b hb hgb hmin hZd x hx,
    ⟨hfC,hf1,hfNeg,huv,hfG,hres⟩,
    Bridges.barrierProfileNonnegative L p q W b hgb (fun y => (hZp y).le),?_⟩
  · intro x hx
    rcases hx with h|⟨h,hxb⟩
    · exact Bridges.killedGeneratorNegative L f p q θ k hψ (fun y hy => hneg y hy.le) x h
    · apply Bridges.generatorThroughBarrierOfScaleHarmonic L p q W b x h hxb _ (hGen x h).2
      intro he
      subst x
      obtain ⟨_,hfb,hZb⟩ := Bridges.barrierProfileSecondFit L p q W b h hgb hZd (hdb h)
      refine ⟨hfit b h le_rfl,?_⟩
      change iteratedDeriv 2 f b = iteratedDeriv 2 j b
      rw [show iteratedDeriv 2 f b = 0 from hfb,show j = (fun y => k*Z y) from funext (fun y => by simp [j,k,div_eq_mul_inv,mul_comm]),
        iteratedDeriv_const_mul_field,hZb,mul_zero]
  · have hn : Noba2018.Periodic.RiskModel L := by
      refine ⟨hL.1, ⟨?_⟩, hL.2.2⟩
      intro t
      rw [Filtration.rightCont_eq_of_neBot_nhdsGT, hL.2.1 t, iInf_subtype]
      exact le_rfl
    apply Bridges.profileOriginHamiltonian L p q hp W b hgb hθ hψ hg0 hneg hRight
    · intro hBV
      have hd0 : 0 < L.drift := lt_of_not_ge (fun h => hL.1 ⟨hBV,Or.inl h⟩)
      exact ⟨hd0, Noba2018.Periodic.Bridges.boundedActualOrigin L hn q W hW hBV⟩
    · exact fun h => ⟨(hGau h).1,hSecond h⟩
    · intro hσ hB
      by_contra! h
      have hI : θ^2/p < 2/L.σ^2 := (div_lt_iff₀ hp).2 (by simpa only [mul_comm] using h)
      have hb' : 0 < b := H.2.2.2.2.mpr (Or.inl ⟨hσ,hI⟩)
      exact hb'.ne' hB
