-- Prove2me | solution 1 for Renaud2019.Parisian.second_scale_identities
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-09T02:20:53.122613+00:00
-- url     : https://prove2.me/submissions/3aafae98-ddd6-4d72-bb5a-d21dfe38ef4f

import Definitions.hex_52.hex_ce.Def_Renaud2019_Parisian_Model
import Theorems.hex_6f.hex_5a.Thm_Renaud2019_Parisian_Bridges_secondScaleBasic
import Theorems.hex_9d.hex_4c.Thm_Renaud2019_Parisian_Bridges_secondScaleOrderBoundary
import Theorems.hex_e4.hex_9f.Thm_Renaud2019_Parisian_Bridges_shiftedWeightedDifferentiable
import Theorems.hex_b4.hex_d2.Thm_Renaud2019_Parisian_Bridges_shiftedWeightedAbsoluteContinuous
import Theorems.hex_91.hex_21.Thm_Renaud2019_Parisian_Bridges_shiftedPrimitiveAbsoluteContinuity
import Theorems.hex_72.hex_a1.Thm_Renaud2019_Parisian_Bridges_strictWeightedScore
import Theorems.hex_8e.hex_02.Thm_Renaud2019_Parisian_Bridges_bvVolterraAllDiscounts
import Theorems.hex_77.hex_e4.Thm_Renaud2019_Parisian_Bridges_zeroScaleNoFlat
import Theorems.hex_96.hex_eb.Thm_Noba2018_Periodic_Bridges_boundedActualOrigin
import Theorems.hex_e9.hex_1b.Thm_Noba2018_Periodic_Bridges_positive_root_and_scale_transform_domain
import Theorems.hex_09.hex_74.Thm_Noba2018_Periodic_Bridges_scaleUnboundedFromPole
import Theorems.hex_a5.hex_ad.Thm_Kyprianou_Ch08_StageB_source_result81_convex_root_bridge
import Theorems.hex_3e.hex_c0.Thm_AvramDividend_Classical_levy_laplace_exponent_convexOn_nonnegative
import Theorems.hex_1f.hex_a2.Thm_AvramDividend_Classical_levy_laplace_exponent_continuousOn_nonnegative
import Theorems.hex_b3.hex_b0.Thm_AvramDividend_Classical_avram_wave4_01_unbounded_variation_C1_without_standing
import Theorems.hex_8b.hex_23.Thm_AvramDividend_Classical_scaleFunction_contDiff_one_of_unbounded_variation_nonpositive_q
import Theorems.hex_a0.hex_1f.Thm_AvramDividend_Classical_chat07_scale_weighted_deriv_integrable_positive_halfline
import Mathlib.Analysis.Calculus.ContDiff.Deriv

open MeasureTheory ProbabilityTheory Filter Set AvramDividend.Classical Renaud2019.Parisian
open scoped NNReal ENNReal Topology
noncomputable section
set_option autoImplicit false

theorem solution {Ω : Type*} [mΩ : MeasurableSpace Ω]
    {P : Measure Ω} {𝓕 : Filtration ℝ≥0 mΩ}
    (L : SpectrallyNegativeLevy P 𝓕) (hL : UsualRiskModel L)
    (p q : ℝ) (hp : 0 < p) (hq : 0 ≤ q)
    (W : ℝ → ℝ) (hW : IsScaleFunction L q W) :
    let θ := phi L (p+q)
    let Z := parisianScale L p q W
    let g := parisianDeriv L p q W
    0 < θ ∧ L.ψ θ = p+q ∧ phi L q < θ ∧
    (∀ x ≤ 0, Z x = Real.exp (θ*x)) ∧
    (∀ x : ℝ, Z x = p*(∫ y in Ioi (0 : ℝ), Real.exp (-θ*y)*W (x+y))) ∧
    (∀ x > 0, HasDerivAt Z (g x) x ∧
      g x = p*(∫ y in Ioi (0 : ℝ), Real.exp (-θ*y)*deriv W (x+y))) ∧
    HasDerivWithinAt Z (θ-p*W 0) (Ici 0) 0 ∧
    Continuous Z ∧ Monotone Z ∧ (∀ x : ℝ, 0 < Z x) ∧ (∀ x ≥ 0, 0 < g x) := by
  let θ := phi L (p+q)
  let Z := parisianScale L p q W
  let g := parisianDeriv L p q W
  obtain ⟨hθ,hθpq,hLt,hZneg,hZint,hZder⟩ := Bridges.secondScaleBasic L hL p q hp hq W hW
  have hθq : q < L.ψ θ := by change L.ψ θ = p+q at hθpq; rw [hθpq]; linarith
  have hI : IntegrableOn (fun y : ℝ => Real.exp (-θ*y)*W y) (Ioi 0) :=
    by simpa only [neg_mul] using (hW.2.2.2.2 θ hθ.le hθq).1
  have hMon : Monotone W := by
    intro a b hab
    by_cases ha : 0 ≤ a
    · exact hW.2.2.2.1 ha (ha.trans hab) hab
    · rw [hW.1 a (lt_of_not_ge ha)]
      by_cases hb : 0 ≤ b
      · exact hW.2.1 b hb
      · rw [hW.1 b (lt_of_not_ge hb)]
  have hPosForm (x : ℝ) (hx : 0 ≤ x) : Z x = Real.exp (θ*x)-
      p*(∫ y in (0 : ℝ)..x, Real.exp (θ*(x-y))*W y) := by
    unfold Z parisianScale secondScale
    rw [if_pos hx,AvramDividend.Penalty2015.exponentialScale,if_neg (not_lt_of_ge hx),hθpq]
    ring
  obtain ⟨hZ0,hZc,hZm,hZp⟩ := Bridges.secondScaleOrderBoundary W Z p θ hp hθ hMon
    hW.2.2.1 hI hZneg hPosForm hZint hZder
  have hn : Noba2018.Periodic.RiskModel L := by
    refine ⟨hL.1, ⟨?_⟩, hL.2.2⟩
    intro t
    rw [Filtration.rightCont_eq_of_neBot_nhdsGT, hL.2.1 t, iInf_subtype]
    exact le_rfl
  have h0 : L.ψ 0 = 0 := by simp [SpectrallyNegativeLevy.ψ,laplaceExponent]
  have hUnbd (k : ℝ) : ∃ t : ℝ, 0 < t ∧ k < L.ψ t := by
    let r := max k 1 + 1
    have hr : 0 < r := by dsimp [r]; linarith [le_max_right k (1 : ℝ)]
    obtain ⟨hR,hp',_⟩ := Noba2018.Periodic.Bridges.positive_root_and_scale_transform_domain L hn r hr
    refine ⟨_,hR,?_⟩
    rw [hp'.1.2]
    dsimp [r]
    linarith [le_max_left k (1 : ℝ)]
  have hCψ := levy_laplace_exponent_continuousOn_nonnegative L
  obtain ⟨hGroot,hDom⟩ := Kyprianou.Ch08.StageB.source_result81_convex_root_bridge
    L.ψ h0 (levy_laplace_exponent_convexOn_nonnegative L) (hCψ.mono Ioi_subset_Ici_self) hUnbd q hq
  let α := phi L q
  have hDom' (a : ℝ) (ha : α < a) : q < L.ψ a :=
    (hDom a (hGroot.2.1.1.trans ha.le)).mp ha
  have hLarge : ∃ t : ℝ, 0 ≤ t ∧ ∀ s ≥ t, q < L.ψ s :=
    ⟨θ,hθ.le,fun s hs => hDom' s (hLt.trans_le hs)⟩
  have hNonflat (hα : α ≤ 0) : ∀ x ≥ 0, ∃ t, x < t ∧ W x < W t := by
    have he : α = 0 := le_antisymm hα hGroot.2.1.1
    have heq : q = 0 := by
      have H := hGroot.2.1.2
      change L.ψ α = q at H
      rw [he,h0] at H
      exact H.symm
    subst q
    exact Bridges.zeroScaleNoFlat L hn W hW hLarge
  have hIntDer : ∀ x ≥ (0 : ℝ),
      (∫ y in Ioi (0 : ℝ), Real.exp (-θ*y)*deriv W (x+y)) =
        θ*(∫ y in Ioi (0 : ℝ), Real.exp (-θ*y)*W (x+y))-W x := by
    by_cases hBV : L.BoundedVariation
    · have hd : 0 < L.drift := lt_of_not_ge (fun h => hL.1 ⟨hBV,Or.inl h⟩)
      obtain ⟨hJ,hEq⟩ := Bridges.bvVolterraAllDiscounts L hn q hLarge W hW hBV
      have hw0 := Noba2018.Periodic.Bridges.boundedActualOrigin L hn q W hW hBV
      have hAC := Bridges.shiftedPrimitiveAbsoluteContinuity W
        (fun x => q*W x+(∫ y in Iio (0 : ℝ), W x-W (x+y) ∂L.ν)) L.drift 1
      have hR (x : ℝ) (hx : 0 ≤ x) (b : ℝ) (hb : 0 ≤ b) :=
        hAC x hd.ne' hx hJ (fun t ht => by
          rcases ht.eq_or_lt with he | hp'
          · rw [←he,hw0]
            simp [hd.ne']
          · exact hEq t hp') b hb
      exact fun x hx => (Bridges.shiftedWeightedAbsoluteContinuous W θ hθ.le
        hW.2.1 hMon hI hR x hx).2
    · have hCS : ContDiffOn ℝ 1 W (Ioi 0) := by
        rcases hq.eq_or_lt with he | hp'
        · exact scaleFunction_contDiff_one_of_unbounded_variation_nonpositive_q L q he.ge W hW hBV
        · exact avram_wave4_01_unbounded_variation_C1_without_standing L q hp' W hW hBV
      have hd (x : ℝ) (hx : 0 < x) : DifferentiableAt ℝ W x :=
        (hCS.differentiableOn (by norm_num) x hx).differentiableAt (Ioi_mem_nhds hx)
      have hID : IntegrableOn (fun y : ℝ => Real.exp (-θ*y)*deriv W y) (Ioi 0) := by
        simpa only [neg_mul] using chat07_scale_weighted_deriv_integrable_positive_halfline L q W hW θ hθ.le hθq
      exact fun x hx => (Bridges.shiftedWeightedDifferentiable W θ hθ.le hW.2.1
        hW.2.2.2.1 hW.2.2.1 hd hI hID x hx).2
  refine ⟨hθ,hθpq,hLt,hZneg,hZint,?_,hZ0,hZc,hZm,hZp,?_⟩
  · intro x hx
    refine ⟨hZder x hx,?_⟩
    change θ*Z x-p*W x = _
    rw [hIntDer x hx.le,show Z x = _ from hZint x]
    ring
  · intro x hx
    have hMx : MeasurePreserving (fun y : ℝ => y+x) volume volume :=
      ⟨(continuous_id.add continuous_const).measurable,by rw [map_add_right_eq_self]⟩
    have hS : (fun y : ℝ => y+x) ⁻¹' Ioi x = Ioi 0 := by ext y; simp
    have hTmp := (MeasurePreserving.integrableOn_comp_preimage hMx
      (Homeomorph.addRight x).measurableEmbedding).2 (hI.mono_set (Ioi_subset_Ioi hx))
    have hInt : IntegrableOn (fun y : ℝ => Real.exp (-θ*y)*W (x+y)) (Ioi 0) := by
      have HH : IntegrableOn (fun y : ℝ => Real.exp (-θ*(y+x))*W (y+x)) (Ioi 0) := by
        simpa only [hS, Function.comp_def] using hTmp
      have Heq : (fun y : ℝ => Real.exp (-θ*y)*W (x+y)) =
          fun y => Real.exp (θ*x)*(Real.exp (-θ*(y+x))*W (y+x)) := by
        funext y
        rw [←mul_assoc,←Real.exp_add,add_comm y x]
        congr 2
        ring
      rw [Heq]
      exact HH.const_mul _
    have hs : ∃ t, x < t ∧ W x < W t := by
      by_cases hα : 0 < α
      · have hc : ContinuousWithinAt L.ψ (Ioi α) α := (hCψ α hGroot.2.1.1).mono
          (fun y hy => hGroot.2.1.1.trans (le_of_lt (show α < y from hy)))
        have hψ : Tendsto L.ψ (𝓝[>] α) (𝓝 q) := hGroot.2.1.2 ▸ hc
        obtain ⟨y,hy,hxy⟩ := Noba2018.Periodic.Bridges.scaleUnboundedFromPole L.ψ W q α (W x)
          hα (hW.2.1 x hx) hψ hDom' (fun t ht => by
            simpa only [neg_mul] using hW.2.2.2.2 t (hα.le.trans ht.le) (hDom' t ht))
        exact ⟨y,lt_of_not_ge (fun h => hxy.not_ge (hMon h)),hxy⟩
      · exact hNonflat (le_of_not_gt hα) x hx
    change 0 < θ*Z x-p*W x
    exact Bridges.strictWeightedScore W Z p θ x hp hθ hx hW.2.2.2.1 hInt (hZint x) hs
