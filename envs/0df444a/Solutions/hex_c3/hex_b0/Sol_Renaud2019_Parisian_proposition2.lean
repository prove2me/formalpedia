-- Prove2me | solution 1 for Renaud2019.Parisian.proposition2
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-09T02:30:41.96123+00:00
-- url     : https://prove2.me/submissions/d0a51cac-6856-4586-874f-9c45728e3620

import Definitions.hex_52.hex_ce.Def_Renaud2019_Parisian_Model
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Theorems.hex_c1.hex_d6.Thm_Renaud2019_Parisian_logconvex_derivatives
import Theorems.hex_6f.hex_5a.Thm_Renaud2019_Parisian_Bridges_secondScaleBasic
import Theorems.hex_a2.hex_ad.Thm_Renaud2019_Parisian_Bridges_coerciveBarrierComparison
import Theorems.hex_e1.hex_ef.Thm_Renaud2019_Parisian_Bridges_convexDerivativeBoundaryCriterion
import Theorems.hex_5b.hex_e0.Thm_Renaud2019_Parisian_Bridges_originThresholdCases
import Theorems.hex_bd.hex_10.Thm_Renaud2019_Parisian_Bridges_m11OriginData

open MeasureTheory ProbabilityTheory Filter Set AvramDividend.Classical Renaud2019.Parisian
open scoped NNReal ENNReal Topology
noncomputable section
set_option autoImplicit false

theorem solution {Ω : Type*} [mΩ : MeasurableSpace Ω]
    {P : Measure Ω} {𝓕 : Filtration ℝ≥0 mΩ}
    (L : SpectrallyNegativeLevy P 𝓕) (hL : UsualRiskModel L)
    (p q : ℝ) (hp : 0 < p) (hq : 0 ≤ q)
    (W : ℝ → ℝ) (hW : IsScaleFunction L q W)
    (hpositiveRoot : 0 < Renaud2019.Parisian.phi L q) (hlc : LogConvexTail L) :
    let b := parisianBarrier L p q W
    let θ := Renaud2019.Parisian.phi L (p+q)
    let g := parisianDeriv L p q W
    IsGreatest (parisianMinimisers L p q W) b ∧
    0 ≤ b ∧ b ≤ Renaud2019.Parisian.classicalBarrier W ∧
    (0 < b ↔ ((θ*g 0/p : ℝ) : EReal) < derivZeroPlus W) ∧
    (0 < b ↔
      (0 < L.σ ∧ θ^2/p < 2/L.σ^2) ∨
      (L.σ = 0 ∧ L.ν (Iio (0 : ℝ)) = ⊤) ∨
      (L.σ = 0 ∧ L.ν (Iio (0 : ℝ)) < ⊤ ∧
        L.drift*θ/p*(θ-p/L.drift) <
          (q+(L.ν (Iio (0 : ℝ))).toReal)/L.drift)) := by
  obtain ⟨hGauss,hInf,hFinite⟩ := Bridges.m11OriginData L hL q hq W hW hpositiveRoot hlc
  let b := parisianBarrier L p q W
  let θ := Renaud2019.Parisian.phi L (p+q)
  let Z := parisianScale L p q W
  let g := parisianDeriv L p q W
  obtain ⟨hC,_,_,hSC,hgC,hgTop,hcGreat,hgAbove⟩ :=
    logconvex_derivatives L hL p q hp hq W hW hpositiveRoot hlc
  obtain ⟨hBgreat,hB0,hBcmp⟩ := Bridges.coerciveBarrierComparison g (Renaud2019.Parisian.classicalBarrier W)
    hcGreat.1.1 hgC hgTop hSC hgAbove
  have hb : 0 ≤ b := hB0
  have hbM : IsMinOn g (Ici 0) b := fun x hx => hBgreat.1.2 x hx
  obtain ⟨_,_,_,hZNeg,_,hZD⟩ := Bridges.secondScaleBasic L hL p q hp hq W hW
  have hD (x : ℝ) (hx : 0 < x) : HasDerivAt g (θ*g x-p*deriv W x) x := by
    have hWder : DifferentiableAt ℝ W x :=
      (hC.differentiableOn (by norm_num) x hx).differentiableAt (Ioi_mem_nhds hx)
    exact ((hZD x hx).const_mul θ).sub (hWder.hasDerivAt.const_mul p)
  have hFirst := Bridges.convexDerivativeBoundaryCriterion g (deriv W) θ p b hp hb hgC hD hSC hbM
  have hZero : g 0 = θ-p*W 0 := by
    change θ*Z 0-p*W 0 = _
    rw [show Z 0 = Real.exp (θ*0) from hZNeg 0 le_rfl]
    simp
  have hCases := Bridges.originThresholdCases θ p q L.σ L.drift (W 0) (L.ν (Iio 0))
    (derivZeroPlus W) hp L.σ_nonneg hGauss hInf hFinite
  refine ⟨hBgreat,hb,hBcmp,hFirst,?_⟩
  exact hFirst.trans (by rw [hZero]; exact hCases)
