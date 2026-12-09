-- Prove2me | solution 1 for Noba2021.Bridges.finiteStrictPositiveJumpExitC1FromSplit
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-09T21:44:41.351134+00:00
-- url     : https://prove2.me/submissions/b01c38d6-141c-4049-9952-cb9c8d1a907e

import Theorems.hex_df.hex_6a.Thm_Noba2021_Bridges_discountedTwoExitOrder
import Definitions.hex_87.hex_70.Def_Kyprianou_Ch01_LevyTripletExponent
import Theorems.hex_f7.hex_ce.Thm_Noba2021_Bridges_completedCoreWithUsualRiskWithChapterEight
import Theorems.hex_6e.hex_7e.Thm_Noba2021_Bridges_finitePositiveCoreIsUnboundedVariation
import Theorems.hex_55.hex_33.Thm_Noba2021_Bridges_negativeCoreScaleResolventBundle
import Theorems.hex_a5.hex_94.Thm_Noba2021_Bridges_classicalCoreHeadExitsC1
import Theorems.hex_90.hex_f5.Thm_Noba2021_Bridges_classicalKilledKernelNonnegative
import Theorems.hex_1b.hex_e1.Thm_Noba2021_Bridges_actualPositiveFirstMarkRenewal
import Theorems.hex_90.hex_27.Thm_Noba2021_Bridges_finiteMarkTwoExitRegularityFromRenewal
import Theorems.hex_72.hex_bd.Thm_Noba2021_Bridges_exitPayoffsMonotone
import Theorems.hex_23.hex_13.Thm_Noba2021_Bridges_exitPayoffIntegrable
import Mathlib
open MeasureTheory ProbabilityTheory Set Filter Noba2021 AvramDividend.Classical
open Kyprianou.Ch08 Kyprianou.Ch08.StageB
open scoped ENNReal NNReal
set_option autoImplicit false

theorem solution {Ω : Type} [mΩ : MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {F : Filtration ℝ≥0 mΩ} (M : Model P F)
    (q a : ℝ) (hq : 0 < q) (ha : 0 < a) (hV : ¬ BV M)
    (hfin : M.ν (Ioi 0) < ⊤) (hpos : 0 < M.ν (Ioi 0))
    (hSplit : let lam := M.ν.restrict (Ioi 0)
    ∃ (Λ Ξ : Type) (mΛ : MeasurableSpace Λ) (mΞ : MeasurableSpace Ξ),
      letI : MeasurableSpace Λ := mΛ
      letI : MeasurableSpace Ξ := mΞ
      ∃ (Q : Measure Λ) (R : Measure Ξ) (Y : ℝ≥0 → Λ → ℝ) (J : ℝ≥0 → Ξ → ℝ)
        (S : LevyKhintchineTriple),
        IsProbabilityMeasure Q ∧ IsProbabilityMeasure R ∧
        IsLevyProcess Y Q ∧ IsLevyProcess J R ∧ (∀ t, Measurable (Y t)) ∧ (∀ t, Measurable (J t)) ∧
        S.levyMeasure=M.ν.restrict (Iio (0:ℝ)) ∧ S.gaussianVariance=M.σ2 ∧
        S.drift=M.γ-(∫ z in Ioi (0:ℝ), (if |z|<1 then z else 0) ∂M.ν) ∧
        (∀ t ξ, charFun (Q.map (Y t)) ξ =
          Complex.exp (((t:ℝ):ℂ)*Kyprianou.Ch01.levyTripleExponent S ξ)) ∧
        P.map (fun ω t => M.X t ω)=
          (Q.prod R).map (fun p : Λ × Ξ => fun t => Y t p.1+J t p.2) ∧
        let τ (ω : Ξ) := firstAbove J 0 ω
        let T (ω : Ξ) : ℝ := (((τ ω).untopD (0:ℝ≥0) : ℝ≥0) : ℝ)
        let L (ω : Ξ) := J ((τ ω).untopD 0) ω
        (∀ᵐ ω ∂ R, τ ω≠⊤ ∧ 0 < T ω ∧ 0 < L ω ∧
          ∀ t : ℝ≥0, (t:WithTop ℝ≥0)<τ ω → J t ω=0) ∧
        AEMeasurable T R ∧ AEMeasurable L R ∧
        R.map (fun ω => (T ω,L ω)) = (expMeasure (lam univ).toReal).prod ((lam univ)⁻¹ • lam)) :
    ContDiffOn ℝ 1 (phiUp M q a) (Ioo 0 a) ∧ ContDiffOn ℝ 1 (phiDown M q a) (Ioo 0 a) := by
  let lam := M.ν.restrict (Ioi (0:ℝ))
  have hLam : lam univ=M.ν (Ioi 0) := Measure.restrict_apply_univ _
  let r : ℝ := (lam univ).toReal
  let μ : Measure ℝ := (lam univ)⁻¹ • lam
  have hr : 0 < r := ENNReal.toReal_pos (hLam ▸ hpos).ne' (hLam ▸ hfin).ne
  letI : IsProbabilityMeasure μ := ⟨by
    change (lam univ)⁻¹*lam univ=1
    exact ENNReal.inv_mul_cancel (hLam ▸ hpos).ne' (hLam ▸ hfin).ne⟩
  obtain ⟨Λ,Ξ,mΛ,mΞ,Q,R,Y,J,S,hQ,hR,hY,hJ,hYm,hJm,hS,hσ,_,hChar,hLaw,hMark,hT,hL,hMarks⟩ :=
    hSplit
  letI : MeasurableSpace Λ := mΛ
  letI : MeasurableSpace Ξ := mΞ
  letI : IsProbabilityMeasure Q := hQ
  letI : IsProbabilityMeasure R := hR
  let τ (w : Ξ) := firstAbove J 0 w
  let T (w : Ξ) : ℝ := NNReal.toReal (WithTop.untopD (0:ℝ≥0) (τ w))
  let L (w : Ξ) := J ((τ w).untopD 0) w
  have hm : ∀ᵐ w ∂ R, let s := (T w).toNNReal
      0 < T w ∧ L w=J s w ∧ 0 < L w ∧ (∀ t < s,J t w=0) := by
    filter_upwards [hMark] with w ⟨ht,hT,hL,hB⟩
    have hs : (T w).toNNReal=(τ w).untopD 0 := Real.toNNReal_coe
    refine ⟨hT,by rw [hs],hL,?_⟩
    intro t ht'
    apply hB t
    obtain ⟨z,hz⟩ := WithTop.ne_top_iff_exists.mp ht
    have he : (τ w).untopD 0=z := by change (firstAbove J 0 w).untopD 0=z; rw [← hz,WithTop.untopD_coe]
    rw [hs,he] at ht'
    rw [← hz,WithTop.coe_lt_coe]
    exact ht'
  obtain ⟨hneg,hVU⟩ := Noba2021.Bridges.finitePositiveCoreIsUnboundedVariation M hV hfin S hS hσ
  obtain ⟨FQ,N,hN,_,_,_,hBV,hRisk,hReg⟩ :=
    Noba2021.Bridges.completedCoreWithUsualRiskWithChapterEight Q Y hY hYm S hneg hVU hChar
  letI : IsProbabilityMeasure Q.completion := ⟨by change Q univ=1; exact measure_univ⟩
  have hqr : 0 < q+r := add_pos hq hr
  obtain ⟨W,hW,hWm,hWc,hWd,hWP,hW₀,hRes⟩ :=
    Noba2021.Bridges.negativeCoreScaleResolventBundle N hReg hRisk hBV (q+r) hqr
  obtain ⟨V,hV,_,_,_,_,_,_⟩ :=
    Noba2021.Bridges.negativeCoreScaleResolventBundle N hReg hRisk hBV ((q+r)+1)
      (add_pos hqr zero_lt_one)
  have hRes' (x : ℝ) (hx : x∈Ioo 0 a) := hRes a x ha hx.1.le hx.2.le
  let U (x : ℝ) := firstAbove (shifted N.X x) a
  let D (x : ℝ) := firstBelow (shifted N.X x) 0
  let u (x : ℝ) := ∫ w, if U x w < D x w then disc (q+r) (U x w) else 0 ∂Q.completion
  let d (x : ℝ) := ∫ w, if D x w < U x w then disc (q+r) (D x w) else 0 ∂Q.completion
  obtain ⟨hu,hd⟩ := Noba2021.Bridges.classicalCoreHeadExitsC1 N hRisk (q+r) 1 a hqr zero_lt_one ha W V
    hW hV hWP hW₀ hWd hWc hRes'
  obtain ⟨hUm,hDm⟩ := Noba2021.Bridges.exitPayoffsMonotone M q a hq.le
  have hPb (i : Bool) (x : ℝ) : (if i then phiUp M q a x else phiDown M q a x)∈Icc (0:ℝ) 1 := by
    let u := firstAbove (fun t w => x+M.X t w) a
    let d := firstBelow (fun t w => x+M.X t w) 0
    let f (w : Ω) := if i then (if u w < d w then disc q (u w) else 0)
      else (if d w < u w then disc q (d w) else 0)
    have hB (w : Ω) : f w∈Icc (0:ℝ) 1 := by
      have hh := (Noba2021.Bridges.discountedTwoExitOrder q hq.le).2.1
      unfold f
      split_ifs <;> first | exact hh _ | norm_num
    have hI : Integrable f P := by
      cases i
      · exact (Noba2021.Bridges.exitPayoffIntegrable M q a x hq.le).2
      · exact (Noba2021.Bridges.exitPayoffIntegrable M q a x hq.le).1
    have hN : (∫ w,f w ∂P)∈Icc (0:ℝ) 1 := by
      refine ⟨integral_nonneg (fun w => (hB w).1),?_⟩
      have hh := integral_mono hI (integrable_const 1) (fun w => (hB w).2)
      simpa only [integral_const,probReal_univ,one_smul] using hh
    cases i <;> exact hN
  apply Noba2021.Bridges.finiteMarkTwoExitRegularityFromRenewal M q a r hq ha μ W u d hWd hWm hWc hW₀ hu hd
  intro x hx
  obtain ⟨κ,hκ,hDen⟩ := hRes' x hx
  have hK (y : ℝ) (hy : y∈Ioo 0 a) := Noba2021.Bridges.classicalKilledKernelNonnegative
    N hRisk (q+r) 1 hqr zero_lt_one W V hW hV hWP hW₀ a x y hx ⟨hy.1.le,hy.2.le⟩
  have hI (i : Bool) (p : ℝ → ℝ) (hpm : Measurable p)
      (hP : p=if i then phiUp M q a else phiDown M q a) :=
    Noba2021.Bridges.actualPositiveFirstMarkRenewal M Q R Y J hY hJ hYm hJm hLaw T L hT hL q a r x hq hr μ hMarks hm
      FQ N hN W hWc κ hκ hDen hK i p hpm (fun z => by rw [hP]; have h := hPb i z; cases i <;> simpa using h) hP
  constructor
  · have H := hI true (phiUp M q a) hUm.measurable rfl
    simpa only [u,U,D,killedIntervalDensity,if_true] using H
  · have H := hI false (phiDown M q a) hDm.measurable rfl
    simpa only [d,D,U,killedIntervalDensity,Bool.false_eq_true,if_false] using H
