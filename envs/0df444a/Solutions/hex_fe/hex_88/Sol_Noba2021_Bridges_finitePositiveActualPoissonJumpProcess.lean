-- Prove2me | solution 1 for Noba2021.Bridges.finitePositiveActualPoissonJumpProcess
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-09T21:39:17.735877+00:00
-- url     : https://prove2.me/submissions/020fe484-7235-4a6e-bbe3-2f7c28219aa6

import Definitions.hex_6c.hex_32.Def_Noba2021_DoubleBarrier_Model
import Theorems.hex_6a.hex_78.Thm_Noba2021_Bridges_finitePositiveSimplePoissonReference
import Theorems.hex_49.hex_40.Thm_Noba2021_Bridges_finitePositivePoissonLevyProcess
import Theorems.hex_29.hex_1d.Thm_Noba2021_Bridges_finiteSimplePoissonMarkedCounts
import Theorems.hex_98.hex_a9.Thm_Noba2021_Bridges_positivePoissonIntegralMapTime
import Theorems.hex_37.hex_92.Thm_Noba2021_Bridges_firstPositivePoissonAtomPath
import Theorems.hex_91.hex_14.Thm_Noba2021_Bridges_finitePositiveFirstMarkedLaw
import Mathlib
open MeasureTheory ProbabilityTheory Set Filter Noba2021
open scoped ENNReal NNReal
set_option autoImplicit false

theorem solution (ν : Measure ℝ) (hν : ν (Ioi 0)<⊤) (hν₀ : 0<ν (Ioi 0)) :
    let lam := ν.restrict (Ioi 0)
    ∃ (Ω : Type) (mΩ : MeasurableSpace Ω),
      letI : MeasurableSpace Ω := mΩ
      ∃ (Q : Measure Ω) (J : ℝ≥0 → Ω → ℝ), IsProbabilityMeasure Q ∧
        IsLevyProcess J Q ∧ (∀ t, Measurable (J t)) ∧
        (∀ t ξ, charFun (Q.map (J t)) ξ = Complex.exp
          (((t:ℝ):ℂ)*(∫ z in Ioi (0:ℝ), Complex.exp (Complex.I*((ξ*z:ℝ):ℂ))-1 ∂ν))) ∧
        let τ (ω : Ω) := firstAbove J 0 ω
        let T (ω : Ω) : ℝ := (((τ ω).untopD (0:ℝ≥0) : ℝ≥0) : ℝ)
        let L (ω : Ω) := J ((τ ω).untopD 0) ω
        (∀ᵐ ω ∂Q, τ ω≠⊤ ∧ 0<T ω ∧ 0<L ω ∧
          ∀ t : ℝ≥0, (t:WithTop ℝ≥0)<τ ω → J t ω=0) ∧
        AEMeasurable T Q ∧ AEMeasurable L Q ∧
        Q.map (fun ω => (T ω,L ω)) = (expMeasure (lam univ).toReal).prod ((lam univ)⁻¹ • lam) := by
  dsimp only
  let lam := ν.restrict (Ioi (0:ℝ))
  obtain ⟨Ω,mΩ,Q,hQ,hFin,N,K,hKN,hNm,hPRM,hPath⟩ :=
    Noba2021.Bridges.finitePositiveSimplePoissonReference ν hν
  letI : MeasurableSpace Ω := mΩ
  letI : IsProbabilityMeasure Q := hQ
  letI : IsFiniteMeasure lam := hFin
  have hLam : 0<lam univ := by simpa [lam] using hν₀
  let J (t : ℝ≥0) (ω : Ω) := ∫ z in Ioc (0:ℝ) (t:ℝ) ×ˢ Ioi (0:ℝ), z.2 ∂K.N ω
  let C (ω : Ω) (t : ℝ≥0) (B : Set ℝ) := ⌊(N ω (Ioc 0 t ×ˢ B)).toReal⌋₊
  obtain ⟨hJ,hJm,hCh⟩ := Noba2021.Bridges.finitePositivePoissonLevyProcess Q lam
    (measure_lt_top lam _) K
  have hJc (t : ℝ≥0) (ξ : ℝ) : charFun (Q.map (J t)) ξ = Complex.exp
      (((t:ℝ):ℂ)*(∫ z in Ioi (0:ℝ), Complex.exp (Complex.I*((ξ*z:ℝ):ℂ))-1 ∂ν)) := by
    have H := hCh t ξ
    simpa only [lam,Measure.restrict_restrict measurableSet_Ioi,inter_self] using H
  have hPPP := Noba2021.Bridges.finiteSimplePoissonMarkedCounts Q lam N hPRM (hPath.mono fun ω ho => by
    obtain ⟨A,hP,hS,hL,hA⟩ := ho
    exact ⟨A,hL,hA⟩)
  let σ (ω : Ω) := sInf ((fun t : ℝ≥0 => (t:WithTop ℝ≥0)) '' {t | 0<t ∧ 0<C ω t univ})
  let τ (ω : Ω) := firstAbove J 0 ω
  have hRaw : ∀ᵐ ω ∂Q, σ ω=τ ω ∧
      (σ ω ≠ ⊤ → 0<J ((σ ω).untopD 0) ω ∧ 0<C ω ((σ ω).untopD 0) {J ((σ ω).untopD 0) ω}) ∧
      (∀ t : ℝ≥0, (t:WithTop ℝ≥0)<τ ω → J t ω=0) := by
    filter_upwards [hPath] with ω ho
    obtain ⟨A,hP,hS,hL,hA⟩ := ho
    have h0 : N ω (Prod.snd ⁻¹' (Ioi (0:ℝ))ᶜ)=0 := by
      rw [hA]
      apply (Measure.sum_apply_eq_zero' (measurable_snd (measurableSet_Ioi.compl))).2
      intro p
      rw [Measure.dirac_apply]
      exact indicator_of_notMem (show p.val ∉ Prod.snd ⁻¹' (Ioi (0:ℝ))ᶜ from
        fun h => h ((hP _ p.2).2)) _
    have hIntegral (t : ℝ≥0) : J t ω = ∫ p in Ioc (0:ℝ≥0) t ×ˢ (univ : Set ℝ), p.2 ∂N ω := by
      change (∫ z in Ioc (0:ℝ) (t:ℝ) ×ˢ Ioi (0:ℝ), z.2 ∂K.N ω)=_
      rw [hKN]
      exact Noba2021.Bridges.positivePoissonIntegralMapTime (N ω) t h0
    have hs : τ ω=sInf ((fun t : ℝ≥0 => (t:WithTop ℝ≥0)) '' {t | 0<t ∧ 0<J t ω}) := by
      unfold τ firstAbove
      congr 1
      ext z
      constructor
      · rintro ⟨s,hs,hh,rfl⟩
        exact ⟨s,⟨hs,hh⟩,rfl⟩
      · rintro ⟨s,⟨hs,hh⟩,rfl⟩
        exact ⟨s,hs,hh,rfl⟩
    have H := Noba2021.Bridges.firstPositivePoissonAtomPath A hP hS hL
    dsimp only at H
    have hC (t : ℝ≥0) (B : Set ℝ) :
        C ω t B=⌊((Measure.sum (fun a : A => Measure.dirac a.val)) (Ioc 0 t ×ˢ B)).toReal⌋₊ := by
      unfold C
      rw [hA]
    have hEq : σ ω=τ ω := by
      unfold σ
      rw [hs]
      simp_rw [hC,hIntegral,hA]
      exact H.1
    refine ⟨hEq,?_,?_⟩
    · intro hn
      obtain ⟨z,hz,hJz,hCz⟩ := H.2.1 (by simpa only [σ,hC] using hn)
      have hZ : J ((σ ω).untopD 0) ω=z := by
        simpa only [σ,hC,hIntegral,hA] using hJz
      rw [hZ]
      exact ⟨hz,by simpa only [σ,hC] using hCz⟩
    · intro t ht
      rw [← hEq] at ht
      simpa only [hIntegral,hA] using H.2.2 t (by simpa only [σ,hC] using ht)
  obtain ⟨hFirst,hT,hMarks,hProd⟩ := Noba2021.Bridges.finitePositiveFirstMarkedLaw Q lam hLam J hJ hJm C hPPP
    (hRaw.mono (fun _ ho => ⟨ho.1,ho.2.1⟩))
  exact ⟨Ω,mΩ,Q,J,hQ,hJ,hJm,hJc,(hFirst.and hRaw).mono (fun _ h => ⟨h.1.1,h.1.2.1,h.1.2.2,h.2.2.2⟩),
    hT,hMarks,hProd⟩
