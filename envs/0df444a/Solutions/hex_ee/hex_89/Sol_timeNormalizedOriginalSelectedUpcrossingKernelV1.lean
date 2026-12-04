-- Prove2me | solution 1 for timeNormalizedOriginalSelectedUpcrossingKernelV1
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-03T22:56:40.227076+00:00
-- url     : https://prove2.me/submissions/39065109-1e94-4706-9cc1-b1987493d8a1

import Definitions.hex_d0.hex_4a.Def_Kyprianou_Ch05_FirstPassageObservables
import Definitions.hex_f5.hex_06.Def_Kyprianou_Ch07_QuintuplePrePassageObservables
import Theorems.hex_0a.hex_77.Thm_strictUpcrossingPositiveOvershootSelectsUniqueTimeV1
import Mathlib.Topology.Instances.NNReal.Lemmas
import Mathlib.Tactic.Linarith
import Theorems.hex_25.hex_f3.Thm_originalQuintupleCrossingSelectedTimeMarginalV1
import Theorems.hex_30.hex_c7.Thm_unitTimeLadderNormalisationDeterminesCharacteristicBoundaryV1
import Theorems.hex_0a.hex_4e.Thm_actualAdmissibleInverseLadderBivariateExponentOnAnySpaceV1
import Theorems.hex_ae.hex_a4.Thm_Kyprianou_Ch07_quintupleFirstPassageLaw
import Theorems.hex_b6.hex_2c.Thm_Kyprianou_Ch07_realLevyProcessNegation
import Theorems.hex_79.hex_c3.Thm_AvramDividend_Classical_one_sided_limits_bddAbove_Icc
import Definitions.hex_18.hex_26.Def_Kyprianou_Ch06_AdmissibleLocalTime
import Definitions.hex_d8.hex_4e.Def_Kyprianou_Ch06_LevyKhintchineTriple
open Set Filter MeasureTheory ProbabilityTheory Kyprianou.Ch06 Kyprianou.Ch07 Classical
open scoped NNReal ENNReal Topology
set_option autoImplicit false

private theorem quintuplePositiveOvershootRectangleMarginalEventV1
    {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω)
    (X L : NNReal → Ω → ℝ) (x y : ℝ) (hx : 0 < x) (hy : 0 < y)
    (At As : Set NNReal)
    (hPath : ∀ᵐ w ∂P, X 0 w = 0 ∧
      (∀ t : NNReal, 0 < t → Tendsto (fun s => X s w) (𝓝[<] t) (𝓝 (L t w))) ∧
      ∀ t : NNReal, BddAbove {h : ℝ | ∃ r : NNReal, r < t ∧ h = X r w}) :
    let death : Ω → WithTop NNReal := fun _ => ⊤
    P {w | let t := Kyprianou.Ch05.passageFiniteTime X death x w
      Kyprianou.Ch05.PassageFinite X death x w ∧ y < X t w - x ∧
      t-lastMaximumContactBeforeUpcrossing X x w ∈ At ∧
      lastMaximumContactBeforeUpcrossing X x w ∈ As} =
    P {w | let t := Kyprianou.Ch05.passageFiniteTime X death x w
      let g := lastMaximumContactBeforeUpcrossing X x w
      let h := maximumBeforeUpcrossing X x w
      Kyprianou.Ch05.PassageFinite X death x w ∧
      t-g ∈ At ∧ g ∈ As ∧
      X t w-x ∈ Ioi y ∧ x-L t w ∈ Ici (0 : ℝ) ∧ x-h ∈ Icc (0 : ℝ) x} := by
  let death : Ω → WithTop NNReal := fun _ => ⊤
  apply measure_congr
  filter_upwards [hPath] with w hw
  obtain ⟨h0,hL,hb⟩ := hw
  let t := Kyprianou.Ch05.passageFiniteTime X death x w
  let h := sSup {h : ℝ | ∃ r : NNReal, r < t ∧ h = X r w}
  change (Kyprianou.Ch05.PassageFinite X death x w ∧ y < X t w-x ∧
      t-lastMaximumContactBeforeUpcrossing X x w ∈ At ∧
      lastMaximumContactBeforeUpcrossing X x w ∈ As) =
    (Kyprianou.Ch05.PassageFinite X death x w ∧
      t-lastMaximumContactBeforeUpcrossing X x w ∈ At ∧
      lastMaximumContactBeforeUpcrossing X x w ∈ As ∧
      X t w-x ∈ Ioi y ∧ x-L t w ∈ Ici (0 : ℝ) ∧ x-h ∈ Icc (0 : ℝ) x)
  apply propext
  constructor
  · rintro ⟨hFin,hOver,hAt,hAs⟩
    have hXp : x < X t w := sub_pos.mp (hy.trans hOver)
    have hX0 : X 0 w ≤ x := by rw [h0]; exact hx.le
    obtain ⟨ht,_,hPre⟩ := (strictUpcrossingPositiveOvershootSelectsUniqueTimeV1 X w x hX0 t).1
      ⟨hFin,rfl,hXp⟩
    have hz : 0 ≤ h := by
      have h0le := le_csSup (hb t) (show X 0 w ∈ {h : ℝ | ∃ r : NNReal, r < t ∧ h = X r w}
        from ⟨0,ht,rfl⟩)
      simpa [h0] using h0le
    have hhx : h ≤ x := csSup_le ⟨X 0 w,0,ht,rfl⟩ (by rintro _ ⟨r,hr,rfl⟩; exact hPre r hr)
    have hTL : Tendsto Real.toNNReal (𝓝[<] (t : ℝ)) (𝓝[<] t) := by
      apply tendsto_nhdsWithin_iff.mpr
      refine ⟨?_,?_⟩
      · simpa using (continuous_real_toNNReal.tendsto (t:ℝ)).mono_left nhdsWithin_le_nhds
      · filter_upwards [self_mem_nhdsWithin] with u hu
        by_cases hu0 : 0 ≤ u
        · exact (Real.toNNReal_lt_iff_lt_coe hu0).2 hu
        · rw [Real.toNNReal_of_nonpos (le_of_not_ge hu0)]
          exact ht
    letI : (𝓝[<] (t:ℝ)).NeBot := nhdsWithin_Iio_neBot le_rfl
    letI : (𝓝[<] t).NeBot := hTL.neBot
    have hLx : L t w ≤ x := le_of_tendsto (hL t ht) (by filter_upwards [self_mem_nhdsWithin (s := Iio t)] with r hr; exact hPre r hr)
    exact ⟨hFin,hAt,hAs,hOver,sub_nonneg.mpr hLx,⟨sub_nonneg.mpr hhx,by linarith⟩⟩
  · rintro ⟨hFin,hAt,hAs,hOver,_,_⟩
    exact ⟨hFin,hOver,hAt,hAs⟩


theorem solution
    {Omega : Type} [MeasurableSpace Omega]
    (P : Measure Omega) [IsProbabilityMeasure P]
    (X Xleft : NNReal → Omega → Real)
    (F : NNReal → MeasurableSpace Omega)
    (Lup Ldown : NNReal → Omega → NNReal)
    (b : Real) (sigma2 : NNReal) (Pi : Measure Real)
    (U Uhat : Measure (NNReal × Real)) (Psi : Real → Complex)
    (hX : Kyprianou.Ch06.IsRealLevyProcess P X)
    (hNonCompound : ¬ Kyprianou.Ch06.IsCompoundPoissonProcess P X)
    (hTriplet : Kyprianou.Ch06.IsLevyKhintchineTriplet P X b sigma2 Pi)
    (hLeft : Kyprianou.Ch05.IsLeftLimitVersion P X Xleft)
    (hUp : Kyprianou.Ch06.IsAdmissibleLocalTimeAtMaximum P F X Lup)
    (hDown : Kyprianou.Ch06.IsAdmissibleLocalTimeAtMaximum
       P F (fun t omega => -X t omega) Ldown)
    (hUPotential : ∀ C : Set (NNReal × Real), MeasurableSet C →
       U C = ∫⁻ s : Real in Set.Ici 0,
         P {omega | let tau :=
           Kyprianou.Ch06.inverseLocalTime Lup (Real.toNNReal s) omega
           tau ≠ ⊤ ∧
           ((tau.untopD 0),
            Kyprianou.Ch06.runningMaximum X (tau.untopD 0) omega) ∈ C}
          ∂volume)
    (hUhatPotential : ∀ C : Set (NNReal × Real), MeasurableSet C →
       Uhat C = ∫⁻ s : Real in Set.Ici 0,
         P {omega | let tau :=
           Kyprianou.Ch06.inverseLocalTime Ldown (Real.toNNReal s) omega
           tau ≠ ⊤ ∧
           ((tau.untopD 0),
            Kyprianou.Ch06.runningMaximum
              (fun t omega => -X t omega) (tau.untopD 0) omega) ∈ C}
          ∂volume)
    (hPsi : ∀ (t : NNReal) (theta : Real),
      (∫ omega, Complex.exp
        (Complex.I * (↑(theta * X t omega) : Complex)) ∂P) =
       Complex.exp (-(↑(t : Real) : Complex) * Psi theta))

    (hScale : Real.log (∫ w, let t := inverseLocalTime Lup 1 w
      if t = ⊤ then (0:ℝ) else Real.exp (-((t.untopD 0 : NNReal):ℝ)) ∂P) *
      Real.log (∫ w, let t := inverseLocalTime Ldown 1 w
      if t = ⊤ then (0:ℝ) else Real.exp (-((t.untopD 0 : NNReal):ℝ)) ∂P) = 1)
    (At As : Set NNReal) (ht : MeasurableSet At) (hs : MeasurableSet As)
    (x y : ℝ) (hx : 0 < x) (hy : 0 < y) :
    let V := (U.restrict (Prod.fst ⁻¹' As)).map Prod.snd
    let death : Omega → WithTop NNReal := fun _ => ⊤
    P {w | let t := Kyprianou.Ch05.passageFiniteTime X death x w
      Kyprianou.Ch05.PassageFinite X death x w ∧ y < X t w-x ∧
      (t-lastMaximumContactBeforeUpcrossing X x w) ∈ At ∧
      lastMaximumContactBeforeUpcrossing X x w ∈ As} =
    ∫⁻ g in Icc 0 x, ∫⁻ z : NNReal × ℝ in {z | z.1 ∈ At ∧ 0 ≤ z.2},
      Pi (Ioi (y+x-g+z.2)) ∂Uhat ∂V := by
  classical
  obtain ⟨ku,hKU,hConU,hHolU⟩ :=
    actualAdmissibleInverseLadderBivariateExponentOnAnySpaceV1 P F X Lup hX hUp
  have hNeg : IsRealLevyProcess P (fun t w => -X t w) :=
    Kyprianou.Ch07.realLevyProcessNegation P X hX
  obtain ⟨kd,hKD,hConD,hHolD⟩ :=
    actualAdmissibleInverseLadderBivariateExponentOnAnySpaceV1 P F (fun t w => -X t w)
      Ldown hNeg hDown
  have hWH := unitTimeLadderNormalisationDeterminesCharacteristicBoundaryV1 P F X Lup Ldown
    hX hNonCompound hUp hDown Psi ku kd hPsi hKU hKD
    (fun a ha => hHolU a ha.le) (fun a ha => hHolD a ha.le) hConU hConD hScale
  have hUpC (t : NNReal) (theta : ℝ) :
      (∫ w, let tau := inverseLocalTime Lup t w
       if tau = ⊤ then (0 : ℂ)
       else Complex.exp (Complex.I * (theta : ℂ) *
         (↑(runningMaximum X (tau.untopD 0) w) : ℂ)) ∂P) =
      Complex.exp (-((t : ℝ) : ℂ) * ku 0 (-(Complex.I * (theta : ℂ)))) := by
    have h := hKU 0 (-(Complex.I*(theta:ℂ))) (by simp) (by simp [Complex.mul_re]) t
    simpa only [zero_mul,zero_add,neg_mul,neg_neg] using h
  have hDownC (t : NNReal) (theta : ℝ) :
      (∫ w, let tau := inverseLocalTime Ldown t w
       if tau = ⊤ then (0 : ℂ)
       else Complex.exp (-(Complex.I * (theta : ℂ)) *
         (↑(runningMaximum (fun s w => -X s w) (tau.untopD 0) w) : ℂ)) ∂P) =
      Complex.exp (-((t : ℝ) : ℂ) * kd 0 (Complex.I * (theta : ℂ))) := by
    have h := hKD 0 (Complex.I*(theta:ℂ)) (by simp) (by simp [Complex.mul_re]) t
    simpa only [zero_mul,zero_add,neg_mul] using h
  have hPath : ∀ᵐ w ∂P, X 0 w = 0 ∧
      (∀ t : NNReal, 0 < t → Tendsto (fun s => X s w) (𝓝[<] t) (𝓝 (Xleft t w))) ∧
      ∀ t : NNReal, BddAbove {h : ℝ | ∃ r : NNReal, r < t ∧ h = X r w} := by
    filter_upwards [hX.2.1,hLeft,hX.2.2.2.2] with w h0 hL hR
    refine ⟨h0,hL,?_⟩
    intro t
    obtain ⟨u,hu⟩ := AvramDividend.Classical.one_sided_limits_bddAbove_Icc
      (fun s => X s w) (fun s => (hR s).1) (fun s => by
        rcases (hR s).2 with h | h
        · subst s
          exact ⟨X 0 w,by simp⟩
        · exact h) t
    refine ⟨u,?_⟩
    rintro a ⟨r,hr,rfl⟩
    exact hu ⟨⟨r,zero_le,hr.le⟩,rfl⟩
  have hE := quintuplePositiveOvershootRectangleMarginalEventV1 P X Xleft x y hx hy At As hPath
  have h7 := Kyprianou.Ch07.quintupleFirstPassageLaw
    P X Xleft F Lup Ldown b sigma2 Pi U Uhat Psi (ku 0) (kd 0)
    hX hNonCompound hTriplet hLeft hUp hDown hUPotential hUhatPotential hPsi hUpC hDownC
    (fun t => by simpa only [neg_mul] using hWH t)
    x hx At As (Ioi y) (Ici 0) (Icc 0 x) ht hs measurableSet_Ioi measurableSet_Ici measurableSet_Icc
    (fun u hu => hy.trans hu) (fun _ hv => hv) (fun _ hv => hv)
  refine hE.trans (h7.trans ?_)
  have hk := originalQuintupleCrossingSelectedTimeMarginalV1 Pi U Uhat As At hs ht x y hx hy
  dsimp only at hk ⊢
  convert hk using 1
  apply lintegral_congr
  intro sh
  apply lintegral_congr
  intro tz
  by_cases hh : x-sh.2 ∈ Icc (0:ℝ) x ∧ x-sh.2+tz.2 ∈ Ici (0:ℝ)
  · simp [hh]
  · simp [hh]
