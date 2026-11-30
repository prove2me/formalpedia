-- Prove2me | solution 1 for Kyprianou.Ch06.wienerHopfActualLadderRatiosV2
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-11-30T05:03:34.480189+00:00
-- url     : https://prove2.me/submissions/cc1e8cfe-f98b-402e-8917-021caa94290b

import Theorems.hex_be.hex_3d.Thm_Kyprianou_Ch06_Bridges_actualJointTerminalMeshConvergenceV2
import Theorems.hex_50.hex_c5.Thm_Kyprianou_Ch06_Bridges_positiveRealPartJointInverseClockExponentV2
import Theorems.hex_34.hex_db.Thm_Kyprianou_Ch06_Bridges_actualInverseClockComplexJointMeshMixedMomentV2
import Theorems.hex_2d.hex_e0.Thm_Kyprianou_Ch06_Bridges_complexMeshRewardRatioLimitV2
import Theorems.hex_20.hex_55.Thm_Kyprianou_Ch06_wienerHopfCanonicalEpochLawsV2
import Theorems.hex_a5.hex_ee.Thm_Kyprianou_Ch06_Bridges_nonCompoundRealLevyFixedLevelAlmostEveryTimeV2
import Theorems.hex_35.hex_33.Thm_Kyprianou_Ch06_Bridges_negRealLevyProcessV2
import Mathlib
import Mathlib.Analysis.Complex.Basic
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Definitions.hex_cd.hex_69.Def_Kyprianou_Ch06_IndexedExcursion
import Definitions.hex_18.hex_26.Def_Kyprianou_Ch06_AdmissibleLocalTime
import Definitions.hex_e1.hex_30.Def_Kyprianou_Ch06_RealLevyLawAndRegularityIntegrals
import Definitions.hex_98.hex_88.Def_Kyprianou_Ch06_RunningMaximumAndContact
import Definitions.hex_55.hex_ae.Def_Kyprianou_Ch06_AdmissibleWienerHopfFactor
open MeasureTheory Filter
open scoped NNReal ENNReal
set_option autoImplicit false

open Kyprianou.Ch06 Set ProbabilityTheory
open scoped Topology

/-- The joint transform of the canonical maximum is a ratio of ladder exponents. -/
private theorem jointRatio {Omega : Type} [MeasurableSpace Omega]
    (P : Measure Omega) [IsProbabilityMeasure P]
    (X : NNReal → Omega → Real) (hX : IsRealLevyProcess P X)
    (L : NNReal → Omega → NNReal) (F : NNReal → MeasurableSpace Omega)
    (hL : IsAdmissibleLocalTimeAtMaximum P F X L)
    (p : Real) (alpha beta k0 kb : Complex) (hp : 0 < p)
    (ha : 0 ≤ alpha.re) (hb : 0 ≤ beta.re)
    (hK0 : ∀ s : NNReal,
      (∫ w, let tau := inverseLocalTime L s w
        if tau = ⊤ then (0:Complex) else Complex.exp (-(p:Complex)*↑((tau.untopD 0:NNReal):Real)) ∂P) =
      Complex.exp (-↑(s:Real)*k0))
    (hKB : ∀ s : NNReal,
      (∫ w, let tau := inverseLocalTime L s w
        if tau = ⊤ then (0:Complex) else Complex.exp (-((p:Complex)+alpha)*↑((tau.untopD 0:NNReal):Real) -
          beta*↑(runningMaximum X (tau.untopD 0) w)) ∂P) =
      Complex.exp (-↑(s:Real)*kb))
    (hAtom : ∀ x : Real, ∀ᵐ r ∂(volume.restrict (Ioi (0 : Real))),
      P {w | X r.toNNReal w = x} = 0)
    (e : Omega → NNReal) (he : Measurable e)
    (hExp : ∀ t : NNReal, P {w | t < e w} = ENNReal.ofReal (Real.exp (-p*(t:Real))))
    (hInd : ∀ (m : Nat) (times : Fin m → NNReal)
      (A : Fin m → Set Real) (B : Set NNReal),
      (∀ i, MeasurableSet (A i)) → MeasurableSet B →
      P {w | e w ∈ B ∧ ∀ i, X (times i) w ∈ A i} =
        P {w | e w ∈ B} * P {w | ∀ i, X (times i) w ∈ A i}) :
    kb ≠ 0 ∧
      (∫ w, Complex.exp (-alpha*↑((sSup {r : NNReal | r ≤ e w ∧
        ∀ eps : Real, 0 < eps → ∃ u : NNReal, u ≤ e w ∧
          |(u:Real)-(r:Real)| < eps ∧ runningMaximum X (e w) w-eps < X u w}:NNReal):Real)
        -beta*↑(runningMaximum X (e w) w)) ∂P) = k0/kb := by
  let g (w : Omega) : Real := let tau := inverseLocalTime L 0 w
    if tau = ⊤ then 0 else Real.exp (-p*((tau.untopD 0:NNReal):Real))
  have hg : (∫ w, g w ∂P) = 1 := by
    have hc : (∫ w, (g w:Complex) ∂P) = 1 := by
      calc
        _ = (∫ w, let tau := inverseLocalTime L 0 w
          if tau = ⊤ then (0:Complex) else Complex.exp (-(p:Complex)*↑((tau.untopD 0:NNReal):Real)) ∂P) := by
          apply integral_congr_ae
          filter_upwards with w
          dsimp [g]
          split_ifs <;> simp [Complex.ofReal_exp]
        _ = 1 := by simpa using hK0 0
    have h : (∫ w, (g w:Complex) ∂P) = Complex.ofReal (∫ w, g w ∂P) := integral_ofReal
    exact Complex.ofReal_injective (by simpa using h.symm.trans hc)
  have hk := Bridges.positiveRealPartJointInverseClockExponentV2 P X hX L F hL p hp alpha beta k0 kb ha hb hK0 hKB
  have hkne : kb ≠ 0 := by intro hz; rw [hz] at hk; simp at hk
  have hm := Bridges.actualJointTerminalMeshConvergenceV2 P X hX L F hL p alpha beta hp ha hb hg hAtom e he hExp hInd
  have hmix := Bridges.actualInverseClockComplexJointMeshMixedMomentV2 P X hX L F hL p alpha beta k0 kb hK0 hKB
  let U (h : Real) (n : Nat) := ∫ w, let tau := inverseLocalTime L (h.toNNReal*(n:NNReal)) w
    if tau = ⊤ then (0:Complex) else Complex.exp (-((p:Complex)+alpha)*↑((tau.untopD 0:NNReal):Real) -
      beta*↑(runningMaximum X (tau.untopD 0) w)) ∂P
  let V (h : Real) (n : Nat) := ∫ w, let tau := inverseLocalTime L (h.toNNReal*(n:NNReal)) w
    let tauNext := inverseLocalTime L (h.toNNReal*((n+1:Nat):NNReal)) w
    if tauNext = ⊤ then (0:Complex) else Complex.exp (-(p:Complex)*↑((tauNext.untopD 0:NNReal):Real) -
      alpha*↑((tau.untopD 0:NNReal):Real) - beta*↑(runningMaximum X (tau.untopD 0) w)) ∂P
  have hU (h : Real) (hh : 0 < h) (n : Nat) : U h n = Complex.exp (-(h:Complex)*kb)^n := by
    dsimp only [U]
    rw [hKB]
    simp only [NNReal.coe_mul,Real.coe_toNNReal _ hh.le,NNReal.coe_natCast,Complex.ofReal_mul,Complex.ofReal_natCast]
    rw [show -((h:Complex)*(n:Complex))*kb = (n:Complex)*(-(h:Complex)*kb) by ring,Complex.exp_nat_mul]
  have hr := Bridges.complexMeshRewardRatioLimitV2 k0 kb _ hk U V hU hmix hm
  refine ⟨hkne,?_⟩
  apply (eq_div_iff hkne).2
  simpa only [mul_comm] using hr


theorem solution
    {Omega : Type} [MeasurableSpace Omega]
    (P : Measure Omega) [IsProbabilityMeasure P]
    (X : NNReal → Omega → Real)
    (F : NNReal → MeasurableSpace Omega)
    (Lup Ldown : NNReal → Omega → NNReal)
    (e : Omega → NNReal) (p : Real)
    (psi : Real → Complex)
    (kappa kappaHat : Complex → Complex → Complex)
    (hp : 0 < p)
    (hX : IsRealLevyProcess P X)
    (hNonCompound : ¬ IsCompoundPoissonProcess P X)
    (hLup : IsAdmissibleLocalTimeAtMaximum P F X Lup)
    (hLdown :
      IsAdmissibleLocalTimeAtMaximum P F
        (fun t omega => -X t omega) Ldown)
    (hExpMeas : Measurable e)
    (hExp : ∀ t : NNReal,
      P {omega | t < e omega} =
        ENNReal.ofReal (Real.exp (-p * (t : Real))))
    (hExpIndependent : ∀ (m : Nat) (times : Fin m → NNReal)
      (A : Fin m → Set Real) (B : Set NNReal),
      (∀ i, MeasurableSet (A i)) → MeasurableSet B →
      P {omega | e omega ∈ B ∧
        (∀ i : Fin m, X (times i) omega ∈ A i)} =
        P {omega | e omega ∈ B} *
        P {omega | ∀ i : Fin m, X (times i) omega ∈ A i})
    (hPsi : ∀ (t : NNReal) (theta : Real),
      (∫ omega,
        Complex.exp (Complex.I *
          (↑(theta * X t omega) : Complex)) ∂P) =
        Complex.exp (-(↑(t : Real) : Complex) * psi theta))
    (hKappa : ∀ (alpha beta : Complex),
      0 ≤ alpha.re → 0 ≤ beta.re → ∀ t : NNReal,
      (∫ omega,
        let tau := inverseLocalTime Lup t omega
        if tau = ⊤ then (0 : Complex)
        else Complex.exp (
          -alpha * (↑((tau.untopD 0 : NNReal) : Real) : Complex) -
          beta * (↑(runningMaximum X (tau.untopD 0) omega) : Complex))
          ∂P) =
        Complex.exp (-(↑(t : Real) : Complex) * kappa alpha beta))
    (hKappaHat : ∀ (alpha beta : Complex),
      0 ≤ alpha.re → 0 ≤ beta.re → ∀ t : NNReal,
      (∫ omega,
        let tau := inverseLocalTime Ldown t omega
        if tau = ⊤ then (0 : Complex)
        else Complex.exp (
          -alpha * (↑((tau.untopD 0 : NNReal) : Real) : Complex) -
          beta * (↑(runningMaximum (fun s w => -X s w)
            (tau.untopD 0) omega) : Complex))
          ∂P) =
        Complex.exp (-(↑(t : Real) : Complex) * kappaHat alpha beta))
    (hKappaHolomorphic : ∀ alpha : Complex, 0 < alpha.re →
      DifferentiableOn Complex (fun beta => kappa alpha beta)
        {beta : Complex | 0 < beta.re})
    (hKappaHatHolomorphic : ∀ alpha : Complex, 0 < alpha.re →
      DifferentiableOn Complex (fun beta => kappaHat alpha beta)
        {beta : Complex | 0 < beta.re})
    (hKappaContinuous : ContinuousOn
      (fun ab : Complex × Complex => kappa ab.1 ab.2)
      {ab | 0 ≤ ab.1.re ∧ 0 ≤ ab.2.re})
    (hKappaHatContinuous : ContinuousOn
      (fun ab : Complex × Complex => kappaHat ab.1 ab.2)
      {ab | 0 ≤ ab.1.re ∧ 0 ≤ ab.2.re}) :
    let high : Omega → Real := fun omega =>
      runningMaximum X (e omega) omega
    let low : Omega → Real := fun omega =>
      -runningMaximum (fun t w => -X t w) (e omega) omega
    -- The compact completed graph admits an extremum even at a left limit.
    let G : Omega → NNReal := fun omega =>
      sSup {r : NNReal | r ≤ e omega ∧
        ∀ eps : Real, 0 < eps → ∃ u : NNReal, u ≤ e omega ∧
          |(u : Real) - (r : Real)| < eps ∧ high omega - eps < X u omega}
    let D : Omega → NNReal := fun omega =>
      sSup {r : NNReal | r ≤ e omega ∧
        ∀ eps : Real, 0 < eps → ∃ u : NNReal, u ≤ e omega ∧
          |(u : Real) - (r : Real)| < eps ∧ X u omega < low omega + eps}
    let positivePair : Omega → NNReal × Real := fun omega =>
      (G omega, high omega)
    let negativePair : Omega → NNReal × Real := fun omega =>
      (e omega - G omega, X (e omega) omega - high omega)
    let muPlus : Measure (NNReal × Real) :=
      Measure.map positivePair P
    let muMinus : Measure (NNReal × Real) :=
      Measure.map negativePair P
    ((∀ alpha beta : Complex, 0 ≤ alpha.re → 0 ≤ beta.re →
       kappa ((↑p : Complex) + alpha) beta ≠ 0 ∧
       kappaHat ((↑p : Complex) + alpha) beta ≠ 0 ∧
       (∫ omega,
         Complex.exp (-alpha * (↑(G omega : Real) : Complex) -
           beta * (↑(high omega) : Complex)) ∂P) =
         kappa (↑p : Complex) 0 /
           kappa ((↑p : Complex) + alpha) beta ∧
       (∫ omega,
         Complex.exp (-alpha *
           (↑((e omega - G omega : NNReal) : Real) : Complex) +
           beta * (↑(X (e omega) omega - high omega) : Complex))
           ∂P) =
         kappaHat (↑p : Complex) 0 /
           kappaHat ((↑p : Complex) + alpha) beta)) := by
  dsimp only
  let Y := fun t w => -X t w
  let high := fun w => runningMaximum X (e w) w
  let lowNeg := fun w => runningMaximum Y (e w) w
  let G := fun w => sSup {r : NNReal | r ≤ e w ∧
    ∀ eps : Real, 0 < eps → ∃ u : NNReal, u ≤ e w ∧
      |(u:Real)-(r:Real)| < eps ∧ high w-eps < X u w}
  let D := fun w => sSup {r : NNReal | r ≤ e w ∧
    ∀ eps : Real, 0 < eps → ∃ u : NNReal, u ≤ e w ∧
      |(u:Real)-(r:Real)| < eps ∧ lowNeg w-eps < Y u w}
  have hY := Bridges.negRealLevyProcessV2 P X hX
  have hAtom := Bridges.nonCompoundRealLevyFixedLevelAlmostEveryTimeV2 P X hX hNonCompound
  have hAtomY (x : Real) : ∀ᵐ r ∂(volume.restrict (Ioi (0:Real))), P {w | Y r.toNNReal w = x} = 0 := by
    filter_upwards [hAtom (-x)] with r hr
    simpa only [Y,neg_eq_iff_eq_neg] using hr
  have hIndY (m : Nat) (times : Fin m → NNReal) (A : Fin m → Set Real) (B : Set NNReal)
      (hA : ∀ i, MeasurableSet (A i)) (hB : MeasurableSet B) :
      P {w | e w ∈ B ∧ ∀ i, Y (times i) w ∈ A i} =
        P {w | e w ∈ B} * P {w | ∀ i, Y (times i) w ∈ A i} := by
    exact hExpIndependent m times (fun i => (fun x : Real => -x) ⁻¹' A i)
      B (fun i => measurable_neg (hA i)) hB
  have hEpoch := wienerHopfCanonicalEpochLawsV2 P X F Lup Ldown e p psi kappa kappaHat hp
    hX hNonCompound hLup hLdown hExpMeas hExp hExpIndependent hPsi hKappa hKappaHat
    hKappaHolomorphic hKappaHatHolomorphic hKappaContinuous hKappaHatContinuous
  dsimp only at hEpoch
  have hD : (fun w => sSup {r : NNReal | r ≤ e w ∧
      ∀ eps : Real, 0 < eps → ∃ u : NNReal, u ≤ e w ∧
        |(u : Real)-(r : Real)| < eps ∧ X u w < -lowNeg w+eps}) = D := by
    funext w
    dsimp only [D]
    congr 1
    ext r
    simp only [mem_setOf_eq,Y]
    constructor <;> intro h <;> refine ⟨h.1,?_⟩ <;> intro eps heps <;>
      obtain ⟨u,hu,hd,hx⟩ := h.2 eps heps <;> exact ⟨u,hu,hd,by linarith⟩
  have hmap : Measure.map (fun w => (e w-G w,X (e w) w-high w)) P =
      Measure.map (fun w => (D w,-lowNeg w)) P := by
    have hh := hEpoch.2.2.2.2
    change Measure.map (fun w => (e w-G w,X (e w) w-high w)) P =
      Measure.map (fun w => ((fun w => sSup {r : NNReal | r ≤ e w ∧
        ∀ eps : Real, 0 < eps → ∃ u : NNReal, u ≤ e w ∧
          |(u:Real)-(r:Real)| < eps ∧ X u w < -lowNeg w+eps}) w,-lowNeg w)) P at hh
    rw [hD] at hh
    exact hh
  intro alpha beta ha hb
  have hpC : 0 ≤ (p:Complex).re := by simpa using hp.le
  have hpa : 0 ≤ ((p:Complex)+alpha).re := by simp; linarith
  have h0 : 0 ≤ (0:Complex).re := by simp
  have hup := jointRatio P X hX Lup F hLup p alpha beta (kappa (p:Complex) 0)
    (kappa ((p:Complex)+alpha) beta) hp ha hb
    (by simpa using hKappa (p:Complex) 0 hpC h0)
    (hKappa ((p:Complex)+alpha) beta hpa hb) hAtom e hExpMeas hExp hExpIndependent
  have hdown := jointRatio P Y hY Ldown F hLdown p alpha beta (kappaHat (p:Complex) 0)
    (kappaHat ((p:Complex)+alpha) beta) hp ha hb
    (by simpa using hKappaHat (p:Complex) 0 hpC h0)
    (hKappaHat ((p:Complex)+alpha) beta hpa hb) hAtomY e hExpMeas hExp hIndY
  refine ⟨hup.1,hdown.1,hup.2,?_⟩
  let R (z : NNReal × Real) := Complex.exp (-alpha*↑(z.1:Real)+beta*↑z.2)
  have hR : Measurable R := by fun_prop
  have hm1 : AEMeasurable (fun w => (e w-G w,X (e w) w-high w)) P := hEpoch.2.1
  have hm2 : AEMeasurable (fun w => (D w,-lowNeg w)) P := by
    have hh := hEpoch.2.2.1
    change AEMeasurable (fun w => ((fun w => sSup {r : NNReal | r ≤ e w ∧
      ∀ eps : Real, 0 < eps → ∃ u : NNReal, u ≤ e w ∧
        |(u:Real)-(r:Real)| < eps ∧ X u w < -lowNeg w+eps}) w,-lowNeg w)) P at hh
    rw [hD] at hh
    exact hh
  have hRlaw : (∫ w, R (e w-G w,X (e w) w-high w) ∂P) =
      ∫ w, R (D w,-lowNeg w) ∂P := by
    rw [← integral_map hm1 hR.aestronglyMeasurable,hmap,integral_map hm2 hR.aestronglyMeasurable]
  change (∫ w, R (e w-G w,X (e w) w-high w) ∂P) = _
  rw [hRlaw]
  convert hdown.2 using 1
  apply integral_congr_ae
  filter_upwards with w
  dsimp [R,D,lowNeg]
  congr 1
  push_cast
  ring
