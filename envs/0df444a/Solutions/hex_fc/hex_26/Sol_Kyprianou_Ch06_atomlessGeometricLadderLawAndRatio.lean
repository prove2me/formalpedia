-- Prove2me | solution 1 for Kyprianou.Ch06.atomlessGeometricLadderLawAndRatio
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-11-29T14:02:58.024557+00:00
-- url     : https://prove2.me/submissions/10d54962-bc35-4a0c-9fc9-f3216689b686

import Theorems.hex_4a.hex_7c.Thm_Kyprianou_Ch06_geometricFirstLadderWeightedAtom
import Theorems.hex_71.hex_6c.Thm_Kyprianou_Ch06_geometricIIDMarkSumTransform
import Theorems.hex_b7.hex_fb.Thm_Kyprianou_Ch06_conditionalSuccessfulLadderMarkTransform
import Theorems.hex_da.hex_92.Thm_Kyprianou_Ch06_atomlessWalkNoTies
import Theorems.hex_f1.hex_67.Thm_Kyprianou_Ch06_geometricWalkSelectorsMeasurable
import Theorems.hex_4c.hex_68.Thm_Kyprianou_Ch06_finiteWalkMaximumSelectorEvents
import Theorems.hex_bf.hex_09.Thm_Kyprianou_Ch06_firstStrictLadderEpochCriterion
import Theorems.hex_4d.hex_3b.Thm_Kyprianou_Ch06_firstLadderSurvivalMaximumZero
import Theorems.hex_35.hex_17.Thm_Kyprianou_Ch06_geometricMaximumFirstLadderRatio
import Theorems.hex_ca.hex_f8.Thm_Kyprianou_Ch06_mixedCountPositionTransformUniqueness
import Theorems.hex_18.hex_9b.Thm_Kyprianou_Ch06_geometricIIDMarkProduct
import Theorems.hex_ba.hex_97.Thm_Kyprianou_Ch06_atomlessWalkSplitAndPositiveLog
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.Constructions.BorelSpace.WithTop
import Mathlib.MeasureTheory.Constructions.BorelSpace.Real
import Mathlib.MeasureTheory.Measure.Typeclasses.Probability
import Mathlib.Analysis.Complex.Exponential
import Mathlib.MeasureTheory.Integral.Pi
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.MeasureTheory.Measure.Typeclasses.Probability
import Theorems.hex_bf.hex_09.Thm_Kyprianou_Ch06_firstStrictLadderEpochCriterion
import Theorems.hex_c5.hex_b8.Thm_Kyprianou_Ch06_geometricCountSurvivalWithInfinity
import Theorems.hex_75.hex_0e.Thm_Kyprianou_Ch06_geometricCountTailRectangleFactorisation
import Theorems.hex_1f.hex_69.Thm_Kyprianou_Ch06_weightedConsecutiveIncrementBlocks
import Mathlib.MeasureTheory.Constructions.BorelSpace.Real
import Mathlib.MeasureTheory.Constructions.Pi
open MeasureTheory Set Filter Function Classical Kyprianou.Ch06
open scoped ENNReal NNReal BigOperators
set_option autoImplicit false
set_option maxHeartbeats 2000000

theorem solution
    {Omega : Type} [MeasurableSpace Omega]
    (P : Measure Omega) [IsProbabilityMeasure P]
    (S : Nat → Omega → Real) (Gamma : Omega → Nat)
    (p : Real) (hp : 0 < p ∧ p < 1)
    (hSMeas : ∀ n, Measurable (S n))
    (hGammaMeas : Measurable Gamma)
    (hZero : ∀ᵐ omega ∂P, S 0 omega = 0)
    (hIncrements : ∀ (k : Nat) (A : Fin k → Set Real),
      (∀ i, MeasurableSet (A i)) →
      P {omega | ∀ i : Fin k,
        S ((i : Nat) + 1) omega - S (i : Nat) omega ∈ A i} =
        ∏ i : Fin k, P {omega | S 1 omega ∈ A i})
    (hGeo : ∀ n : Nat,
      P {omega | Gamma omega = n} =
        ENNReal.ofReal (p * (1 - p) ^ n))
    (hGeoIndependent : ∀ (n k : Nat)
      (A : Fin k → Set Real),
      (∀ i, MeasurableSet (A i)) →
      P {omega | Gamma omega = n ∧
        (∀ i : Fin k, S ((i : Nat) + 1) omega -
          S (i : Nat) omega ∈ A i)} =
        P {omega | Gamma omega = n} *
        P {omega | ∀ i : Fin k,
          S ((i : Nat) + 1) omega -
            S (i : Nat) omega ∈ A i}) :
    let q : Real := 1 - p
    let high : Omega → Real := fun omega =>
      sSup ((fun n : Nat => S n omega) ''
        {n : Nat | n ≤ Gamma omega})
    let low : Omega → Real := fun omega =>
      sInf ((fun n : Nat => S n omega) ''
        {n : Nat | n ≤ Gamma omega})
    let G : Omega → Nat := fun omega =>
      sSup {n : Nat | n ≤ Gamma omega ∧
        S n omega = high omega}
    let D : Omega → Nat := fun omega =>
      sSup {n : Nat | n ≤ Gamma omega ∧
        S n omega = low omega}
    let Gfirst : Omega → Nat := fun omega =>
      sInf {n : Nat | n ≤ Gamma omega ∧ S n omega = high omega}
    let Dfirst : Omega → Nat := fun omega =>
      sInf {n : Nat | n ≤ Gamma omega ∧ S n omega = low omega}
    let N : Omega → WithTop Nat := fun omega =>
      sInf ((fun n : Nat => (n : WithTop Nat)) ''
        {n : Nat | 0 < n ∧ 0 < S n omega})
    let rho : ENNReal := P {omega |
      (Gamma omega : WithTop Nat) < N omega}
    ((∀ x : Real, P {omega | S 1 omega = x} = 0) →
     (0 < P {omega | S 1 omega < 0} ∧
      0 < P {omega | 0 < S 1 omega}) →
    ((0 < rho ∧ rho < 1 ∧
      ∃ Q : Measure (Nat × (Nat → Nat × Real)),
        IsProbabilityMeasure Q ∧
        (∀ k : Nat,
          Q {z | z.1 = k} = rho * (1 - rho) ^ k) ∧
        (∀ (i : Nat) (A : Set (Nat × Real)),
          MeasurableSet A →
          Q {z | z.2 i ∈ A} =
            P {omega |
              N omega ≠ ⊤ ∧
              (N omega).untopD 0 ≤ Gamma omega ∧
              ((N omega).untopD 0,
                S ((N omega).untopD 0) omega) ∈ A} /
              (1 - rho)) ∧
        (∀ (k : Nat) (A : Fin k → Set (Nat × Real)),
          (∀ i, MeasurableSet (A i)) →
          Q {z | ∀ i : Fin k, z.2 i ∈ A i} =
            ∏ i : Fin k, Q {z | z.2 i ∈ A i}) ∧
        (∀ (k m : Nat) (A : Fin m → Set (Nat × Real)),
          (∀ i, MeasurableSet (A i)) →
          Q {z | z.1 = k ∧
            (∀ i : Fin m, z.2 i ∈ A i)} =
            Q {z | z.1 = k} *
            Q {z | ∀ i : Fin m, z.2 i ∈ A i}) ∧
        Measure.map (fun omega => (G omega, S (G omega) omega)) P =
          Measure.map
            (fun z : Nat × (Nat → Nat × Real) =>
              ∑ i ∈ Finset.range z.1, z.2 i) Q) ∧
    -- (iii) independence of the premaximum and postmaximum pieces,
    -- and duality to the random-walk last minimum
    (∀ A B : Set (Nat × Real),
      MeasurableSet A → MeasurableSet B →
      P {omega | (G omega, S (G omega) omega) ∈ A ∧
        (Gamma omega - G omega,
          S (Gamma omega) omega - S (G omega) omega) ∈ B} =
        P {omega | (G omega, S (G omega) omega) ∈ A} *
        P {omega | (Gamma omega - G omega,
          S (Gamma omega) omega - S (G omega) omega) ∈ B}) ∧
    (∀ A : Set (Nat × Real), MeasurableSet A →
      P {omega | (Gamma omega - G omega,
        S (Gamma omega) omega - S (G omega) omega) ∈ A} =
      P {omega | (D omega, S (D omega) omega) ∈ A}) ∧
    -- (iv) Spitzer's positive-side factor, including s=1
    (∀ (s theta : Real), 0 < s → s ≤ 1 →
      (∫ omega,
        (↑(s ^ G omega) : Complex) *
          Complex.exp (Complex.I *
            (↑(theta * S (G omega) omega) : Complex)) ∂P) =
      Complex.exp (-
        ∑' n : Nat,
          ((↑(q ^ (n + 1) / (n + 1 : Real)) : Complex) *
            (↑(P {omega | 0 < S (n + 1) omega}).toReal : Complex) -
          (↑(q ^ (n + 1) * s ^ (n + 1) /
            (n + 1 : Real)) : Complex) *
            (∫ omega,
              if 0 < S (n + 1) omega then
                Complex.exp (Complex.I *
                  (↑(theta * S (n + 1) omega) : Complex))
              else (0 : Complex) ∂P)))) ∧
    -- (v) first-ladder transform ratio and Baxter's identity
    (∀ (s theta : Real), 0 < s → s < 1 →
      (∫ omega,
        (↑(s ^ G omega) : Complex) *
          Complex.exp (Complex.I *
            (↑(theta * S (G omega) omega) : Complex)) ∂P) =
      (↑rho.toReal : Complex) /
        (1 - ∫ omega,
          if N omega = ⊤ then (0 : Complex)
          else (↑((q * s) ^ (N omega).untopD 0) : Complex) *
            Complex.exp (Complex.I *
              (↑(theta * S ((N omega).untopD 0) omega) : Complex))
          ∂P)) ∧ rho = P {w | G w=0} ∧ Measurable G)) := by

  dsimp only
  intro hAtom hBoth
  let high (w : Omega) := sSup ((fun n : Nat => S n w) '' {n : Nat | n ≤ Gamma w})
  let G (w : Omega) := sSup {n : Nat | n ≤ Gamma w ∧ S n w = high w}
  let K (w : Omega) := sInf {n : Nat | n ≤ Gamma w ∧ S n w = high w}
  let N (w : Omega) : WithTop Nat := sInf ((fun n : Nat => (n : WithTop Nat)) '' {n : Nat | 0<n ∧ 0<S n w})
  let rho := P {w | (Gamma w : WithTop Nat) < N w}
  obtain ⟨_,_,hG,_,hK,_,hN⟩ := geometricWalkSelectorsMeasurable P S Gamma p hp hSMeas hGammaMeas hZero hIncrements hGeo hGeoIndependent
  have ht := atomlessWalkNoTies P S hSMeas hIncrements hAtom
  have hmem (w : Omega) : K w ≤ Gamma w ∧ S (K w) w=high w := by
    let R : Set Nat := {n | n ≤ Gamma w}
    have hR : R.Finite := Set.finite_le_nat _
    have hn : R.Nonempty := ⟨0,Nat.zero_le _⟩
    let I : Set Nat := {n | n ≤ Gamma w ∧ S n w = high w}
    have hi : I.Finite := hR.subset fun _ h => h.1
    obtain ⟨j,hj,he⟩ := (hn.image (fun n => S n w)).csSup_mem (hR.image _)
    exact (show I.Nonempty from ⟨j,hj,he⟩).csInf_mem hi
  have he : G =ᵐ[P] K := by
    filter_upwards [ht] with w hw
    let I : Set Nat := {n | n ≤ Gamma w ∧ S n w = high w}
    have hi : I.Finite := (Set.finite_le_nat (Gamma w)).subset fun _ h => h.1
    have hn : I.Nonempty := ⟨K w,hmem w⟩
    exact hw ((hn.csSup_mem hi).2.trans (hmem w).2.symm)
  have hCrit (w : Omega) (k l : Nat) (hg : Gamma w=k+l) :
      K w=k ↔ (∀ j : Nat, j<k → S j w<S k w) ∧
        (∀ j : Nat, 0<j → j≤l → S (k+j) w-S k w≤0) := by
    simpa only [K,high,hg] using (finiteWalkMaximumSelectorEvents (fun j => S j w) k l).1
  have hW := geometricFirstLadderWeightedAtom P S Gamma N p hp hSMeas hGammaMeas hZero (fun _ => rfl) hIncrements hGeo hGeoIndependent
  have hOne : {w | N w=((1:Nat):WithTop Nat) ∧ (1,S 1 w)∈(univ : Set (Nat × Real))} = {w | 0<S 1 w} := by
    ext w
    change (N w=((1:Nat):WithTop Nat) ∧ True) ↔ 0<S 1 w
    have hh := (firstStrictLadderEpochCriterion (fun n => S n w)).1 1
    rw [and_true]
    change (sInf ((fun n : Nat => (n:WithTop Nat)) '' {n : Nat | 0<n ∧ 0<S n w}) = ((1:Nat):WithTop Nat)) ↔ _
    rw [hh]
    constructor
    · exact fun h => h.2.1
    · intro h
      exact ⟨by omega,h,fun j hj hj1 => False.elim (by omega)⟩
  have hHit : 0 < P {w | N w≠⊤ ∧ (N w).untopD 0≤Gamma w} := by
    have h := hW 1 univ MeasurableSet.univ
    rw [hOne] at h
    have hpos : 0 < ENNReal.ofReal ((1-p)^1) * P {w | 0<S 1 w} :=
      ENNReal.mul_pos (ne_of_gt (ENNReal.ofReal_pos.mpr (pow_pos (sub_pos.mpr hp.2) _))) (ne_of_gt hBoth.2)
    rw [← h] at hpos
    refine hpos.trans_le (measure_mono ?_)
    rintro w ⟨hg,hn,_⟩
    exact ⟨hn.trans_ne WithTop.coe_ne_top,by simpa [hn] using hg⟩
  have hG0 : 0<P {w | Gamma w=0} := by rw [hGeo]; simp [ENNReal.ofReal_pos,hp.1]
  obtain ⟨hrho,hr0,hr1,hmass⟩ := firstLadderSurvivalMaximumZero P S Gamma hSMeas hGammaMeas hZero N hN (fun _ => rfl) K (fun _ => rfl) hHit hG0
  have hRatio := geometricMaximumFirstLadderRatio P S Gamma K N rho p hp hSMeas hGammaMeas hK (fun w => (hmem w).1) hN (fun _ => rfl) hrho hZero hIncrements hGeo hGeoIndependent hCrit
  have hRG (s theta : Real) (hs : 0<s) (hs1 : s<1) :
      (∫ w, (↑(s^G w):Complex)*Complex.exp (Complex.I*↑(theta*S (G w) w)) ∂P) =
      (↑rho.toReal:Complex)/(1-∫ w, if N w=⊤ then 0 else (↑(((1-p)*s)^(N w).untopD 0):Complex)*Complex.exp (Complex.I*↑(theta*S ((N w).untopD 0) w)) ∂P) := by
    rw [← hRatio s theta hs hs1]
    apply integral_congr_ae
    filter_upwards [he] with w hw
    rw [hw]
  obtain ⟨mu,hmu,hmuA,hmuT⟩ := conditionalSuccessfulLadderMarkTransform P S Gamma N (1-p) (sub_nonneg.mpr hp.2.le) (by linarith [hp.1]) hSMeas hGammaMeas hN hW rho hr0 hr1 hmass
  letI : IsProbabilityMeasure mu := hmu
  obtain ⟨Q,hQ,hcount,hmark,hIID,hind⟩ := geometricIIDMarkProduct mu rho hr0 hr1
  letI : IsProbabilityMeasure Q := hQ
  let Y (w : Omega) := (G w,S (G w) w)
  let Z (z : Nat × (Nat → Nat × Real)) := ∑ i ∈ Finset.range z.1, z.2 i
  have hY : Measurable Y := hG.prodMk ((measurable_from_prod_countable_right (f := fun z : Nat × Omega => S z.1 z.2) hSMeas).comp (hG.prodMk measurable_id))
  have hZ : Measurable Z := measurable_from_prod_countable_right (f := Z) fun k => by
    change Measurable (fun y : Nat → Nat × Real => ∑ i ∈ Finset.range k, y i)
    exact Finset.measurable_sum _ fun i _ => measurable_pi_apply i
  letI : IsProbabilityMeasure (P.map Y) := Measure.isProbabilityMeasure_map hY.aemeasurable
  letI : IsProbabilityMeasure (Q.map Z) := Measure.isProbabilityMeasure_map hZ.aemeasurable
  have hEq : P.map Y = Q.map Z := by
    apply mixedCountPositionTransformUniqueness
    intro s theta hs hs1
    let f (z : Nat × Real) := (s:Complex)^z.1*Complex.exp (Complex.I*↑(theta*z.2))
    have hf : Measurable f := ((measurable_of_countable (fun n : Nat => (s:Complex)^n)).comp measurable_fst).mul (by fun_prop)
    have hb (z : Nat × Real) : ‖f z‖≤1 := by
      have hh : ‖Complex.exp (Complex.I*↑(theta*z.2))‖=1 := by simp [Complex.norm_exp,Complex.mul_re]
      dsimp [f]
      rw [norm_mul,hh,mul_one,norm_pow,Complex.norm_real,Real.norm_eq_abs,abs_of_pos hs]
      exact pow_le_one₀ hs.le hs1.le
    have h0 : f 0=1 := by simp [f]
    have hadd (x y : Nat × Real) : f (x+y)=f x*f y := by
      simp only [f,Prod.fst_add,Prod.snd_add,pow_add,mul_add,Complex.ofReal_add,Complex.exp_add]
      ring
    change (∫ z, f z ∂P.map Y) = ∫ z, f z ∂Q.map Z
    rw [integral_map hY.aemeasurable hf.aestronglyMeasurable,integral_map hZ.aemeasurable hf.aestronglyMeasurable]
    rw [geometricIIDMarkSumTransform mu Q rho hr0 hr1 hcount hmark hIID hind f hf hb h0 hadd]
    rw [show (∫ w, f (Y w) ∂P) = (∫ w, (↑(s^G w):Complex)*Complex.exp (Complex.I*↑(theta*S (G w) w)) ∂P) by simp [f,Y,Complex.ofReal_pow],hRG s theta hs hs1]
    rw [← hmuT s theta hs hs1.le]
  obtain ⟨hSplit,hDual,hLog⟩ := atomlessWalkSplitAndPositiveLog P S Gamma p hp hSMeas hGammaMeas hZero hIncrements hGeo hGeoIndependent hAtom
  have hRhoG : rho=P {w | G w=0} := by
    change P {w | (Gamma w : WithTop Nat) < N w} = P {w | G w=0}
    rw [hrho]
    apply measure_congr
    filter_upwards [he] with w hw
    apply propext
    change K w=0 ↔ G w=0
    rw [hw]
  exact ⟨⟨hr0,hr1,Q,hQ,hcount,fun i A hA => (hmark i A hA).trans (hmuA A hA),hIID,hind,hEq⟩,hSplit,hDual,hLog,hRG,hRhoG,hG⟩
